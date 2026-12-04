# @title **Load villages.gpkg into Supabase PostGIS**
import tomllib
from pathlib import Path

import geopandas as gpd
import pandas as pd
import psycopg
import pyogrio
from tqdm import tqdm

# Configuration
GPKG_PATH = Path(r"D:\Sakthivel\P\GT_app\assessts\villages.gpkg")
LAYER_NAME = "revenue_village"
SECRETS_PATH = Path(r"D:\Sakthivel\P\GT_app\.streamlit\secrets.toml")
TARGET_EPSG = 4326
BATCH_SIZE = 500
COLUMN_MAP = {
    "district_n": "district",
    "Taluk_na_1": "taluk",
    "Village_na": "village",
    "village_co": "village_code",
}
REPLACE_EXISTING = True  # empties the villages table before loading

INSERT_SQL = """
insert into public.villages (district, taluk, village, village_code, geom)
values (%s, %s, %s, %s,
  extensions.ST_Multi(extensions.ST_CollectionExtract(
    extensions.ST_MakeValid(extensions.ST_GeomFromWKB(%s, 4326)), 3)))
"""

# Validate inputs
if not GPKG_PATH.exists():
    raise FileNotFoundError(f"GeoPackage not found: {GPKG_PATH}")
if not SECRETS_PATH.exists():
    raise FileNotFoundError(f"secrets.toml not found: {SECRETS_PATH}")

db_url = tomllib.loads(SECRETS_PATH.read_text(encoding="utf-8"))["supabase"]["db_url"]
if "YOUR-DB-PASSWORD" in db_url or "POOLER-HOST" in db_url:
    raise ValueError("Fill in db_url in secrets.toml with the Session pooler string first.")

layers = [name for name, _ in pyogrio.list_layers(GPKG_PATH)]
if LAYER_NAME not in layers:
    raise ValueError(f"Layer '{LAYER_NAME}' not found. Available: {layers}")

# Read and prepare layer
gdf = gpd.read_file(GPKG_PATH, layer=LAYER_NAME)
missing = [c for c in COLUMN_MAP if c not in gdf.columns]
if missing:
    raise ValueError(f"Missing columns: {missing}. Found: {list(gdf.columns)}")
if gdf.crs is None:
    raise ValueError("Layer has no CRS. Assign the correct CRS in QGIS first.")

print(f"Read {len(gdf):,} features, CRS {gdf.crs.to_string()}")
gdf = gdf[list(COLUMN_MAP) + [gdf.geometry.name]].rename(columns=COLUMN_MAP)
gdf = gdf.to_crs(TARGET_EPSG)

empty_mask = gdf.geometry.isna() | gdf.geometry.is_empty
if empty_mask.any():
    print(f"Skipping {int(empty_mask.sum())} features with empty geometry")
    gdf = gdf[~empty_mask]

for col in ["district", "taluk", "village"]:
    gdf[col] = gdf[col].astype("string").str.strip()

if pd.api.types.is_numeric_dtype(gdf["village_code"]):
    gdf["village_code"] = gdf["village_code"].astype("Int64").astype("string")
else:
    gdf["village_code"] = gdf["village_code"].astype("string").str.strip()

invalid_count = int((~gdf.geometry.is_valid).sum())
print(f"Invalid geometries to be repaired in PostGIS: {invalid_count}")

# Build rows (missing values kept as NULL)
attrs = gdf[["district", "taluk", "village", "village_code"]].astype(object)
attrs = attrs.where(attrs.notna(), None)
rows = list(zip(*(attrs[c] for c in attrs.columns), gdf.geometry.to_wkb()))

# Load in one transaction: on any error nothing is changed
with psycopg.connect(db_url) as conn:
    with conn.cursor() as cur:
        if REPLACE_EXISTING:
            cur.execute("truncate table public.villages restart identity")
        for start in tqdm(range(0, len(rows), BATCH_SIZE), desc="Uploading villages", unit="batch"):
            cur.executemany(INSERT_SQL, rows[start:start + BATCH_SIZE])
        cur.execute("analyze public.villages")
        cur.execute("""
            select count(*),
                   count(distinct district),
                   count(distinct (district, taluk)),
                   count(*) filter (where not extensions.ST_IsValid(geom) or extensions.ST_IsEmpty(geom))
            from public.villages
        """)
        total, n_dist, n_taluk, n_bad = cur.fetchone()

print(f"Loaded {total:,} villages | {n_dist} districts | {n_taluk} taluks | bad geometries: {n_bad}")
if total != len(rows):
    print(f"Warning: expected {len(rows):,} rows, table has {total:,}")
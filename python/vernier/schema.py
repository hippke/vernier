# SPDX-License-Identifier: GPL-3.0-or-later
"""JSON Schema loading and validation for all Vernier documents (schemas/*.schema.json, Draft 2020-12)."""
import json
from functools import lru_cache
from pathlib import Path

import jsonschema

SCHEMA_DIR = Path(__file__).resolve().parent / "schemas"
FILES = {
    "vernier-plan/1": "plan-1.schema.json",
    "vernier-cert/1": "cert-1.schema.json",
    "vernier-calibration/1": "calibration-1.schema.json",
    "vernier-run-report/1": "run-report-1.schema.json",
    "vernier-prices/1": "prices-1.schema.json",
}


class SchemaError(ValueError):
    """A document violates its schema or a semantic rule; .errors lists every violation."""

    def __init__(self, what, errors):
        self.errors = list(errors)
        super().__init__(f"{what}: {len(self.errors)} error(s):\n  " + "\n  ".join(self.errors))


@lru_cache(maxsize=None)
def load_schema(name, check=False):
    """The schema document. check=True also meta-validates it against Draft 2020-12 (~50 ms per schema and process;
    the shipped schemas are checked by tests/unit/test_schemas.py, so runs skip re-validating them)."""
    with open(SCHEMA_DIR / FILES[name]) as f:
        s = json.load(f)
    if check:
        jsonschema.Draft202012Validator.check_schema(s)
    return s


@lru_cache(maxsize=None)
def _validator(name):
    return jsonschema.Draft202012Validator(load_schema(name))


_VALID_SCHEMA_CACHE = {}
_VALID_SCHEMA_CACHE_MAX = 256


def schema_errors(doc, name):
    """All schema violations of doc as strings 'path: message' (empty list if valid)."""
    key = None
    try:
        key = (name, json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False))
    except (TypeError, ValueError):
        key = None
    if key is not None and key in _VALID_SCHEMA_CACHE:
        return []
    v = _validator(name)
    out = []
    for e in sorted(v.iter_errors(doc), key=lambda e: list(map(str, e.absolute_path))):
        path = "/".join(str(p) for p in e.absolute_path) or "(root)"
        out.append(f"{path}: {e.message}")
    if not out and key is not None:
        if len(_VALID_SCHEMA_CACHE) >= _VALID_SCHEMA_CACHE_MAX:
            _VALID_SCHEMA_CACHE.clear()
        _VALID_SCHEMA_CACHE[key] = True
    return out


def detect(doc):
    """Schema name of a document from its 'schema' field."""
    name = doc.get("schema") if isinstance(doc, dict) else None
    if name not in FILES:
        raise SchemaError("document", [f"unknown or missing 'schema' field: {name!r}"])
    return name


def load_units():
    with open(SCHEMA_DIR / "units.json") as f:
        return json.load(f)

# SPDX-License-Identifier: GPL-3.0-or-later
"""Plan hash vs date: a price table derived from a bench document must not depend on the wall-clock date.

The derived table's name is copied into every plan's `cost.price_set`, which is part of the plan hash;
a name built from `datetime.date.today()` changed all plan hashes at midnight (executed content unchanged)."""
import copy
import datetime
import json
from pathlib import Path

from vernier import prices

REF = Path(__file__).resolve().parents[1] / "data" / "prices" / "bench_prices_ref.json"


class _Tomorrow(datetime.date):
    @classmethod
    def today(cls):
        return datetime.date(2031, 1, 2)


def test_bench_table_name_uses_document_date_not_today(monkeypatch):
    doc = json.loads(REF.read_text())
    a = prices.resolve_table(str(REF))
    monkeypatch.setattr(prices.datetime, "date", _Tomorrow)
    b = prices.resolve_table(str(REF))
    assert a["name"] == b["name"] and a["date"] == b["date"]
    assert a["date"] == doc["created"][:10]
    assert a["name"].endswith("-" + doc["created"][:10])
    assert "2031-01-02" not in json.dumps(b)


def test_bench_doc_date_falls_back_to_content_hash():
    doc = json.loads(REF.read_text())
    doc.pop("created", None)
    t1 = prices.bench_doc_date(doc)
    assert t1.startswith("sha") and len(t1) == 13 and t1 == prices.bench_doc_date(copy.deepcopy(doc))
    doc2 = copy.deepcopy(doc)
    doc2["git_rev"] = "x"
    assert prices.bench_doc_date(doc2) != t1

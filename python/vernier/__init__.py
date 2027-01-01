# SPDX-License-Identifier: GPL-3.0-or-later
"""Vernier: a unified, certified search engine for continuous gravitational waves.

High-level Python interface
---------------------------
- Data loading: :func:`load_sfts`, :class:`Data`, :class:`LineMask`, :mod:`gwosc`
- Target specification: :class:`Target`
- Planning & certification: :func:`plan_search`, :class:`Design`, :class:`Certificate`
- Results & I/O: :class:`SearchResult`, :class:`Candidates`
- Sensitivity, injections & upper limits: :func:`sensitivity`, :class:`Sensitivity`,
  :func:`inject`, :class:`Injection`, :class:`InjectionResult`,
  :func:`upper_limit`, :class:`UpperLimit`
- Certified design atlas: :func:`atlas`, :class:`Atlas`, :class:`AtlasEntry`
"""
__version__ = "0.2.0"
ABI_VERSION = 5   # C ABI version (include/vernier.h)
PLAN_SCHEMA = "vernier-plan/1"
CERT_SCHEMA = "vernier-cert/1"
CALIBRATION_SCHEMA = "vernier-calibration/1"
RUN_REPORT_SCHEMA = "vernier-run-report/1"
PRICES_SCHEMA = "vernier-prices/1"

import importlib as _importlib

_LAZY_EXPORTS = {
    "Atlas": ("._atlas", "Atlas"),
    "AtlasEntry": ("._atlas", "AtlasEntry"),
    "atlas": ("._atlas", "atlas"),
    "Data": ("._data", "Data"),
    "LineMask": ("._data", "LineMask"),
    "gwosc": (".gwosc", None),
    "load_sfts": ("._data", "load_sfts"),
    "Certificate": ("._design", "Certificate"),
    "Design": ("._design", "Design"),
    "plan_search": ("._design", "plan_search"),
    "MeasuredDepthWarning": (".depth_model", "MeasuredDepthWarning"),
    "Injection": ("._inject", "Injection"),
    "InjectionResult": ("._inject", "InjectionResult"),
    "Sensitivity": ("._inject", "Sensitivity"),
    "UpperLimit": ("._inject", "UpperLimit"),
    "inject": ("._inject", "inject"),
    "sensitivity": ("._inject", "sensitivity"),
    "upper_limit": ("._inject", "upper_limit"),
    "Candidates": ("._results", "Candidates"),
    "FollowUpCandidate": ("._followup", "FollowUpCandidate"),
    "FollowUpResult": ("._followup", "FollowUpResult"),
    "SearchResult": ("._results", "SearchResult"),
    "Target": ("._target", "Target"),
    "followup": ("._followup", "followup"),
}


def __getattr__(name):
    target = _LAZY_EXPORTS.get(name)
    if target is not None:
        mod_name, attr = target
        mod = _importlib.import_module(mod_name, __name__)
        val = mod if attr is None else getattr(mod, attr)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__():
    return sorted(set(globals()) | set(__all__))


__all__ = [
    "__version__",
    "ABI_VERSION",
    "Atlas",
    "AtlasEntry",
    "Candidates",
    "Certificate",
    "Data",
    "Design",
    "FollowUpCandidate",
    "FollowUpResult",
    "Injection",
    "InjectionResult",
    "LineMask",
    "MeasuredDepthWarning",
    "SearchResult",
    "Sensitivity",
    "Target",
    "UpperLimit",
    "atlas",
    "followup",
    "gwosc",
    "inject",
    "load_sfts",
    "plan_search",
    "sensitivity",
    "upper_limit",
]

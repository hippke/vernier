# SPDX-License-Identifier: GPL-3.0-or-later
"""Run reports (vernier-run-report/1) and calibration files (vernier-calibration/1).
Assembles run reports, cost sections, and calibration / efficiency-fit records."""
from .schema import SchemaError, schema_errors

# What a "certified" run rests on, from the most to the least formal link (docs/lean.md).
TRUST_CHAIN = (
    "Lean theorem GwReach.design_guarantee (lean/; proved, standard axioms only): size <= alpha for every shift, "
    "power >= pi for every source and expected H0 cost <= C follow from the certificate's numbers and the theorem's "
    "hypotheses; `vernier lean-emit --check` instantiates it for certificates written by vernier.cert.certify",
    "arb numerics of the certificate (H0 tails, miss bounds, power average; rounded outward)",
    "model lemmas (paper proofs per primitive: bank counts, child bounds, retained-power laws, lineage)",
    "twin = kernel (tested, not proved)",
    "run conformance (this report: plan and data hashes, counts, thresholds)",
    "model assumptions on real data (Gaussian stationary noise with known floors; not certified)",
)


def status(conformance, used_calibration=False):
    """'certified' iff hashes, counts and thresholds conform and no empirical calibration was used."""
    ok = all(conformance.get(k) is True for k in ("plan_hash_ok", "data_hash_ok", "counts_ok", "thresholds_ok"))
    return "certified" if ok and not used_calibration else "measured only"


def build_run_report(plan_sha256, cert_sha256, software, host, seed, conformance, cost, candidates, tiles=None,
                     data=None, calibration_sha256=None, uncertifiable=(), machine=None, validate_schema=True):
    """Assemble and validate a vernier-run-report/1 document. status follows status(): 'certified' only with a
    certificate, all four conformance items true, no calibration and a certifiable plan."""
    st = status(conformance, calibration_sha256 is not None)
    if cert_sha256 is None or uncertifiable:
        st = "measured only"
    rep = {"schema": "vernier-run-report/1", "status": st, "plan_sha256": plan_sha256, "cert_sha256": cert_sha256,
           "calibration_sha256": calibration_sha256, "trust_chain": list(TRUST_CHAIN),
           "data": data or {}, "software": software, "host": host, "seed": int(seed),
           "conformance": conformance, "cost": cost, "candidates": candidates}
    if uncertifiable:
        rep["conformance"] = {**conformance, "uncertifiable": list(uncertifiable)}
    if tiles is not None:
        rep["tiles"] = tiles
    if machine is not None:
        rep["machine"] = machine
    # plain validate(rep) on the default path keeps the one-argument call (tests monkeypatch validate)
    return validate(rep) if validate_schema else validate(rep, check_schema=False)


def validate(report, check_schema=True):
    errs = schema_errors(report, "vernier-run-report/1") if check_schema else []
    if not errs:
        want = status(report["conformance"], report.get("calibration_sha256") is not None)
        if report["status"] == "certified" and want != "certified":
            errs.append(f"status 'certified' but conformance gives {want!r}")
        if report["status"] == "certified" and report["cert_sha256"] is None:
            errs.append("status 'certified' without a certificate")
        c = report["cost"]
        if c["b_excl"] > c["b_incl"]:
            errs.append("cost: b_excl > b_incl")
    if errs:
        raise SchemaError("run report", errs)
    return report


def validate_calibration(cal):
    errs = schema_errors(cal, "vernier-calibration/1")
    if errs:
        raise SchemaError("calibration", errs)
    return cal

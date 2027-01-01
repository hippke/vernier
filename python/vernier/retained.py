# SPDX-License-Identifier: GPL-3.0-or-later
"""Retained-power law of the lattice mismatch (certificate tag ``model.retained_power_law``).

A template at metric mismatch ``m`` (weighted mean-square phase error, averaged over the segment groups of a
semicoherent stage; ``m = amp (sqrt(mu t) + sigma)^2`` for an A3* lattice of mismatch ``mu`` at normalised offset
``t``, piecewise segment phase error ``sigma`` (R5 Lemma S2) and gap amplification ``amp``) keeps at least

* ``linear/1``: ``max(0, 1 - m)`` (Lean ``PruneTree.phase_loss``; every certificate written before cos2/1, and every
  certificate without the tag), or
* ``cos2/1``: ``cos^2(sqrt m)`` for ``m <= (pi/2)^2`` and ``0`` beyond (Lean ``PruneTree.phase_loss_cos_sqrt``;
  ``cos^2(sqrt m) >= 1 - m`` everywhere, equal only at ``m = 0``).

The cos2 law is evaluated in arb (ball arithmetic) from the float inputs and rounded down, so each atom is a
rigorous lower bound of ``cos^2(sqrt m)`` at the exact ``m`` of those inputs. The linear law keeps its float formula
bit for bit, so certificates of the linear law reproduce exactly.

The law in force is ``current()``: the innermost ``use(...)`` block, else ``$VERNIER_RETAINED_LAW``, else ``DEFAULT``.
To re-check a stored certificate use ``with use(of_cert(cert)): ...``.
"""
import contextlib
import contextvars
import math
import os

import numpy as np

LINEAR = "linear/1"
COS2 = "cos2/1"
LAWS = (LINEAR, COS2)
DEFAULT = COS2
LEMMA = {LINEAR: "PruneTree.phase_loss", COS2: "PruneTree.phase_loss_cos_sqrt"}
PREC_BITS = 128

_LAW = contextvars.ContextVar("vernier_retained_law", default=None)


def check(law):
    if law not in LAWS:
        raise ValueError(f"unknown retained-power law {law!r} (known: {', '.join(LAWS)})")
    return law


def current():
    """The retained-power law in force (innermost `use` block, else $VERNIER_RETAINED_LAW, else DEFAULT)."""
    v = _LAW.get()
    if v is None:
        v = os.environ.get("VERNIER_RETAINED_LAW") or DEFAULT
    return check(v)


@contextlib.contextmanager
def use(law):
    """Evaluate lattice laws with `law` inside the block (thread- and context-local)."""
    tok = _LAW.set(check(law))
    try:
        yield law
    finally:
        _LAW.reset(tok)


def of_cert(cert):
    """Law a stored certificate was written with (no tag: the linear law of older certificates)."""
    return check(((cert or {}).get("model") or {}).get("retained_power_law", LINEAR))


_CACHE = {}


def _cos2_lower(mu, t, sigma, amp):
    """Rigorous lower bounds of cos^2(sqrt(amp (sqrt(mu t) + sigma)^2)) (0 where that mismatch can reach (pi/2)^2)."""
    from flint import arb, ctx
    t = np.asarray(t, dtype=float)
    key = (float(mu), float(sigma), float(amp), t.shape, t.tobytes())
    hit = _CACHE.get(key)
    if hit is not None:
        return hit.copy()
    old = ctx.prec
    ctx.prec = PREC_BITS
    try:
        A_mu, A_sig, A_amp = arb(float(mu)), arb(float(sigma)), arb(float(amp))
        lim = (arb.pi() / 2) ** 2
        out = np.empty(t.size, dtype=float)
        for i, tv in enumerate(t.ravel()):
            if not (tv >= 0.0) or not math.isfinite(tv):
                raise ValueError(f"retained: offset t = {tv!r} must be finite and >= 0")
            m = A_amp * ((A_mu * arb(float(tv))).sqrt() + A_sig) ** 2
            if not (m < lim):                      # m may reach (pi/2)^2: the law gives 0
                out[i] = 0.0
                continue
            r = m.sqrt().cos() ** 2
            lo = math.nextafter(float(r.mid() - r.rad()), -math.inf)
            out[i] = lo if lo > 0.0 else 0.0
    finally:
        ctx.prec = old
    out = out.reshape(t.shape)
    if len(_CACHE) > 4096:
        _CACHE.clear()
    _CACHE[key] = out
    return out.copy()


def retained(mu, t, sigma=0.0, amp=1.0, law=None):
    """Lower bounds of the retained power at offsets `t` (array) for lattice mismatch `mu`, segment phase error
    `sigma` and mismatch amplification `amp` under `law` (default: `current()`)."""
    law = check(law or current())
    mu, sigma, amp = float(mu), float(sigma), float(amp)
    if not (mu >= 0.0 and sigma >= 0.0 and amp >= 0.0):
        raise ValueError(f"retained: need mu, sigma, amp >= 0 (got {mu}, {sigma}, {amp})")
    if law == LINEAR:
        # bit-identical to the formulas before cos2/1 (twins.law_lattice: amp = 1.0; 1.0 * x == x)
        return np.clip(1.0 - amp * (np.sqrt(mu * np.asarray(t, dtype=float)) + sigma) ** 2, 0.0, None)
    return _cos2_lower(mu, t, sigma, amp)


def of_model(model):
    """Law of a LadderModel's lattice laws (the certificate tag); a model without lattice laws follows `current()`."""
    laws = {st.law.lattice_params["law"] for st in model.stages if getattr(st.law, "lattice_params", None)}
    if len(laws) > 1:
        raise ValueError(f"model mixes retained-power laws {sorted(laws)}")
    return check(laws.pop()) if laws else current()

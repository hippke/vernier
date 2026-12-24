-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScCapForms
import GwPaper.ScIobsHi

/-!
# Sc package `ScEBound`: `capE λ t s ≤ scEBound K λlo λhi t s` on `[λlo, λhi]`

`capE λ t s = scCapE0 λ t + s² scIobs t` (ScCapForms), `scCapE0 λ t ≤ e^{-λlo}(Σ_{k<K} ... + 2 m_K)`
(`sc_capE0_le`, needs `scEnRatio K (λhi/2) (t/2) ≤ 1/2`), `s² scIobs t ≤ s² e^{-t/2} scIobsHiR t`
(`sc_iobs_le`, `sq_nonneg`).

Source: the S2 certificate verifier step 4 (`Eg_cap_hi` with `e^{-λlo}`, `μhi`, tail `term/(1-r)`, `+ s² Iobs`).

## Proof plan
`rw [sc_capE_obs ht, sc_capE_plain (hlo.trans hlam.1) ht]`, unfold `scEBound`, `add_le_add`
(`sc_capE0_le hlo hlam ht.le K hr`) (`mul_le_mul_of_nonneg_left (sc_iobs_le ht) (sq_nonneg s)`).
-/

open Real GwQ1

namespace GwPaper.Sg

theorem sc_capE_le_eBound {K : ℕ} {lam lamLo lamHi t s : ℝ} (hlo : 0 ≤ lamLo)
    (hlam : lam ∈ Set.Icc lamLo lamHi) (ht : 0 < t) (hr : scEnRatio K (lamHi / 2) (t / 2) ≤ 1 / 2) :
    capE lam t s ≤ scEBound K lamLo lamHi t s := by
  rw [sc_capE_obs ht, sc_capE_plain (hlo.trans hlam.1) ht]
  unfold scEBound
  exact add_le_add (sc_capE0_le hlo hlam ht.le K hr)
    (mul_le_mul_of_nonneg_left (sc_iobs_le ht) (sq_nonneg s))

end GwPaper.Sg

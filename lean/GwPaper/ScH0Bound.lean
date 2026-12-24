-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScCapForms
import GwPaper.ScIobsLo

/-!
# Sc package `ScH0Bound`: `scH0Bound J K λlo λhi t s ≤ capH0 λ t s` on `[λlo, λhi]`

`capH0 λ t s = (1 - Qtail(t;λ)) + ℓ(λ,t) e^{-x}(1+x) + s scIobs t` (ScCapForms) and
* `1 - Qtail(t;λ) ≥ 1 - UBnd J t λ ≥ 1 - UBnd J t λhi` (`GwQ9.Qtail_le_UBnd`, `GwQ9.UBnd_monotoneOn`,
  `0 ≤ λ ≤ λhi`);
* `ℓ(λ,t) = e^{-λ/2} scSerFun 1 (λt/4) ≥ e^{-λhi/2} scSerPart 1 K (λlo t/4)` (`Real.exp_le_exp`,
  `sc_serFun_mono`, `sc_serPart_le_serFun`, all factors nonneg);
* `s scIobs t ≥ s e^{-t/2} scIobsLoR t` (`sc_le_iobs`, `s ≥ 0`).

Source: the S2 certificate verifier step 4 (`H0_cap_lo = 1 - (Qtail(μhi) - L4_lo Q0)`, `L4_lo` with
`e^{-λhi/2}` and `z_lo = √(λlo t)`; `+ s Iobs`).

## Proof plan
`rw [sc_capH0_obs ht, sc_capH0_plain_closed (hlo.trans hlam.1) ht, sc_ell_eq]`, unfold `scH0Bound`,
`gcongr`-style: three `add_le_add` with the facts above (`mul_le_mul` + `positivity`).
-/

open Real GwQ1

namespace GwPaper.Sg

theorem sc_h0Bound_le {J K : ℕ} {lam lamLo lamHi t s : ℝ} (hlo : 0 ≤ lamLo)
    (hlam : lam ∈ Set.Icc lamLo lamHi) (ht : 0 < t) (hs : 0 ≤ s) :
    scH0Bound J K lamLo lamHi t s ≤ capH0 lam t s := by
  obtain ⟨hl, hh⟩ := hlam
  have hlam0 : 0 ≤ lam := hlo.trans hl
  have hlamHi : 0 ≤ lamHi := hlam0.trans hh
  have ht0 : 0 ≤ t := ht.le
  rw [sc_capH0_obs ht, sc_capH0_plain_closed hlam0 ht, sc_ell_eq]
  unfold scH0Bound
  -- plain mass: 1 - UBnd J t lamHi ≤ 1 - Qtail t lam
  have hA : 1 - GwQ9.UBnd J t lamHi ≤ 1 - Qtail t lam := by
    have h1 := GwQ9.Qtail_le_UBnd J ht0 hlam0
    have h2 := GwQ9.UBnd_monotoneOn J ht0 (Set.mem_Ici.2 hlam0) (Set.mem_Ici.2 hlamHi) hh
    linarith
  -- series part of the plain cap
  have hz : 0 ≤ lam * t / 4 := div_nonneg (mul_nonneg hlam0 ht0) (by norm_num)
  have hzlo : 0 ≤ lamLo * t / 4 := div_nonneg (mul_nonneg hlo ht0) (by norm_num)
  have hzle : lamLo * t / 4 ≤ lam * t / 4 := by
    have := mul_le_mul_of_nonneg_right hl ht0
    linarith
  have hexp : Real.exp (-lamHi / 2) ≤ Real.exp (-lam / 2) :=
    Real.exp_le_exp.2 (by linarith)
  have hser : scSerPart 1 K (lamLo * t / 4) ≤ scSerFun 1 (lam * t / 4) :=
    (sc_serPart_mono 1 K hzlo hzle).trans (sc_serPart_le_serFun 1 K hz)
  have hB : Real.exp (-lamHi / 2) * scSerPart 1 K (lamLo * t / 4) ≤
      Real.exp (-lam / 2) * scSerFun 1 (lam * t / 4) :=
    mul_le_mul hexp hser (sc_serPart_nonneg 1 K hzlo) (Real.exp_pos _).le
  have hE : 0 ≤ Real.exp (-t / 2) * (1 + t / 2) := by
    have : 0 ≤ 1 + t / 2 := by linarith
    exact mul_nonneg (Real.exp_pos _).le this
  have hD := mul_le_mul_of_nonneg_right hB hE
  -- obstacle part
  have hF : s * (Real.exp (-t / 2) * scIobsLoR t) ≤ s * scIobs t :=
    mul_le_mul_of_nonneg_left (sc_le_iobs ht) hs
  linarith

end GwPaper.Sg

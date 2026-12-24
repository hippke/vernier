-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwQ9.Radial
import GwQ9.NP
import GwPaper.SbCapPos
import GwPaper.SbCapZero
import GwPaper.SbH0Bounds

/-!
# Sb: the isotropic mixture likelihood and admissible smooth caps (frozen interface)

Sources: U4 PROOFS sect. 3 (obstacle problem,
U4 PROOFS)
(plain cap), the S2 certificate verifier.

* `lmix_iso`: `Lmix (isoPrior 4 λ) y = ell λ |y|²` (sphere moments of `S³` via two 2-D polar
  decompositions: `E[(g₁/|g|)^{2k}] = E cos^{2k}a · E B^k = (2k)!/(4^k k!(k+1)!)`, `B ~ U[0,1]`).
* `cap_exists`: for every admissible `(λ, t, s)` and every `δ > 0` there is a `C¹`, bounded, nonnegative
  `h' ≤ Lmix (isoPrior 4 λ)` with Gaussian mass `≥ capH0 λ t s - δ` and gradient energy `≤ capE λ t s`
  (radial profile `capProf` with derivative ramps at the kink `y = t` and a far cut-off, both with
  pointwise derivative `≤ |capProfD|`, so the energy never exceeds `capE`).

Assembly (2026-12-23): every statement below is proved by a short assembly from the Sb packages
(`SbLmixIso.sbLmix_iso`, `SbCapInteg`, `SbCapPos.sbCap_exists_pos`, `SbCapZero.sbCap_exists_zero`,
`SbH0Bounds`), EXCEPT `capH0_nonneg`, which is FALSE as frozen: without `t = 0 → s = 0`,
`capProf λ 0 s y = e^{-λ/2} - s/y` (`obsF 0 y = log 0/2 + 1/0 - 1/y = -1/y`), so
`capH0 λ 0 s = e^{-λ/2} - s/2 < 0` for `s > 2 e^{-λ/2}` (e.g. `capH0 0 0 3 = -1/2`).
The corrected statement `capH0_nonneg_of` (with `t = 0 → s = 0`, as in `cap_exists` and `EdgeValid`) is added
below; `capH0_nonneg` is used by no other frozen file.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem lmix_iso {lam : ℝ} (hlam : 0 ≤ lam) (y : Fin 4 → ℝ) :
    GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y = ell lam (∑ i, y i ^ 2) := by
  exact sbLmix_iso hlam y

-- revised 2026-12-23: the false `capH0_nonneg` (no `t = 0 → s = 0`) was removed; use `capH0_nonneg_of`.

/-- Corrected `capH0_nonneg`: with the admissibility condition `t = 0 → s = 0`. -/
theorem capH0_nonneg_of {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ht0 : t = 0 → s = 0) : 0 ≤ capH0 lam t s := by
  exact sbCapH0_nonneg' hlam ht hs ht0

theorem capE_nonneg (lam t s : ℝ) : 0 ≤ capE lam t s := by
  exact sbCapE_nonneg lam t s

theorem cap_exists {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ht0 : t = 0 → s = 0) (hst : s ≤ sTan lam t) :
    ∀ δ > 0, ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y) ∧
      capH0 lam t s - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
      ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ capE lam t s := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have hs0 : s = 0 := ht0 rfl
    subst hs0
    intro δ hδ
    obtain ⟨h', Bh', Bd', hR, hn, hle, hm, he⟩ := sbCap_exists_zero hlam
    exact ⟨h', Bh', Bd', hR, hn, hle, by linarith, he⟩
  · exact sbCap_exists_pos hlam hpos hs hst

/-- Vacuity guard: the plain cap at `t > 0` has positive mass below 1 (`0 < capH0 < 1` for `λ > 0`). -/
theorem capH0_pos_lt_one {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    0 < capH0 lam t 0 ∧ capH0 lam t 0 < 1 := by
  exact ⟨lt_of_lt_of_le (Real.exp_pos _) (sbCapH0_ge hlam.le ht le_rfl), sbCapH0_lt_one hlam ht⟩

end GwPaper.Sg

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmPrune: Eq. (prunelaw) as an identity of the model formulas

Source: paper Sect. 5.1 Eq. (prunelaw) and Appendix C ("coherent cell counts grow as L⁶ while the critical span grows as
L_* ∝ D², so template enumeration costs D¹²"). Model: cost `C = A · N_coh(L_*)` with `N_coh(L) = K L^q` (for `q = 6`, `K` is
`Ncoh 1 τ`, see `PmNcoh.Ncoh_scale`), `L_* = X D²/(0.24 g)`. Then `C = A K (X/(0.24 g))^q D^(2q)`, ratios scale as
`(D₂/D₁)^(2q)`, and `D = (C/(A K (X/0.24g)^q))^(1/(2q))`. The "≈" of Eq. (prunelaw) (C ≈ A N_coh(L_*)) is a model choice.

Proof plan: `unfold Lstar`; `div_pow`, `mul_pow`, `← pow_mul`; `field_simp; ring`. Root: `Real.rpow_natCast`,
`← Real.rpow_mul` (base `D ≥ 0`), `(2q) · (1/(2q)) = 1`, `Real.rpow_one`; the base equals `D^(2q)` by `prunelaw` and `field_simp`.

Helper lemmas: `private` or prefix `pmPrune_`.
-/

open Real

noncomputable section

namespace GwPaper.Pm

/-- Helper: `Lstar X g D ^ q = (X/(0.24 g))^q · D^(2q)` (pure algebra, no hypothesis needed). -/
private lemma pmPrune_Lstar_pow (X g D : ℝ) (q : ℕ) :
    Lstar X g D ^ q = (X / (0.24 * g)) ^ q * D ^ (2 * q) := by
  unfold Lstar
  rw [div_pow, mul_pow, ← pow_mul, div_pow]
  ring

theorem prunelaw (A K X g D : ℝ) (q : ℕ) (hg : g ≠ 0) :
    A * (K * Lstar X g D ^ q) = A * K * (X / (0.24 * g)) ^ q * D ^ (2 * q) := by
  rw [pmPrune_Lstar_pow]
  ring

theorem prunelaw_ratio (K X g D₁ D₂ : ℝ) (q : ℕ) (hK : K ≠ 0) (hX : X ≠ 0) (hg : g ≠ 0) (hD₁ : D₁ ≠ 0) :
    K * Lstar X g D₂ ^ q / (K * Lstar X g D₁ ^ q) = (D₂ / D₁) ^ (2 * q) := by
  have hc : K * (X / (0.24 * g)) ^ q ≠ 0 :=
    mul_ne_zero hK (pow_ne_zero _ (div_ne_zero hX (mul_ne_zero (by norm_num) hg)))
  rw [pmPrune_Lstar_pow, pmPrune_Lstar_pow, ← mul_assoc, ← mul_assoc,
    mul_div_mul_left _ _ hc, div_pow]

theorem prunelaw_root (A K X g D : ℝ) (q : ℕ) (hq : 1 ≤ q) (hA : 0 < A) (hK : 0 < K) (hX : 0 < X) (hg : 0 < g)
    (hD : 0 < D) :
    D = (A * (K * Lstar X g D ^ q) / (A * K * (X / (0.24 * g)) ^ q)) ^ ((1 : ℝ) / (2 * q)) := by
  have hc : A * K * (X / (0.24 * g)) ^ q ≠ 0 := by positivity
  rw [prunelaw A K X g D q hg.ne', mul_div_cancel_left₀ _ hc, ← Real.rpow_natCast,
    ← Real.rpow_mul hD.le]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((2 * q : ℕ) : ℝ) * ((1 : ℝ) / (2 * (q : ℝ))) = 1 := by
    push_cast
    field_simp
  rw [h1, Real.rpow_one]

theorem prunelaw_twelve (A K X g D : ℝ) (hg : g ≠ 0) :
    A * (K * Lstar X g D ^ 6) = A * K * (X / (0.24 * g)) ^ 6 * D ^ 12 := by
  exact prunelaw A K X g D 6 hg

end GwPaper.Pm

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbPermExist
import GwExponent.Algebra.YbPerm
import GwExponent.Algebra.YbK34
import GwExponent.Algebra.YbK5
import GwExponent.Algebra.YbVol3
import GwExponent.Algebra.YbVolStep

/-!
# Yb: assembly of the three interface theorems (`YbAssemble`)

Mathematics. Reduce arbitrary distinct indices `a, b, m` to `0, 1, 2` by a permutation (`YbPermExist`, `YbPerm`), then
split by `k` and compare constants:
* density, `k = 3`: `4/(δR³) ≤ 36 R^{-3}/δ`; `k = 4`: `12/(δR²) ≤ 36 R^{-2}/δ` (`YbK34`);
* density, `k = 5`: `624/R ≤ 1000/R` (`YbK5`, needs `yeNet (ε ∘ σ) = yeNet ε ≠ 0`);
* volume: `2R³δ` (`k = 3`), `4δR · 2R³δ = 8R⁴δ²` (`k = 4`), `4δR · 8R⁴δ² = 32R⁵δ³` (`k = 5`), equal to
  `2 · 4^{k-3} R^k δ^{k-2}` (`YbVol3`, `YbVolStep`).
The hypothesis `δ ≤ 1/2` of the frozen statements is not needed (it holds automatically on nonempty pieces).

Proof plan (about 90 lines).
1. `obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩` (density 3-4 and volume); `obtain ⟨σ, h0, h1, h2⟩ :=
   yb_perm_exists hab ham hbm`; `rw [← h0, ← h1, ← h2, yb_lintegral_piece_comp]` (resp. `yb_volume_piece_comp`).
2. `interval_cases n` (`n ≤ 1` resp. `n ≤ 2` from `hk4`/`hk5`); in each case apply `yb_density3`/`yb_density4`/
   `yb_density5` (for `k = 5`: `(yb_yeNet_comp σ ε).trans_ne hε`) or `yb_volume3`/`yb_volume_step` (`n := 0`, `n := 1`,
   chained with `mul_le_mul_left'`), then `le_trans` with the constant comparison:
   `gcongr`/`mul_le_mul_right'` + `ENNReal.ofReal_le_ofReal`; the rpow: `push_cast`, `Real.rpow_neg hR.le`,
   `Real.rpow_natCast`, `(3:ℝ) - 6 = -(3:ℕ)` by `norm_num`; then `div_le_div_iff₀`, `field_simp`, `nlinarith`/`le_of_eq`.
   Volume: `← ENNReal.ofReal_mul (by positivity)`, `ENNReal.ofReal_le_ofReal`, `ring_nf`/`norm_num` (equalities).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- B1 density bound for `k = 3, 4` (any signs): assembled. -/
theorem yb_piece_density_aux {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (ε : Fin k → Bool) {a b m : Fin k}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece a b m R c δ, φ (yeF ε x) ≤
      ENNReal.ofReal (36 * R ^ ((k : ℝ) - 6) / δ) * ∫⁻ y, φ y := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = m :=
    yb_perm_exists hab ham hbm
  rw [← h0, ← h1, ← h2, yb_lintegral_piece_comp]
  have hn : n ≤ 1 := by omega
  interval_cases n
  · refine (yb_density3 (ε ∘ σ) hR hδ φ hφ).trans ?_
    gcongr ?_ * _
    apply ENNReal.ofReal_le_ofReal
    have e : ((0 + 3 : ℕ) : ℝ) - 6 = -((3 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hR.le, Real.rpow_natCast]
    have key : 36 * (R ^ 3)⁻¹ / δ = 36 / (δ * R ^ 3) := by
      field_simp
    rw [key]
    gcongr
    norm_num
  · refine (yb_density4 (ε ∘ σ) hR hδ φ hφ).trans ?_
    gcongr ?_ * _
    apply ENNReal.ofReal_le_ofReal
    have e : ((1 + 3 : ℕ) : ℝ) - 6 = -((2 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hR.le, Real.rpow_natCast]
    have key : 36 * (R ^ 2)⁻¹ / δ = 36 / (δ * R ^ 2) := by
      field_simp
    rw [key]
    gcongr
    norm_num

/-- B1 density bound for `k = 5` with nonzero net sign: assembled. -/
theorem yb_piece_density5_aux (ε : Fin 5 → Bool) (hε : yeNet ε ≠ 0) {a b m : Fin 5}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece a b m R c δ, φ (yeF ε x) ≤ ENNReal.ofReal (1000 / R) * ∫⁻ y, φ y := by
  obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin 5), σ 0 = a ∧ σ 1 = b ∧ σ 2 = m :=
    yb_perm_exists hab ham hbm
  rw [← h0, ← h1, ← h2, yb_lintegral_piece_comp]
  refine (yb_density5 (ε ∘ σ) ((yb_yeNet_comp σ ε).trans_ne hε) hR hδ φ hφ).trans ?_
  gcongr ?_ * _
  apply ENNReal.ofReal_le_ofReal
  gcongr
  norm_num

/-- B1 volume bound: assembled. -/
theorem yb_piece_volume_aux {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {a b m : Fin k}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    volume (yePiece a b m R c δ) ≤ ENNReal.ofReal (2 * 4 ^ (k - 3) * R ^ k * δ ^ (k - 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = m :=
    yb_perm_exists hab ham hbm
  rw [← h0, ← h1, ← h2, yb_volume_piece_comp]
  have hn : n ≤ 2 := by omega
  have h4 : (0 : ℝ) ≤ 4 * δ * R := by positivity
  interval_cases n
  · refine (yb_volume3 hR hδ).trans (le_of_eq ?_)
    norm_num
  · refine le_trans (yb_volume_step (n := 0) hR hδ) ?_
    refine le_trans (mul_le_mul_right (yb_volume3 hR hδ) _) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul h4]
    congr 1
    norm_num
    ring
  · refine le_trans (yb_volume_step (n := 1) hR hδ) ?_
    refine le_trans (mul_le_mul_right (yb_volume_step (n := 0) hR hδ) _) ?_
    refine le_trans (mul_le_mul_right (mul_le_mul_right (yb_volume3 hR hδ) _) _) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h4]
    congr 1
    norm_num
    ring

end GwExponent.Algebra

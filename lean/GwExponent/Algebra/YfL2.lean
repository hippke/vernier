-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBesselK
import GwExponent.Algebra.YfKerInt
import GwExponent.Algebra.YtBesselT

/-!
# Part Yf, package `YfL2`: `‖f_A‖₂ ≤ ‖A‖_F` for the synthesised kernel and its restriction to the cube

Source: EXTENSION.md sect. D, step (i) of the `YfMain` docstring; Yt's `yt_bessel_lintegral` (Bessel bound one for
lattice times `t₀ + m j / B`, `m` injective; proof pending in part Yt).

Statements (lattice times `ytTimes t₀ B m`, `m` injective, `B > 0`):
* `yfPsi_bessel`: both signed families are Bessel with bound one.
* `yfKer_l2`: `∫⁻ ‖yfKer ε B t A‖ₑ² ≤ ofReal (yeFrob A)`.
* `yfKerC_l2`: the same for `yfKerC` (restriction lowers the norm).
* `yfKerC_memLp`: `MemLp (yfKerC ε B t A T) 2`.

Plan.
* `yfPsi_bessel`: `cases b`. `true`: `simpa [yfPsi] using yt_bessel_lintegral hB t₀ m hm c`. `false`:
  `∑ⱼ cⱼ conj φⱼ = conj (∑ⱼ conj cⱼ φⱼ)` (`map_sum`, `map_mul`, `Complex.conj_conj`), `enorm` of `conj` is unchanged
  (`RCLike.enorm_conj` or via `‖·‖` and `RCLike.norm_conj`), apply `yt_bessel_lintegral hB t₀ m hm (conj ∘ c)` and
  `RCLike.norm_conj` in the right side.
* `yfKer_l2`: unfold `yfKer`, `yeFrob`; `yf_tensor_bessel k (fun i j => yfPsi (ε i) B (ytTimes t₀ B m j))
  (fun i j => (yfPsi_continuous _ _ _).measurable) (fun i c => yfPsi_bessel (ε i) hB t₀ m hm c) A`.
* `yfKerC_l2`: `lintegral_mono` with `‖Set.indicator s f x‖ₑ ≤ ‖f x‖ₑ` (`Set.indicator_apply`, `split_ifs`, `zero_le`;
  or `enorm_indicator_le_enorm_self`), `pow_le_pow_left₀`/`gcongr`; then `yfKer_l2`.
* `yfKerC_memLp`: `⟨yfKerC_aestronglyMeasurable .., ?_⟩`; `eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
  ENNReal.ofNat_ne_top`; `ENNReal.toReal_ofNat`, `ENNReal.rpow_two`/`ENNReal.rpow_natCast`; `lt_of_le_of_lt (yfKerC_l2 ..)
  ENNReal.ofReal_lt_top`. (Alternative: `memLp_two_iff_integrable_sq_norm` + `lintegral` finiteness.)
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yfPsi_bessel (b : Bool) {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (c : Fin n → ℂ) :
    ∫⁻ s : ℝ, ‖∑ j, c j * yfPsi b B (ytTimes t₀ B m j) s‖ₑ ^ 2 ≤ ENNReal.ofReal (∑ j, ‖c j‖ ^ 2) := by
  cases b
  · have h := yt_bessel_lintegral hB t₀ m hm (fun j => (starRingEnd ℂ) (c j))
    have hs : ∀ s : ℝ, ‖∑ j, c j * yfPsi false B (ytTimes t₀ B m j) s‖ₑ =
        ‖∑ j, (starRingEnd ℂ) (c j) * ytPhi B (ytTimes t₀ B m j) s‖ₑ := by
      intro s
      have hc : ∑ j, c j * yfPsi false B (ytTimes t₀ B m j) s =
          (starRingEnd ℂ) (∑ j, (starRingEnd ℂ) (c j) * ytPhi B (ytTimes t₀ B m j) s) := by
        simp [yfPsi, map_sum, map_mul]
      rw [hc, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    simp_rw [hs]
    simpa [Complex.norm_conj] using h
  · simpa [yfPsi] using yt_bessel_lintegral hB t₀ m hm c

theorem yfKer_l2 {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (A : (Fin k → Fin n) → ℂ) :
    ∫⁻ x, ‖yfKer ε B (ytTimes t₀ B m) A x‖ₑ ^ 2 ≤ ENNReal.ofReal (yeFrob A) := by
  unfold yfKer yeFrob
  exact yf_tensor_bessel k (fun i j => yfPsi (ε i) B (ytTimes t₀ B m j))
    (fun i j => (yfPsi_continuous _ _ _).measurable)
    (fun i c => yfPsi_bessel (ε i) hB t₀ m hm c) A

theorem yfKerC_l2 {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (A : (Fin k → Fin n) → ℂ) (T : ℝ) :
    ∫⁻ x, ‖yfKerC ε B (ytTimes t₀ B m) A T x‖ₑ ^ 2 ≤ ENNReal.ofReal (yeFrob A) := by
  refine le_trans (lintegral_mono fun x => ?_) (yfKer_l2 ε hB t₀ m hm A)
  gcongr
  exact eNorm_indicator_le_eNorm_self (f := yfKer ε B (ytTimes t₀ B m) A) (s := yeCube k (T + 1)) (a := x)

theorem yfKerC_memLp {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (A : (Fin k → Fin n) → ℂ) (T : ℝ) :
    MemLp (yfKerC ε B (ytTimes t₀ B m) A T) 2 := by
  have hmeas := yfKerC_aestronglyMeasurable ε B (ytTimes t₀ B m) A T
  have h : eLpNorm (yfKerC ε B (ytTimes t₀ B m) A T) 2 volume < ∞ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact lt_of_le_of_lt (yfKerC_l2 ε hB t₀ m hm A T) ENNReal.ofReal_lt_top
  exact h

end GwExponent.Algebra

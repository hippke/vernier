-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdWsub
import GwExponent.Algebra.YdWlocal
import GwExponent.Algebra.YdWtailNeg
import GwExponent.Algebra.YdWtailPos
import GwExponent.Algebra.YdWlocInt
import GwExponent.Algebra.YdWtailInt

/-!
# Part Yd, package YdWL2: `∫_{-M}^{M} W² ≤ 3·10⁶ (1 + log M)³` for `M ≥ 2`

Statements:
* `yd_W_tail`: for `|c| ≥ 2`, `ydWv c ≤ ydTail c` (cases of `yd_W_tail_neg`, `yd_W_tail_pos`);
* `yd_W_L2'`: for `M ≥ 2`, `∫_{[-M,M]} W(s)² ds ≤ 3·10⁶ (1 + log M)³` (gives `yd_W_L2` with `C_w = 3·10⁶`).
Source: EXTENSION.md sect. C (`‖W‖_{L²([-M,M])} ≲ (1 + log(2+M))^{3/2}`); numerics of the architect:
`∫_{-M}^{M} W² ≈ 858, 1548, 2519, 3821` for `M = 1, 10, 100, 1000`.

Proof plan.
* `yd_W_tail`: `2 ≤ |c|` gives `c ≤ -2 ∨ 2 ≤ c` (`le_abs'`); apply the two packages.
* `yd_W_L2'`.
  1. `yd_W_sub`: `yeW s = ydWv (s - 1/96)`; translation `c = s - 1/96`:
     `∫⁻ s in Icc (-M) M, ydWv (s - 1/96) ^ 2 = ∫⁻ c in Icc (-M - 1/96) (M - 1/96), ydWv c ^ 2`
     (`← lintegral_indicator`, `lintegral_add_right_eq_self` / `lintegral_sub_right_eq_self` with the indicator of
     the translated set, or `(measurePreserving_sub_right volume (1/96)).setLIntegral_comp_preimage_emb`).
  2. `Icc (-M - 1/96) (M - 1/96) ⊆ Icc (-2) 2 ∪ {c | 2 ≤ |c| ∧ |c| ≤ M + 1}` (case split on `|c| ≤ 2`);
     `setLIntegral_mono_set` (`lintegral_mono_set`) and `lintegral_union_le`.
  3. Local part: `setLIntegral_mono_ae` (or `lintegral_mono_ae` on the restricted measure): off the finite set
     `{0, 1/32}` (null: `(Set.toFinite _).measure_zero`), `ydWv c ^ 2 ≤ ofReal (ydLoc c) ^ 2` by `yd_W_local` and
     `pow_le_pow_left`; then `yd_loc_int`.
  4. Tail part: pointwise `yd_W_tail`; then `yd_tail_int (M + 1)`.
  5. Arithmetic: `1 + log (M + 1) ≤ 2 (1 + log M)` (`log (M+1) ≤ log (2M) = log 2 + log M`, `Real.log_two_lt_d9`),
     `1 ≤ (1 + log M) ^ 3` (`log M ≥ 0`), so `2·10⁶ + 2·10⁴ (1 + log (M+1))³ ≤ (2·10⁶ + 1.6·10⁵)(1 + log M)³
     ≤ 3·10⁶ (1 + log M)³`; `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The tail bound for `|c| ≥ 2`. -/
theorem yd_W_tail (c : ℝ) (hc : 2 ≤ |c|) : ydWv c ≤ ENNReal.ofReal (ydTail c) := by
  rcases le_abs'.mp hc with h | h
  · exact yd_W_tail_neg c h
  · exact yd_W_tail_pos c h

/-- Translation `c = s - 1/96` of the integral over `[-M, M]`. -/
private lemma yd_translate (f : ℝ → ℝ≥0∞) (M : ℝ) :
    ∫⁻ s in Set.Icc (-M) M, f (s - 1 / 96) =
      ∫⁻ c in Set.Icc (-M - 1 / 96) (M - 1 / 96), f c := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) (1 / 96 : ℝ)
  have hme : MeasurableEmbedding (fun s : ℝ => s - 1 / 96) :=
    (Homeomorph.subRight (1 / 96 : ℝ)).measurableEmbedding
  have := hmp.setLIntegral_comp_preimage_emb hme f (Set.Icc (-M - 1 / 96) (M - 1 / 96))
  have hpre : (fun s : ℝ => s - 1 / 96) ⁻¹' Set.Icc (-M - 1 / 96) (M - 1 / 96) =
      Set.Icc (-M) M := by
    ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at this
  exact this

/-- The local part: `∫_{[-2,2]} W² ≤ 2·10⁶`. -/
private lemma yd_local_part :
    ∫⁻ c in Set.Icc (-2 : ℝ) 2, ydWv c ^ 2 ≤ ENNReal.ofReal (2 * 10 ^ 6) := by
  refine le_trans ?_ yd_loc_int
  refine lintegral_mono_ae ?_
  have hnull : ∀ᵐ c : ℝ ∂(volume : Measure ℝ), c ∉ ({0, 1 / 32} : Set ℝ) :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ((Set.toFinite _).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with c hc hn
  have h0 : c ≠ 0 := fun h => hn (by simp [h])
  have ha : c ≠ 1 / 32 := fun h => hn (by simp [h])
  have habs : |c| ≤ 2 := abs_le.mpr ⟨hc.1, hc.2⟩
  exact pow_le_pow_left₀ (zero_le) (yd_W_local c habs h0 ha) 2

/-- The tail part: `∫_{2 ≤ |c| ≤ X} W² ≤ 2·10⁴ (1 + log X)³`. -/
private lemma yd_tail_part (X : ℝ) (hX : 2 ≤ X) :
    ∫⁻ c in {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X}, ydWv c ^ 2 ≤
      ENNReal.ofReal (2 * 10 ^ 4 * (1 + Real.log X) ^ 3) := by
  refine le_trans ?_ (yd_tail_int X hX)
  refine setLIntegral_mono' ?_ ?_
  · exact (measurableSet_le measurable_const measurable_abs).inter
      (measurableSet_le measurable_abs measurable_const)
  · intro c hc
    exact pow_le_pow_left₀ (zero_le) (yd_W_tail c hc.1) 2

/-- `∫_{-M}^{M} W² ≤ 3·10⁶ (1 + log M)³` for `M ≥ 2`. -/
theorem yd_W_L2' (M : ℝ) (hM : 2 ≤ M) :
    ∫⁻ s in Set.Icc (-M) M, yeW s ^ 2 ≤ ENNReal.ofReal (3 * 10 ^ 6 * (1 + Real.log M) ^ 3) := by
  have h1 : ∫⁻ s in Set.Icc (-M) M, yeW s ^ 2 =
      ∫⁻ s in Set.Icc (-M) M, (fun c => ydWv c ^ 2) (s - 1 / 96) := by
    refine lintegral_congr fun s => ?_
    simp only [yd_W_sub s]
  rw [h1, yd_translate (fun c => ydWv c ^ 2) M]
  have hsub : Set.Icc (-M - 1 / 96) (M - 1 / 96) ⊆
      Set.Icc (-2 : ℝ) 2 ∪ {c : ℝ | 2 ≤ |c| ∧ |c| ≤ M + 1} := by
    intro c hc
    by_cases h : |c| ≤ 2
    · left; exact abs_le.mp h
    · right
      refine ⟨(not_le.mp h).le, ?_⟩
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlog : Real.log (M + 1) ≤ Real.log M + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  calc ∫⁻ c in Set.Icc (-M - 1 / 96) (M - 1 / 96), ydWv c ^ 2
      ≤ ∫⁻ c in Set.Icc (-2 : ℝ) 2 ∪ {c : ℝ | 2 ≤ |c| ∧ |c| ≤ M + 1}, ydWv c ^ 2 :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ c in Set.Icc (-2 : ℝ) 2, ydWv c ^ 2) +
        ∫⁻ c in {c : ℝ | 2 ≤ |c| ∧ |c| ≤ M + 1}, ydWv c ^ 2 := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * 10 ^ 6) +
        ENNReal.ofReal (2 * 10 ^ 4 * (1 + Real.log (M + 1)) ^ 3) :=
        add_le_add yd_local_part (yd_tail_part (M + 1) (by linarith))
    _ ≤ ENNReal.ofReal (3 * 10 ^ 6 * (1 + Real.log M) ^ 3) := by
        rw [← ENNReal.ofReal_add (by norm_num)
          (by have := Real.log_pos (show (1:ℝ) < M + 1 by linarith)
              positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hL : 0 ≤ 1 + Real.log M := by linarith
        have hL1 : 1 ≤ 1 + Real.log M := by linarith
        have hA : 1 + Real.log (M + 1) ≤ 2 * (1 + Real.log M) := by linarith
        have hB : (1 + Real.log (M + 1)) ^ 3 ≤ (2 * (1 + Real.log M)) ^ 3 :=
          pow_le_pow_left₀ (by have := Real.log_pos (show (1:ℝ) < M + 1 by linarith); linarith) hA 3
        have hC : 1 ≤ (1 + Real.log M) ^ 3 := one_le_pow₀ hL1
        nlinarith [hB, hC]

end GwExponent.Algebra

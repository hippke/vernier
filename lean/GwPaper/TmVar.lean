-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmMarginal

/-!
# Tm: L¹ deviation of a weighted sum of independent bounded cells

For `A : X → ℝ` with `0 ≤ A ≤ l` and weights `0 ≤ w a ≤ wm`, under the product law `nullF Na ν`,
  ∫ |∑ₐ w a (A (f a) − E A)| ≤ √(wm · (∑ₐ w a) · l · E A).

Proof plan (about 120 lines).
1. Write `Z f = ∑ a, w a * (A (f a) - m)`, `m = ∫ A dν`. `Z` is measurable and bounded (|Z| ≤ ∑ w a · l), hence
   in L² of the probability measure `nullF Na ν` (`isProbabilityMeasure_nullF`).
2. `∫ |Z| ≤ √(∫ Z²)`: Cauchy–Schwarz / Jensen for a probability measure
   (`integral_mul_le_Lp_mul_Lq_of_nonneg` with p = q = 2 and the constant 1, or `ConvexOn.map_integral_le` with
   `x ↦ x²` and `Real.sqrt_le_sqrt`).
3. Expand `Z² = ∑ a ∑ a' w a w a' (A(f a) − m)(A(f a') − m)` (`Finset.sum_mul_sum`), integrate termwise
   (`integral_finset_sum`); for `a ≠ a'` the term is `w a w a' (∫ (A − m)) (∫ (A − m)) = 0` by
   `integral_nullF_eval_mul` and `∫ (A − m) = 0`; for `a = a'` it is `w a² ∫ (A − m)² ≤ w a² ∫ A²`
   (`integral_nullF_eval`; `∫ (A − m)² = ∫ A² − m² ≤ ∫ A²`).
4. `∫ A² ≤ l ∫ A` (pointwise `A² ≤ l A` from `0 ≤ A ≤ l`), and `∑ w a² ≤ wm ∑ w a`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

private lemma tmvar_abs_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) :
    (∫ ω, |Z ω| ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
  have hm : MemLp (fun ω => |Z ω|) 2 μ :=
    MemLp.of_bound (hZ.abs.aestronglyMeasurable) C (Filter.Eventually.of_forall (fun ω => by
      simpa using hC ω))
  have h1 := ProbabilityTheory.variance_eq_sub (μ := μ) hm
  have h2 := ProbabilityTheory.variance_nonneg (fun ω => |Z ω|) μ
  rw [h1] at h2
  have h3 : (fun ω => |Z ω|) ^ 2 = fun ω => Z ω ^ 2 := by
    funext ω; simp [sq_abs]
  rw [h3] at h2
  linarith

theorem integral_abs_wsum_le (Na : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] (A : X → ℝ) (hA : Measurable A)
    (l : ℝ) (hA0 : ∀ x, 0 ≤ A x) (hAl : ∀ x, A x ≤ l) (w : Fin Na → ℝ) (wm : ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hwm : ∀ a, w a ≤ wm) :
    ∫ f, |∑ a, w a * (A (f a) - ∫ x, A x ∂ν)| ∂(nullF Na ν) ≤
      Real.sqrt (wm * (∑ a, w a) * l * ∫ x, A x ∂ν) := by
  set m : ℝ := ∫ x, A x ∂ν with hmdef
  have hAi : Integrable A ν := Integrable.of_bound hA.aestronglyMeasurable l
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hA0 x)]; exact hAl x))
  have hm0 : 0 ≤ m := integral_nonneg hA0
  have hml : m ≤ l := by
    have := integral_mono hAi (integrable_const l) (fun x => hAl x)
    simpa [hmdef] using this
  have hl : 0 ≤ l := le_trans hm0 hml
  have hlm : 0 ≤ l * m := mul_nonneg hl hm0
  -- B = A - m
  set B : X → ℝ := fun x => A x - m with hB
  have hBm : Measurable B := hA.sub_const m
  have hBb : ∀ x, |B x| ≤ l + |m| := fun x => by
    have h1 : |A x| ≤ l := by rw [abs_of_nonneg (hA0 x)]; exact hAl x
    calc |B x| = |A x - m| := rfl
      _ ≤ |A x| + |m| := abs_sub _ _
      _ ≤ l + |m| := by linarith
  have hBi : Integrable B ν := Integrable.of_bound hBm.aestronglyMeasurable (l + |m|)
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hBb x))
  have hBint : ∫ x, B x ∂ν = 0 := by
    simp only [hB]
    rw [integral_sub hAi (integrable_const m)]
    simp [hmdef]
  have hB2 : ∫ x, B x ^ 2 ∂ν ≤ l * m := by
    have hA2i : Integrable (fun x => A x ^ 2) ν := Integrable.of_bound (hA.pow_const 2).aestronglyMeasurable (l ^ 2)
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := hA0 x; have := hAl x
        nlinarith))
    have hexp : ∫ x, B x ^ 2 ∂ν = ∫ x, A x ^ 2 ∂ν - m ^ 2 := by
      have : (fun x => B x ^ 2) = fun x => (A x ^ 2 - (2 * m) * A x) + m ^ 2 := by
        funext x; simp only [hB]; ring
      have e1 : ∫ x, (A x ^ 2 - (2 * m) * A x + m ^ 2) ∂ν =
          ∫ x, (A x ^ 2 - (2 * m) * A x) ∂ν + ∫ x, m ^ 2 ∂ν :=
        integral_add (f := fun x => A x ^ 2 - (2 * m) * A x) (g := fun _ => m ^ 2)
          (hA2i.sub (hAi.const_mul _)) (integrable_const _)
      have e2 : ∫ x, (A x ^ 2 - (2 * m) * A x) ∂ν = ∫ x, A x ^ 2 ∂ν - ∫ x, (2 * m) * A x ∂ν :=
        integral_sub hA2i (hAi.const_mul _)
      rw [this, e1, e2, integral_const_mul]
      simp [hmdef]; ring
    have hle : ∫ x, A x ^ 2 ∂ν ≤ l * m := by
      have := integral_mono hA2i (hAi.const_mul l) (fun x => by
        have := hA0 x; have := hAl x
        show A x ^ 2 ≤ l * A x
        nlinarith)
      rwa [integral_const_mul] at this
    rw [hexp]; nlinarith [sq_nonneg m]
  -- Z
  set Z : (Fin Na → X) → ℝ := fun f => ∑ a, w a * B (f a) with hZdef
  have hZm : Measurable Z := by
    simp only [hZdef]
    exact Finset.measurable_sum _ (fun a _ => (hBm.comp (measurable_pi_apply a)).const_mul _)
  have hZb : ∀ f, |Z f| ≤ (∑ a, w a) * (l + |m|) := by
    intro f
    calc |Z f| ≤ ∑ a, |w a * B (f a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, w a * (l + |m|) := Finset.sum_le_sum (fun a _ => by
          rw [abs_mul, abs_of_nonneg (hw0 a)]
          exact mul_le_mul_of_nonneg_left (hBb _) (hw0 a))
      _ = _ := by rw [Finset.sum_mul]
  have hsq := tmvar_abs_sq_le (nullF Na ν) Z hZm _ hZb
  -- second moment
  have hcross : ∀ a a' : Fin Na, ∫ f, B (f a) * B (f a') ∂(nullF Na ν) =
      if a = a' then ∫ x, B x ^ 2 ∂ν else 0 := by
    intro a a'
    by_cases h : a = a'
    · subst h
      simp only [ite_true]
      have := integral_nullF_eval Na ν a (fun x => B x ^ 2) (hBm.pow_const 2)
      simp only [← sq] at *
      exact this
    · simp only [h, ite_false]
      rw [integral_nullF_eval_mul Na ν a a' h B B hBm hBm, hBint]; simp
  have hBBi : ∀ a a' : Fin Na, Integrable (fun f : Fin Na → X => B (f a) * B (f a')) (nullF Na ν) := by
    intro a a'
    refine Integrable.of_bound ((hBm.comp (measurable_pi_apply a)).mul (hBm.comp (measurable_pi_apply a'))).aestronglyMeasurable
      ((l + |m|) * (l + |m|)) (Filter.Eventually.of_forall (fun f => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBb _) (hBb _) (abs_nonneg _) (by positivity)
  have hZ2 : ∫ f, Z f ^ 2 ∂(nullF Na ν) = ∑ a, w a ^ 2 * ∫ x, B x ^ 2 ∂ν := by
    have : ∀ f, Z f ^ 2 = ∑ a, ∑ a', (w a * w a') * (B (f a) * B (f a')) := by
      intro f
      simp only [hZdef, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => by ring))
    simp_rw [this]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun a' _ => (hBBi a a').const_mul _))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum _ (fun a' _ => (hBBi a a').const_mul _)]
    simp_rw [integral_const_mul, hcross]
    simp [Finset.sum_ite_eq, sq]
  have hsum2 : ∑ a, w a ^ 2 ≤ wm * ∑ a, w a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => by nlinarith [hw0 a, hwm a])
  have hfin : (∫ f, |Z f| ∂(nullF Na ν)) ^ 2 ≤ wm * (∑ a, w a) * l * m := by
    calc (∫ f, |Z f| ∂(nullF Na ν)) ^ 2 ≤ ∫ f, Z f ^ 2 ∂(nullF Na ν) := hsq
      _ = ∑ a, w a ^ 2 * ∫ x, B x ^ 2 ∂ν := hZ2
      _ ≤ ∑ a, w a ^ 2 * (l * m) := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left hB2 (sq_nonneg _))
      _ = (∑ a, w a ^ 2) * (l * m) := by rw [Finset.sum_mul]
      _ ≤ (wm * ∑ a, w a) * (l * m) := mul_le_mul_of_nonneg_right hsum2 hlm
      _ = _ := by ring
  exact Real.le_sqrt_of_sq_le hfin

end GwPaper.Tm

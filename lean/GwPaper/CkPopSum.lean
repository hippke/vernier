-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkPopMix
import GwPaper.CkNumFinal
import GwPaper.CkNumTable
import GwPaper.IdQtailMono
import GwPaper.CkCellIdx

/-!
# CkPopSum: `(1 - ε) ∫_0^1 B(λ(D,c)) dc ≥ 9/10` for `0 < D ≤ 141`

## Plan
* `∫ ckB (λ(D,c)) dc = Σ_a ω_a ∫ Q(t_a; λ(D,c)) dc` (`intervalIntegral.integral_finset_sum`, `integral_const_mul`;
  integrability as in `CkPopMix`), `≥ Σ_a ω_a (S₁₅₀ - Σ_j ckWup_j (…))` (`ck_pop_mix` with `ck_T_nonneg`, `ck_om_nonneg`)
  `≥ 9/10 + ε` (`ck_num_final`).
* `∫ ckB ≤ 1` (`ckB ≤ Σ ω_a = 1` since `Q ≤ 1`: `id_Qtail_le_one`), so `(1 - ε) I ≥ I - ε ≥ 9/10`.
Expected 60-120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Telescoping of the Abel weights (generic in the running-minimum sequence). -/
private lemma ckps_tele (f : ℕ → ℚ) : ∀ n : ℕ,
    ∑ a ∈ Finset.range (n + 1), (if a = 0 then f 0 else f a - f (a - 1)) = f n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    ring

/-- The Abel weights sum to one. -/
private lemma ckps_om_sum : ∑ a ∈ Finset.range 122, ckOm a = 1 := by
  rw [show (122 : ℕ) = 120 + 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_congr rfl (g := fun a => if a = 0 then ckWt 0 else ckWt a - ckWt (a - 1))
      (fun a ha => by
        have ha' : a ≤ 120 := by have := Finset.mem_range.1 ha; omega
        unfold ckOm
        by_cases h0 : a = 0
        · simp [h0]
        · simp [h0, ha'])]
  rw [ckps_tele ckWt 120]
  unfold ckOm
  simp

/-- Integrability of one tail `c ↦ Q(t_a; λ(D,c))` on `[0, 1]`. -/
private lemma ckps_Q_int (D : ℝ) (a : ℕ) :
    IntervalIntegrable (fun c : ℝ => GwQ1.Qtail (ckT a) (GwQ1.lamOf D c))
      MeasureTheory.volume 0 1 := by
  have hT : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ) := by exact_mod_cast ck_T_nonneg a
  have hm := GwPaper.Ik.ig_measurable_Qtail D hT
  have hb : IntegrableOn (fun c : ℝ => GwQ1.Qtail (ckT a) (GwQ1.lamOf D c)) (Set.Icc 0 1) := by
    refine (MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      hm.aestronglyMeasurable ?_)
    refine Filter.Eventually.of_forall fun c => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (GwPaper.Ik.id_Qtail_nonneg hT (GwQ1.lamOf_nonneg D c))]
    exact GwPaper.Ik.id_Qtail_le_one hT (GwQ1.lamOf_nonneg D c)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact hb

/-- Integrability of one Abel term on `[0, 1]`. -/
private lemma ckps_term_int (D : ℝ) (a : ℕ) :
    IntervalIntegrable (fun c : ℝ => ((ckOm a : ℚ) : ℝ) * GwQ1.Qtail (ckT a) (GwQ1.lamOf D c))
      MeasureTheory.volume 0 1 :=
  (ckps_Q_int D a).const_mul _

theorem ck_pop_final {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 141) :
    (9 : ℝ) / 10 ≤ (1 - (ckEps : ℝ)) * ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) := by
  -- Linearity: the integral of the Abel mixture is the Abel mixture of the integrals.
  have hsplit : ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) =
      ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) *
        ∫ c in (0 : ℝ)..1, GwQ1.Qtail (ckT a) (GwQ1.lamOf D c) := by
    simp only [ckB]
    rw [intervalIntegral.integral_finsetSum (fun a _ => ckps_term_int D a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  -- Lower bound from the population mixture bound and the final numerics.
  have hlow : ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) *
      (GwQ1.chiSf 151 (ckT a) - ∑ j ∈ Finset.range 150,
        ((ckWup j : ℚ) : ℝ) * (GwQ1.chiSf 151 (ckT a) - GwQ1.chiSf (j + 1) (ckT a))) ≤
      ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) *
        ∫ c in (0 : ℝ)..1, GwQ1.Qtail (ckT a) (GwQ1.lamOf D c) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hom : (0 : ℝ) ≤ ((ckOm a : ℚ) : ℝ) := by
      exact_mod_cast ck_om_nonneg a (Finset.mem_range.1 ha)
    have hT : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ) := by exact_mod_cast ck_T_nonneg a
    exact mul_le_mul_of_nonneg_left (ck_pop_mix hD0 hD hT) hom
  have hnum := ck_num_final
  have hIlow : (9 : ℝ) / 10 + (ckEps : ℝ) ≤ ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) := by
    rw [hsplit]; linarith
  -- Upper bound: `ckB ≤ Σ ω = 1` since `Q ≤ 1`.
  have hom_sum : ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, ckps_om_sum]; simp
  have hI1 : ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) ≤ 1 := by
    rw [hsplit]
    have hQ1 : ∀ a ∈ Finset.range 122, ∫ c in (0 : ℝ)..1, GwQ1.Qtail (ckT a) (GwQ1.lamOf D c) ≤ 1 := by
      intro a _
      have hT : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ) := by exact_mod_cast ck_T_nonneg a
      have := intervalIntegral.integral_mono_on zero_le_one (ckps_Q_int D a) intervalIntegrable_const
        (fun c _ => GwPaper.Ik.id_Qtail_le_one hT (GwQ1.lamOf_nonneg D c))
      simpa using this
    calc ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) *
          ∫ c in (0 : ℝ)..1, GwQ1.Qtail (ckT a) (GwQ1.lamOf D c)
        ≤ ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) * 1 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hom : (0 : ℝ) ≤ ((ckOm a : ℚ) : ℝ) := by
            exact_mod_cast ck_om_nonneg a (Finset.mem_range.1 ha)
          exact mul_le_mul_of_nonneg_left (hQ1 a ha) hom
      _ = 1 := by simp only [mul_one]; exact hom_sum
  have hε : (0 : ℝ) ≤ (ckEps : ℝ) := by
    unfold ckEps; norm_num
  have hεI : (ckEps : ℝ) * (∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c)) ≤ (ckEps : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hI1 hε
  nlinarith [hIlow, hεI]

end GwPaper.Cr

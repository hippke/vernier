-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDirRound
import GwPaper.CkCellIdx

/-!
# CkStepRule: the step rule is measurable, has countable range and whitened length `≤ 0.45`

## Plan
* `ck_stepRule_measurable`: `Measurable.ite` on the measurable region (continuous functions, `measurableSet_le/lt`),
  in the branch `(fun p => ((ckTau (ckCellA …) (ckCellB …) : ℚ) : ℝ)) • ckDir p.2`: `ckCellA`, `ckCellB` are measurable
  (`Nat.floor` measurable: `measurable_natFloor`/`Nat.measurable_floor`), a function of a natural number pair is measurable
  (`measurable_from_nat`/`Measurable.of_discrete` composed), `ck_dir_measurable`.
* `ck_stepRule_countable`: range `⊆ {0} ∪ (fun q : ℕ × ℕ × (Fin 3 → ℝ) => ckTau q.1 q.2.1 • q.2.2) '' (univ ×ˢ univ ×ˢ range ckDir)`;
  `ck_dir_countable`, `Set.Countable.image`, `Set.countable_univ` on `ℕ × ℕ`.
* `ck_stepRule_norm`: zero branch trivial; else `‖τ • ckDir g‖ = τ ‖ckDir g‖ ≤ τ ≤ 9/20` (`ck_dir_unit` or `‖ckDir 0‖ = 0`).
Expected 80-160 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma cksr_twoF_cont : Continuous (twoF : V4 → ℝ) := by
  unfold twoF
  fun_prop

private lemma cksr_nonneg (g : Fin 3 → ℝ) : 0 ≤ ckNorm3 g := Real.sqrt_nonneg _

private lemma cksr_norm_cont : Continuous ckNorm3 := by
  unfold ckNorm3
  fun_prop

private lemma cksr_smul (c : ℝ) (g : Fin 3 → ℝ) : ckNorm3 (c • g) = |c| * ckNorm3 g := by
  unfold ckNorm3
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma cksr_dir_norm (g : Fin 3 → ℝ) : ckNorm3 (ckDir g) ≤ 1 := by
  by_cases hg : g = 0
  · subst hg
    have : ckDir (0 : Fin 3 → ℝ) = 0 := by simp [ckDir, ckNorm3]
    rw [this]
    simp [ckNorm3]
  · have h := ck_dir_unit hg
    unfold ckNorm3
    rw [h]
    simp

theorem ck_stepRule_measurable : Measurable (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2) := by
  have hF : Measurable (fun p : V4 × (Fin 3 → ℝ) => twoF p.1) :=
    (cksr_twoF_cont.measurable).comp measurable_fst
  have hS : Measurable (fun p : V4 × (Fin 3 → ℝ) => Real.sqrt (twoF p.1)) :=
    hF.sqrt
  have hN : Measurable (fun p : V4 × (Fin 3 → ℝ) => ckNorm3 p.2) :=
    (cksr_norm_cont.measurable).comp measurable_snd
  have hA : Measurable (fun p : V4 × (Fin 3 → ℝ) => ckCellA (Real.sqrt (twoF p.1))) := by
    unfold ckCellA
    exact Nat.measurable_floor.comp ((hS.sub_const _).mul_const _)
  have hB : Measurable (fun p : V4 × (Fin 3 → ℝ) => ckCellB (ckNorm3 p.2)) := by
    unfold ckCellB
    exact Nat.measurable_floor.comp (hN.const_mul _)
  have hAB := hA.prodMk hB
  have hQ : MeasurableSet {q : ℕ × ℕ | ckTau q.1 q.2 ≤ ckTmax} := (Set.to_countable _).measurableSet
  have h4 : MeasurableSet {p : V4 × (Fin 3 → ℝ) |
      ckTau (ckCellA (Real.sqrt (twoF p.1))) (ckCellB (ckNorm3 p.2)) ≤ ckTmax} := hAB hQ
  have h1 : MeasurableSet {p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1)} :=
    measurableSet_le measurable_const hS
  have h2 : MeasurableSet {p : V4 × (Fin 3 → ℝ) | twoF p.1 < xThr} :=
    measurableSet_lt hF measurable_const
  have h3 : MeasurableSet {p : V4 × (Fin 3 → ℝ) | ckNorm3 p.2 < 6} :=
    measurableSet_lt hN measurable_const
  have hset : MeasurableSet {p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧
      ckNorm3 p.2 < 6 ∧ ckTau (ckCellA (Real.sqrt (twoF p.1))) (ckCellB (ckNorm3 p.2)) ≤ ckTmax} :=
    h1.inter (h2.inter (h3.inter h4))
  unfold ckStepRule
  refine Measurable.ite hset ?_ measurable_const
  have hT : Measurable (fun q : ℕ × ℕ => ((ckTau q.1 q.2 : ℚ) : ℝ)) := measurable_of_countable _
  exact (hT.comp hAB).smul (ck_dir_measurable.comp measurable_snd)

theorem ck_stepRule_countable : (Set.range (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2)).Countable := by
  let f : (ℕ × ℕ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun q => ((ckTau q.1.1 q.1.2 : ℚ) : ℝ) • q.2
  have hc : (f '' ((Set.univ : Set (ℕ × ℕ)) ×ˢ Set.range ckDir)).Countable :=
    (Set.countable_univ.prod ck_dir_countable).image f
  have h0 : ({0} : Set (Fin 3 → ℝ)).Countable := Set.countable_singleton _
  refine (h0.union hc).mono ?_
  rintro _ ⟨p, rfl⟩
  unfold ckStepRule
  beta_reduce
  split_ifs with h
  · exact Or.inr ⟨((ckCellA (Real.sqrt (twoF p.1)), ckCellB (ckNorm3 p.2)), ckDir p.2),
      ⟨trivial, ⟨p.2, rfl⟩⟩, rfl⟩
  · exact Or.inl rfl

theorem ck_stepRule_norm (d0 : V4) (g : Fin 3 → ℝ) : ckNorm3 (ckStepRule d0 g) ≤ 9 / 20 := by
  unfold ckStepRule
  split_ifs with h
  · obtain ⟨-, -, -, h4⟩ := h
    have hτ : ((ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) ≤ 9 / 20 := by
      have : ((ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) ≤ ((ckTmax : ℚ) : ℝ) :=
        by exact_mod_cast h4
      simpa [ckTmax] using this
    have hτ0 : 0 ≤ ((ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) := by
        unfold ckTau ckRho ckKap ckR
        positivity
      exact_mod_cast this
    rw [cksr_smul, abs_of_nonneg hτ0]
    calc _ ≤ ((ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (cksr_dir_norm g) hτ0
      _ ≤ 9 / 20 := by linarith
  · have : ckNorm3 (0 : Fin 3 → ℝ) = 0 := by simp [ckNorm3]
    rw [this]; norm_num

end GwPaper.Cr

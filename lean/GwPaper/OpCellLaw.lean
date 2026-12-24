-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpAmp
import GwQ4.Gauss
import GwQ4.Density

/-!
# OpCellLaw: laws of the 2F values of 4-vector cells

* `op_stdG4_twoF`: `|Z|² ~ χ²₄` for `Z ~ N(0, I₄)` (GwQ2's `chi4`).
* `op_stdG4_shift_twoF`: `|Z + A|² ~ ncx2(|A|²)` for every `A` (direction-free).
* `op_cell_null_law`: the null law of the 2F vector is `GwQ2.nullLaw n chi4`.
* `op_cell_plant`: for fixed population parameters `p = (c, sign, ψ, φ)` the planted 2F vector has law
  `GwQ2.plantedLaw n chi4 (ncx2 (λ(D,c)))`.

## Proof plan
* `op_stdG4_twoF`: `GwQ4.law_sumsq_eq_ncx2 0 0` (`simp`), then `ncx2 0 = chi2 1` (`GwQ1.ncx2` at `λ = 0`: `poisW 0 j` is
  `1` at `j = 0` and `0` otherwise, `Measure.sum` of one term; or an existing lemma in GwQ1/GwQ4 — grep `ncx2_zero`) and
  `GwQ4.chi4_eq_chi2` (or the analogous identification of `GwQ2.chi4` with `GwQ1.chi2 1`; grep `chi4` in `GwQ4/`).
* `op_stdG4_shift_twoF`: `Measure.map_map` (`(· + A)` and `twoF4` measurable: `by fun_prop`), the composite is
  `fun x => ∑ k, (x k + A k)^2`, then `GwQ4.law_sumsq_eq_ncx2 A lam h`.
* `op_cell_null_law`: `MeasureTheory.Measure.pi_map_pi` (each coordinate map `twoF4` measurable) + `op_stdG4_twoF`.
* `op_cell_plant`: `Measure.map_map`; the composite `z ↦ twoFvec n (plantMap n u D (p, z))` equals
  `z ↦ fun i => (Function.update (fun _ => twoF4) u (fun w => twoF4 (w + a))) i (z i)` with
  `a = √(R D) • physAmp p.1 p.2` (`funext`, `Function.update_apply`, `split_ifs`); `Measure.pi_map_pi`;
  coordinate laws by `op_stdG4_twoF` / `op_stdG4_shift_twoF` with `∑ a k² = R(D) g(c) = lamOf D c`
  (`op_physAmp_normSq`, `Real.sq_sqrt (GwQ1.Rdepth_nonneg D)`, `Finset.mul_sum`); `Real.toNNReal` coercion:
  `Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)`. `Function.update` of the family of laws: `congr 1; funext i; by_cases i = u`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

instance stdG4_isProbabilityMeasure : IsProbabilityMeasure stdG4 := by
  unfold stdG4
  infer_instance

private lemma op_twoF4_measurable : Measurable twoF4 := by
  unfold twoF4
  fun_prop

theorem op_stdG4_twoF : stdG4.map twoF4 = GwQ2.chi4 := by
  have h := GwQ1.law_sumsq_eq_ncx2 (0 : Fin 4 → ℝ) 0 (by simp)
  simp only [Pi.zero_apply, add_zero] at h
  rw [GwQ1.chi4_eq_chi2, ← GwQ1.ncx2_zero]
  exact h

theorem op_stdG4_shift_twoF (A : V4) (lam : ℝ≥0) (h : ∑ k, A k ^ 2 = lam) :
    (stdG4.map (fun z => z + A)).map twoF4 = GwQ1.ncx2 lam := by
  have hmeas : Measurable fun z : V4 => z + A := by fun_prop
  rw [Measure.map_map op_twoF4_measurable hmeas]
  exact GwQ1.law_sumsq_eq_ncx2 A lam h

theorem op_cell_null_law (n : ℕ) : (cellNull n).map (twoFvec n) = GwQ2.nullLaw n GwQ2.chi4 := by
  have hfun : twoFvec n = fun x i => (fun _ : Fin n => twoF4) i (x i) := rfl
  rw [hfun, cellNull]
  refine (Measure.pi_map_pi (μ := fun _ : Fin n => stdG4) (f := fun _ : Fin n => twoF4)
    (fun _ => op_twoF4_measurable.aemeasurable)).trans ?_
  unfold GwQ2.nullLaw
  congr 1
  funext i
  exact op_stdG4_twoF

theorem op_cell_plant (n : ℕ) (u : Fin n) (D : ℝ) (p : ℝ × Bool × ℝ × ℝ) :
    ((cellNull n).map (fun z => plantMap n u D (p, z))).map (twoFvec n) =
      GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 (GwQ1.lamOf D p.1).toNNReal) u := by
  -- the planted amplitude and its squared norm
  have hsum : ∑ k, (Real.sqrt (GwQ1.Rdepth D) • physAmp p.1 p.2) k ^ 2
      = ((GwQ1.lamOf D p.1).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D p.1)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, op_physAmp_normSq, Real.sq_sqrt (GwQ1.Rdepth_nonneg D)]
    rfl
  -- measurability of the planting map in the cell configuration
  have hP : Measurable (fun z : Fin n → V4 => plantMap n u D (p, z)) := by
    unfold plantMap
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = u
    · subst hi
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hi]
      fun_prop
  have hTV : Measurable (twoFvec n) :=
    Measurable.of_eval fun i => op_twoF4_measurable.comp (measurable_pi_apply i)
  -- the composite is a coordinatewise map of the product measure
  set a : V4 := Real.sqrt (GwQ1.Rdepth D) • physAmp p.1 p.2 with ha
  set G : Fin n → V4 → ℝ :=
    Function.update (fun _ : Fin n => twoF4) u (fun w : V4 => twoF4 (w + a)) with hG
  have hfun : (twoFvec n ∘ fun z => plantMap n u D (p, z)) = fun z i => G i (z i) := by
    funext z i
    by_cases hi : i = u
    · subst hi
      simp [hG, twoFvec, plantMap, ha, twoF4]
    · simp [hG, twoFvec, plantMap, ha, hi]
  have hshift : Measurable fun z : V4 => z + a := by fun_prop
  have hGm : ∀ i : Fin n, Measurable (G i) := by
    intro i
    by_cases hi : i = u
    · rw [hG, hi, Function.update_self]
      exact op_twoF4_measurable.comp hshift
    · rw [hG, Function.update_of_ne hi]
      exact op_twoF4_measurable
  rw [Measure.map_map hTV hP, hfun, cellNull]
  refine (Measure.pi_map_pi (μ := fun _ : Fin n => stdG4) (f := G)
    (fun i => (hGm i).aemeasurable)).trans ?_
  unfold GwQ2.plantedLaw
  congr 1
  funext i
  by_cases hi : i = u
  · subst hi
    simp only [hG, Function.update_self]
    have hs := op_stdG4_shift_twoF a _ hsum
    rw [Measure.map_map op_twoF4_measurable hshift] at hs
    exact hs
  · simp only [hG, Function.update_of_ne hi]
    exact op_stdG4_twoF

end GwPaper.Op

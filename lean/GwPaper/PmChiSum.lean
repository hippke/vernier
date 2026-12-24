-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmChiOne

/-!
# PmChiSum: mean and variance of the incoherent power sum

Under `gaussPi k` (independent standard Gaussian components), `S_a = Σ_j (x_j + a_j)²` (noncentral chi-square with `k`
degrees of freedom and noncentrality `λ = Σ a_j²`) has `E S = k + λ`, `Var S = 2k + 4λ`, `S ∈ L²`.

Proof plan:
* Coordinates: `Y_j x := (x j + a j)²`. Each coordinate projection has law `gaussianReal 0 1` under `gaussPi k`
  (`MeasureTheory.measurePreserving_eval` / `Measure.pi_map_eval` with probability measures), so `∫ Y_j = 1 + a_j²`
  (`integral_map`, `PmChiOne.integral_sq_shift`) and `Var Y_j = 2 + 4 a_j²` (`variance_map`, `PmChiOne.variance_sq_shift`),
  `MemLp Y_j 2` (`MemLp.comp_measurePreserving`).
* Independence: `ProbabilityTheory.iIndepFun_pi` (the coordinate maps are independent under `Measure.pi`), composed with
  `fun y => (y + a_j)²` (`iIndepFun.comp`), hence pairwise `IndepFun` (`iIndepFun.indepFun`).
* `integral_sumSq`: `integral_finsetSum`, `Finset.sum_add_distrib`, `Finset.card_fin`.
* `variance_sumSq`: `ProbabilityTheory.IndepFun.variance_sum` (pairwise independent, `MemLp 2`), `Finset.sum_add_distrib`,
  `Finset.mul_sum`.
* `memLp_sumSq`: `memLp_finset_sum`.

Helper lemmas: `private` or prefix `pmChiSum_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pmChiSum_mp {k : ℕ} (j : Fin k) :
    MeasurePreserving (fun x : Fin k → ℝ => x j) (gaussPi k) (gaussianReal 0 1) := by
  unfold gaussPi
  exact measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j

private lemma pmChiSum_memLp {k : ℕ} (a : Fin k → ℝ) (j : Fin k) :
    MemLp (fun x : Fin k → ℝ => (x j + a j) ^ 2) 2 (gaussPi k) :=
  (memLp_sq_shift (a j)).comp_measurePreserving (pmChiSum_mp j)

private lemma pmChiSum_int {k : ℕ} (a : Fin k → ℝ) (j : Fin k) :
    ∫ x, (x j + a j) ^ 2 ∂(gaussPi k) = 1 + a j ^ 2 := by
  have h : ∫ x, (x j + a j) ^ 2 ∂(gaussPi k) = ∫ y, (y + a j) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← (pmChiSum_mp (k := k) j).map_eq,
      integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
  rw [h]
  exact integral_sq_shift (a j)

private lemma pmChiSum_var {k : ℕ} (a : Fin k → ℝ) (j : Fin k) :
    variance (fun x : Fin k → ℝ => (x j + a j) ^ 2) (gaussPi k) = 2 + 4 * a j ^ 2 := by
  have h := (pmChiSum_mp (k := k) j).variance_fun_comp
    (f := fun y : ℝ => (y + a j) ^ 2) (by fun_prop)
  rw [h]
  exact variance_sq_shift (a j)

private lemma pmChiSum_eq {k : ℕ} (a : Fin k → ℝ) :
    sumSq a = ∑ j, (fun x : Fin k → ℝ => (x j + a j) ^ 2) := by
  funext x
  simp [sumSq, Finset.sum_apply]

theorem memLp_sumSq {k : ℕ} (a : Fin k → ℝ) : MemLp (sumSq a) 2 (gaussPi k) := by
  rw [pmChiSum_eq]
  exact memLp_finsetSum' _ (fun j _ => pmChiSum_memLp a j)

theorem integral_sumSq {k : ℕ} (a : Fin k → ℝ) : ∫ x, sumSq a x ∂(gaussPi k) = k + ∑ j, a j ^ 2 := by
  unfold sumSq
  rw [integral_finsetSum]
  · simp_rw [pmChiSum_int]
    rw [Finset.sum_add_distrib]
    simp
  · intro j _
    exact (pmChiSum_memLp a j).integrable (by norm_num)

theorem variance_sumSq {k : ℕ} (a : Fin k → ℝ) : variance (sumSq a) (gaussPi k) = 2 * k + 4 * ∑ j, a j ^ 2 := by
  rw [pmChiSum_eq]
  have hind : iIndepFun (fun (j : Fin k) (x : Fin k → ℝ) => (x j + a j) ^ 2) (gaussPi k) := by
    unfold gaussPi
    exact iIndepFun_pi (μ := fun _ : Fin k => gaussianReal 0 1)
      (X := fun j (y : ℝ) => (y + a j) ^ 2) (fun j => by fun_prop)
  rw [IndepFun.variance_sum (s := Finset.univ) (fun j _ => pmChiSum_memLp a j)
    (fun i _ j _ hij => hind.indepFun hij)]
  simp_rw [pmChiSum_var]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

end GwPaper.Pm

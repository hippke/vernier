-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpProdCapReg: product caps are admissible test functions

For admissible profiles (`Prof2`) the symmetrised product cap is `C¹`, bounded, with bounded gradient (Q10's `Reg`) and
nonnegative; its gradient energy density is
`|∇(H₁(circR) H₂(circL))|² = 4 circR H₁'(circR)² H₂(circL)² + H₁(circR)² 4 circL H₂'(circL)²`
(the gradients of `circR` and `circL` are orthogonal and `|∇circR|² = 4 circR`).

## Proof plan
* `op_grad_circ`: `circR`, `circL` are polynomials: `HasFDerivAt` by `fun_prop`/explicit `hasFDerivAt` lemmas; evaluate
  `GWCeiling.Q10.grad` (`fderiv … (Pi.single i 1)`) coordinatewise (`fin_cases i`); dot products by `Fin.sum_univ_four`, `ring`.
* `op_grad_prod_sq`: chain rule `fderiv (H ∘ circR) = deriv H (circR y) • fderiv circR` (`HasDerivAt.comp_hasFDerivAt`),
  product rule (`HasFDerivAt.mul`), then expand the square and use `op_grad_circ` (cross term vanishes).
* `op_prodCap_reg`: `smooth`: `ContDiff.comp` of `H.smooth` with polynomials, `ContDiff.mul`, `ContDiff.add`, `div_const`.
  `bdd`: from `Prof2.bdd`/`nonneg` (`|prodCap| ≤ B₁ B₂`). `gbdd`: each partial derivative is bounded by
  `√(|∇prodCap|²)`, and `|∇(H₁(R)H₂(L))|² ≤ 4 B₁' B₂² + 4 B₁² B₂'` from `op_grad_prod_sq` and `Prof2.gbdd` (`u H'(u)² ≤ B'` at
  `u = circR y ≥ 0`); `|(a+b)/2|² ≤ (|a|² + |b|²)/2` for the symmetrisation.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private def opLR (y : V4) : V4 →L[ℝ] ℝ :=
  (y 0 - y 3) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 - ContinuousLinearMap.proj 3) +
    (y 1 + y 2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 + ContinuousLinearMap.proj 2)

private def opLL (y : V4) : V4 →L[ℝ] ℝ :=
  (y 0 + y 3) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 + ContinuousLinearMap.proj 3) +
    (y 1 - y 2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 - ContinuousLinearMap.proj 2)

private lemma op_hasFDerivAt_circR (y : V4) : HasFDerivAt circR (opLR y) y := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 y
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 y
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 y
  have hu := h0.fun_sub h3
  have hv := h1.fun_add h2
  have := (((hu.fun_mul hu).fun_add (hv.fun_mul hv))).const_smul (1 / 2 : ℝ)
  have e : circR = fun y : V4 => (1 / 2 : ℝ) • (((y 0 - y 3) * (y 0 - y 3)) + (y 1 + y 2) * (y 1 + y 2)) := by
    funext y; simp [circR, smul_eq_mul]; ring
  rw [e]
  refine this.congr_fderiv ?_
  ext z
  simp [opLR]
  ring

private lemma op_hasFDerivAt_circL (y : V4) : HasFDerivAt circL (opLL y) y := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 y
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 y
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 y
  have hu := h0.fun_add h3
  have hv := h1.fun_sub h2
  have := (((hu.fun_mul hu).fun_add (hv.fun_mul hv))).const_smul (1 / 2 : ℝ)
  have e : circL = fun y : V4 => (1 / 2 : ℝ) • (((y 0 + y 3) * (y 0 + y 3)) + (y 1 - y 2) * (y 1 - y 2)) := by
    funext y; simp [circL, smul_eq_mul]; ring
  rw [e]
  refine this.congr_fderiv ?_
  ext z
  simp [opLL]
  ring

private lemma op_gradR (y : V4) :
    GWCeiling.Q10.grad circR y = ![y 0 - y 3, y 1 + y 2, y 1 + y 2, -(y 0 - y 3)] := by
  funext i
  unfold GWCeiling.Q10.grad
  rw [(op_hasFDerivAt_circR y).fderiv]
  fin_cases i <;> simp [opLR]

private lemma op_gradL (y : V4) :
    GWCeiling.Q10.grad circL y = ![y 0 + y 3, y 1 - y 2, -(y 1 - y 2), y 0 + y 3] := by
  funext i
  unfold GWCeiling.Q10.grad
  rw [(op_hasFDerivAt_circL y).fderiv]
  fin_cases i <;> simp [opLL]

theorem op_grad_circ (y : V4) :
    ∑ i, GWCeiling.Q10.grad circR y i ^ 2 = 4 * circR y ∧
      ∑ i, GWCeiling.Q10.grad circL y i ^ 2 = 4 * circL y ∧
      ∑ i, GWCeiling.Q10.grad circR y i * GWCeiling.Q10.grad circL y i = 0 := by
  rw [op_gradR, op_gradL]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_four, circR, circL] <;> ring

private lemma op_hasFDerivAt_prod {H1 H2 : ℝ → ℝ} (h1 : ContDiff ℝ 1 H1) (h2 : ContDiff ℝ 1 H2) (y : V4) :
    HasFDerivAt (fun x => H1 (circR x) * H2 (circL x))
      (H1 (circR y) • (deriv H2 (circL y) • opLL y) + H2 (circL y) • (deriv H1 (circR y) • opLR y)) y := by
  have hA : HasFDerivAt (fun x => H1 (circR x)) (deriv H1 (circR y) • opLR y) y :=
    ((h1.differentiable one_ne_zero (circR y)).hasDerivAt).comp_hasFDerivAt y (op_hasFDerivAt_circR y)
  have hB : HasFDerivAt (fun x => H2 (circL x)) (deriv H2 (circL y) • opLL y) y :=
    ((h2.differentiable one_ne_zero (circL y)).hasDerivAt).comp_hasFDerivAt y (op_hasFDerivAt_circL y)
  exact hA.fun_mul hB

private lemma op_grad_prod_eq {H1 H2 : ℝ → ℝ} (h1 : ContDiff ℝ 1 H1) (h2 : ContDiff ℝ 1 H2) (y : V4) (i : Fin 4) :
    GWCeiling.Q10.grad (fun x => H1 (circR x) * H2 (circL x)) y i =
      H1 (circR y) * (deriv H2 (circL y) * GWCeiling.Q10.grad circL y i) +
        H2 (circL y) * (deriv H1 (circR y) * GWCeiling.Q10.grad circR y i) := by
  unfold GWCeiling.Q10.grad
  rw [(op_hasFDerivAt_prod h1 h2 y).fderiv, (op_hasFDerivAt_circR y).fderiv, (op_hasFDerivAt_circL y).fderiv]
  simp

theorem op_grad_prod_sq {H1 H2 : ℝ → ℝ} (h1 : ContDiff ℝ 1 H1) (h2 : ContDiff ℝ 1 H2) (y : V4) :
    ∑ i, GWCeiling.Q10.grad (fun x => H1 (circR x) * H2 (circL x)) y i ^ 2 =
      4 * circR y * deriv H1 (circR y) ^ 2 * H2 (circL y) ^ 2 +
        H1 (circR y) ^ 2 * (4 * circL y * deriv H2 (circL y) ^ 2) := by
  obtain ⟨hR, hL, hx⟩ := op_grad_circ y
  set a := H1 (circR y) * deriv H2 (circL y)
  set b := H2 (circL y) * deriv H1 (circR y)
  have hpt : ∀ i, GWCeiling.Q10.grad (fun x => H1 (circR x) * H2 (circL x)) y i ^ 2 =
      a ^ 2 * GWCeiling.Q10.grad circL y i ^ 2 + b ^ 2 * GWCeiling.Q10.grad circR y i ^ 2 +
        2 * a * b * (GWCeiling.Q10.grad circR y i * GWCeiling.Q10.grad circL y i) := by
    intro i
    rw [op_grad_prod_eq h1 h2]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hR, hL, hx]
  ring

private lemma op_prodCap_eq (H1 H2 : ℝ → ℝ) :
    prodCap H1 H2 = fun y => ((fun x => H1 (circR x) * H2 (circL x)) y +
      (fun x => H2 (circR x) * H1 (circL x)) y) / 2 := rfl

private lemma op_circR_nonneg (y : V4) : 0 ≤ circR y := by unfold circR; positivity
private lemma op_circL_nonneg (y : V4) : 0 ≤ circL y := by unfold circL; positivity

theorem op_prodCap_nonneg {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2) (y : V4) :
    0 ≤ prodCap H1 H2 y := by
  unfold prodCap
  have := h1.nonneg (circR y); have := h2.nonneg (circL y)
  have := h1.nonneg (circL y); have := h2.nonneg (circR y)
  positivity

private lemma op_grad_sq_le {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2)
    {B1 B2 D1 D2 : ℝ} (hB1 : ∀ u, H1 u ≤ B1) (hB2 : ∀ u, H2 u ≤ B2)
    (hD1 : ∀ u, 0 ≤ u → u * deriv H1 u ^ 2 ≤ D1) (hD2 : ∀ u, 0 ≤ u → u * deriv H2 u ^ 2 ≤ D2) (y : V4) :
    ∑ i, GWCeiling.Q10.grad (fun x => H1 (circR x) * H2 (circL x)) y i ^ 2 ≤
      4 * D1 * B2 ^ 2 + B1 ^ 2 * (4 * D2) := by
  rw [op_grad_prod_sq h1.smooth h2.smooth]
  have e1 := hD1 _ (op_circR_nonneg y)
  have e2 := hD2 _ (op_circL_nonneg y)
  have a1 := h1.nonneg (circR y); have a2 := h2.nonneg (circL y)
  have b1 := hB1 (circR y); have b2 := hB2 (circL y)
  have c2 : H2 (circL y) ^ 2 ≤ B2 ^ 2 := pow_le_pow_left₀ a2 b2 2
  have c1 : H1 (circR y) ^ 2 ≤ B1 ^ 2 := pow_le_pow_left₀ a1 b1 2
  have t1 : 4 * circR y * deriv H1 (circR y) ^ 2 * H2 (circL y) ^ 2 ≤ 4 * D1 * B2 ^ 2 := by
    have : 4 * circR y * deriv H1 (circR y) ^ 2 = 4 * (circR y * deriv H1 (circR y) ^ 2) := by ring
    rw [this]
    exact mul_le_mul (by linarith) c2 (by positivity) (by linarith [show 0 ≤ D1 from le_trans (mul_nonneg (op_circR_nonneg y) (sq_nonneg _)) e1])
  have t2 : H1 (circR y) ^ 2 * (4 * circL y * deriv H2 (circL y) ^ 2) ≤ B1 ^ 2 * (4 * D2) := by
    have : 4 * circL y * deriv H2 (circL y) ^ 2 = 4 * (circL y * deriv H2 (circL y) ^ 2) := by ring
    rw [this]
    exact mul_le_mul c1 (by linarith) (by have := op_circL_nonneg y; positivity) (by positivity)
  linarith

theorem op_prodCap_reg {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2) :
    ∃ Bh Bd : ℝ, GWCeiling.Q10.Reg (prodCap H1 H2) Bh Bd := by
  obtain ⟨B1, hB1⟩ := h1.bdd
  obtain ⟨B2, hB2⟩ := h2.bdd
  obtain ⟨D1, hD1⟩ := h1.gbdd
  obtain ⟨D2, hD2⟩ := h2.gbdd
  have hc : ∀ {H : ℝ → ℝ} (_ : ContDiff ℝ 1 H) , ContDiff ℝ 1 (fun x : V4 => H (circR x)) ∧
      ContDiff ℝ 1 (fun x : V4 => H (circL x)) := by
    intro H hH
    have cR : ContDiff ℝ 1 circR := by unfold circR; fun_prop
    have cL : ContDiff ℝ 1 circL := by unfold circL; fun_prop
    exact ⟨hH.comp cR, hH.comp cL⟩
  have hF12 : ContDiff ℝ 1 (fun x : V4 => H1 (circR x) * H2 (circL x)) :=
    (hc h1.smooth).1.mul (hc h2.smooth).2
  have hF21 : ContDiff ℝ 1 (fun x : V4 => H2 (circR x) * H1 (circL x)) :=
    (hc h2.smooth).1.mul (hc h1.smooth).2
  have hB1' : 0 ≤ B1 := le_trans (h1.nonneg 0) (hB1 0)
  have hB2' : 0 ≤ B2 := le_trans (h2.nonneg 0) (hB2 0)
  set S12 := 4 * D1 * B2 ^ 2 + B1 ^ 2 * (4 * D2)
  set S21 := 4 * D2 * B1 ^ 2 + B2 ^ 2 * (4 * D1)
  refine ⟨B1 * B2, (√S12 + √S21) / 2, ⟨?_, ?_, ?_⟩⟩
  · rw [op_prodCap_eq]; exact (hF12.add hF21).div_const 2
  · intro y
    rw [abs_of_nonneg (op_prodCap_nonneg h1 h2 y)]
    unfold prodCap
    have a1 := mul_le_mul (hB1 (circR y)) (hB2 (circL y)) (h2.nonneg _) hB1'
    have a2 := mul_le_mul (hB2 (circR y)) (hB1 (circL y)) (h1.nonneg _) hB2'
    linarith
  · intro y i
    have d12 : DifferentiableAt ℝ (fun x : V4 => H1 (circR x) * H2 (circL x)) y :=
      (hF12.differentiable one_ne_zero) y
    have d21 : DifferentiableAt ℝ (fun x : V4 => H2 (circR x) * H1 (circL x)) y :=
      (hF21.differentiable one_ne_zero) y
    have hg : GWCeiling.Q10.grad (prodCap H1 H2) y i =
        (GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) y i +
          GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) y i) / 2 := by
      unfold GWCeiling.Q10.grad
      have e : prodCap H1 H2 = fun y => (1 / 2 : ℝ) • ((fun x : V4 => H1 (circR x) * H2 (circL x)) y +
          (fun x : V4 => H2 (circR x) * H1 (circL x)) y) := by
        funext y; simp [prodCap, smul_eq_mul]; ring
      have hh : HasFDerivAt (prodCap H1 H2) ((1 / 2 : ℝ) • (fderiv ℝ (fun x : V4 => H1 (circR x) * H2 (circL x)) y +
          fderiv ℝ (fun x : V4 => H2 (circR x) * H1 (circL x)) y)) y := by
        rw [e]; exact (d12.hasFDerivAt.fun_add d21.hasFDerivAt).const_smul (1 / 2 : ℝ)
      rw [hh.fderiv]
      simp
      ring
    have s12 : |GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) y i| ≤ √S12 := by
      apply Real.abs_le_sqrt
      refine le_trans ?_ (op_grad_sq_le h1 h2 hB1 hB2 hD1 hD2 y)
      exact Finset.single_le_sum (f := fun i => GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) y i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have s21 : |GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) y i| ≤ √S21 := by
      apply Real.abs_le_sqrt
      refine le_trans ?_ (op_grad_sq_le h2 h1 hB2 hB1 hD2 hD1 y)
      exact Finset.single_le_sum (f := fun i => GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) y i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hg, abs_div, abs_two]
    have := abs_add_le (GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) y i)
      (GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) y i)
    linarith

end GwPaper.Op

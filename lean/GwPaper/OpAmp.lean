-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpAmp: algebra of the physical amplitude

Statements: `‖ampPhys μ ψ φ‖² = g(μ)`, the same for `physAmp`, circular powers `circR (ampPhys …) = aR2 μ`,
`circL (ampPhys …) = aL2 μ`, `circR + circL = |y|²`, `aR2 + aL2 = g`, measurability of the amplitude maps.
Checked at 50 digits.

## Proof plan
* `op_sqrt08_sq : Real.sqrt (8/10) ^ 2 = 8/10` (`Real.sq_sqrt`, `norm_num`); every identity below: `unfold ampPhys aPlus
  aCross` (and `circR`, `circL`, `aR2`, `aL2`, `GwQ1.gOrient`), `simp [Fin.sum_univ_four, Matrix.cons_val_zero, ...]`, then
  set `c2 = cos (2ψ)`, `s2 = sin (2ψ)`, `c = cos φ`, `s = sin φ` with `sin_sq_add_cos_sq` for both angles and
  `Real.sq_sqrt`; finish with `field_simp` + `nlinarith`/`linear_combination` (the identities are polynomial in
  `c2, s2, c, s, μ, √0.8` modulo `c2²+s2² = 1`, `c²+s² = 1`, `√0.8² = 0.8`).
  For `circR`: `(A0 − A3)² + (A1 + A2)² = (A₊ + A×)² (c2² + s2²)(c² + s²)` after expansion; `(A₊ + A×)² = (1+μ)⁴/(4·0.8)`.
* `op_physAmp_normSq`: `sgn` cases (`Bool` cases), `GwQ1.gOrient` is even (`(-c)^2 = c^2`).
* `op_circ_sum`, `op_aR2_add_aL2`: `ring`/`unfold …; ring`.
* Measurability: `measurable_pi_lambda` with `Fin` cases, each coordinate continuous (`by fun_prop` on
  `Real.continuous_cos`, …), `Continuous.measurable`. For `physAmp c` on `Bool × ℝ × ℝ`: `measurable_from_prod_countable`
  style (`Bool` is countable and discrete) or split by `Bool` with `Measurable.ite`/`measurable_of_countable` on the first
  factor (`Measurable.piecewise` on `{q | q.1 = true}`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma op_sqrt08_sq : Real.sqrt (8 / 10) ^ 2 = 8 / 10 := Real.sq_sqrt (by norm_num)

/-- `a₊² + a×² = g(μ)`. -/
private lemma op_ab_sq (μ : ℝ) : aPlus μ ^ 2 + aCross μ ^ 2 = GwQ1.gOrient μ := by
  simp only [aPlus, aCross, GwQ1.gOrient, div_pow]
  rw [op_sqrt08_sq]
  ring

/-- `a₊ + a×` squared is `2 aR2`. -/
private lemma op_plus_cross_sq (μ : ℝ) : (aPlus μ + aCross μ) ^ 2 = 2 * aR2 μ := by
  have h : aPlus μ + aCross μ = (1 + μ) ^ 2 / 2 / Real.sqrt (8 / 10) := by
    unfold aPlus aCross; ring
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  unfold aR2
  ring

/-- `a₊ − a×` squared is `2 aL2`. -/
private lemma op_plus_minus_sq (μ : ℝ) : (aPlus μ - aCross μ) ^ 2 = 2 * aL2 μ := by
  have h : aPlus μ - aCross μ = (1 - μ) ^ 2 / 2 / Real.sqrt (8 / 10) := by
    unfold aPlus aCross; ring
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  unfold aL2
  ring

/-- Joint continuity of the amplitude in `(μ, ψ, φ)`. -/
private lemma op_ampPhys_cont : Continuous (fun p : ℝ × ℝ × ℝ => ampPhys p.1 p.2.1 p.2.2) := by
  unfold ampPhys aPlus aCross
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem op_ampPhys_normSq (μ ψ φ : ℝ) : ∑ i, ampPhys μ ψ φ i ^ 2 = GwQ1.gOrient μ := by
  have hab := op_ab_sq μ
  have h1 := Real.sin_sq_add_cos_sq (2 * ψ)
  have h2 := Real.sin_sq_add_cos_sq φ
  simp only [Fin.sum_univ_four, ampPhys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination (aPlus μ ^ 2 + aCross μ ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h1
    + (aPlus μ ^ 2 + aCross μ ^ 2) * h2 + hab

theorem op_physAmp_normSq (c : ℝ) (q : Bool × ℝ × ℝ) : ∑ i, physAmp c q i ^ 2 = GwQ1.gOrient c := by
  unfold physAmp
  rw [op_ampPhys_normSq]
  cases q.1 <;> simp [sgn, GwQ1.gOrient]

theorem op_circR_ampPhys (μ ψ φ : ℝ) : circR (ampPhys μ ψ φ) = aR2 μ := by
  have hS := op_plus_cross_sq μ
  have h1 := Real.sin_sq_add_cos_sq (2 * ψ)
  have h2 := Real.sin_sq_add_cos_sq φ
  unfold circR
  simp only [ampPhys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination ((aPlus μ + aCross μ) ^ 2 / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h1
    + ((aPlus μ + aCross μ) ^ 2 / 2) * h2 + (1 / 2 : ℝ) * hS

theorem op_circL_ampPhys (μ ψ φ : ℝ) : circL (ampPhys μ ψ φ) = aL2 μ := by
  have hS := op_plus_minus_sq μ
  have h1 := Real.sin_sq_add_cos_sq (2 * ψ)
  have h2 := Real.sin_sq_add_cos_sq φ
  unfold circL
  simp only [ampPhys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination ((aPlus μ - aCross μ) ^ 2 / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h1
    + ((aPlus μ - aCross μ) ^ 2 / 2) * h2 + (1 / 2 : ℝ) * hS

theorem op_circ_sum (y : V4) : circR y + circL y = ∑ i, y i ^ 2 := by
  simp only [circR, circL, Fin.sum_univ_four]
  ring

theorem op_aR2_add_aL2 (μ : ℝ) : aR2 μ + aL2 μ = GwQ1.gOrient μ := by
  unfold aR2 aL2 GwQ1.gOrient
  ring

theorem op_aR2_neg (μ : ℝ) : aR2 (-μ) = aL2 μ := by
  unfold aR2 aL2
  ring

/-- The amplitude with fixed `μ` is continuous in `(ψ, φ)`. -/
private lemma op_ampPhys_cont_fix (μ : ℝ) : Continuous (fun p : ℝ × ℝ => ampPhys μ p.1 p.2) := by
  unfold ampPhys aPlus aCross
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem op_measurable_ampPhys (μ : ℝ) : Measurable (fun p : ℝ × ℝ => ampPhys μ p.1 p.2) := by
  exact (op_ampPhys_cont_fix μ).measurable

/-- Sign split of the physical amplitude, written with the composed maps (no unfolding of `ampPhys` needed). -/
private lemma op_physAmp_split :
    (fun p : ℝ × (Bool × ℝ × ℝ) => physAmp p.1 p.2)
    = fun p => if p.2.1 = true
      then ((fun q : ℝ × ℝ × ℝ => ampPhys q.1 q.2.1 q.2.2) ∘
        (fun p : ℝ × (Bool × ℝ × ℝ) => ((p.1, p.2.2.1, p.2.2.2) : ℝ × ℝ × ℝ))) p
      else ((fun q : ℝ × ℝ × ℝ => ampPhys q.1 q.2.1 q.2.2) ∘
        (fun p : ℝ × (Bool × ℝ × ℝ) => ((-p.1, p.2.2.1, p.2.2.2) : ℝ × ℝ × ℝ))) p := by
  funext p
  obtain ⟨c, b, ψ, φ⟩ := p
  cases b <;> simp [physAmp, sgn]

private lemma op_measurable_physAmp₂_aux :
    Measurable (fun p : ℝ × (Bool × ℝ × ℝ) => physAmp p.1 p.2) := by
  rw [op_physAmp_split]
  have hF : Measurable (fun q : ℝ × ℝ × ℝ => ampPhys q.1 q.2.1 q.2.2) := op_ampPhys_cont.measurable
  have hg1 : Measurable (fun p : ℝ × (Bool × ℝ × ℝ) => ((p.1, p.2.2.1, p.2.2.2) : ℝ × ℝ × ℝ)) := by
    fun_prop
  have hg2 : Measurable (fun p : ℝ × (Bool × ℝ × ℝ) => ((-p.1, p.2.2.1, p.2.2.2) : ℝ × ℝ × ℝ)) := by
    fun_prop
  have hs : MeasurableSet {p : ℝ × (Bool × ℝ × ℝ) | p.2.1 = true} :=
    (measurableSet_singleton true).preimage (measurable_fst.comp measurable_snd)
  exact Measurable.ite hs (hF.comp hg1) (hF.comp hg2)

theorem op_measurable_physAmp (c : ℝ) : Measurable (physAmp c) := by
  have h := op_measurable_physAmp₂_aux.comp
    (measurable_const.prodMk measurable_id : Measurable fun q : Bool × ℝ × ℝ => (c, q))
  exact h

/-- Joint measurability in `(c, q)` (used by the cell and field populations). -/
theorem op_measurable_physAmp₂ : Measurable (fun p : ℝ × (Bool × ℝ × ℝ) => physAmp p.1 p.2) := by
  exact op_measurable_physAmp₂_aux

end GwPaper.Op

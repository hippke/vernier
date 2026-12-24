-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwSimKernel
import GwPaper.YwCoordChi
import GwPaper.YwPointwise
import GwPaper.YwTabErr
import GwPaper.YwFinProd
import GwPaper.YwTrunc
import GwExponent.Algebra.YoCoordExact
import GwExponent.Algebra.GaussScalar

/-!
# Yw: statistical accuracy of the simulation map, generic means (package)

For `L ≥ 1`, `t ≤ B`, `b ≤ B`, means `μ` with `|L μⱼ| ≤ 1/2`, and every digital test `f` (format `b`) with values
in `[0,1]`: the simulated test on signs with means `L μ` accepts within `ywErrSim L t r μ` of the acceptance of `f` on
the digitized `N(μ, I)` data, and EXACTLY as often under the null.

Proof plan.
* Null (`yw_sim_null`): `yw_simAvg_law` with `a = 0` (`nullLaw = prodLaw 0`) and `qS(0) = 2^{-(B+1)} = qT B 0`
  (`yw_qS_zero`, `yw_qT_null`); `yw_integral_digitVec` at `μ = 0` (`gNull = gShift 0`: `gShift` of `0` is the
  pushforward by `id`, `Measure.map_id`) for the `B`-format test `f ∘ truncRec`, and
  `digitVec b = truncRec ∘ digitVec B` (`yw_truncRec_digit`).
* TV (`yw_sim_tv`): with `τ = tabTau L t r` (`yw_tabTau_le`) `yw_simAvg_law` gives `∑_d (f ∘ trunc)(d) ∏ qS(Lμⱼ)`;
  `yw_integral_digitVec` gives `∑_d (f ∘ trunc)(d) ∏ qT(μⱼ)`. `yw_prod_test_le` with `p = qT(μⱼ)`, `q = qS(Lμⱼ)`
  (`yw_qS_pos`, `yw_qT_nonneg`, sums) bounds the difference by `½√(exp ∑ⱼ χ²ⱼ - 1)`; per coordinate
  `yw_coord_chi` (with `g = tabG L t r`, `yw_tabG_abs`, and `tabG = 2τ/2^r - 1` by definition), `yw_pointwise`,
  `integral_mono`, `yo_coord_main_exact` (`∫ (1 + μt - e^{μt - μ²/2})² = e^{μ²} - 1 - μ²`), `l4b` (GaussScalar:
  `e^{x} - 1 - x ≤ (e-2) x²` for `x ≤ 1`; here `x = μⱼ² ≤ 1/4` since `L ≥ 1`), and `yw_tab_err`:
  `χ²ⱼ ≤ 4(e-2) μⱼ⁴ + 4 ywTab μⱼ²`; sum, `Real.exp_le_exp`, `Real.sqrt_le_sqrt`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_sim_null (m b B t r : ℕ) (hb : b ≤ B) (ht : t ≤ B) {L : ℝ} (hL : 0 < L)
    (f : (CIdx m → Bool × Fin (2 ^ b)) → ℝ) :
    expect nullLaw (simAvg m b B t r (tabTau L t r) f) = ∫ y, f (digitVec b y) ∂(gNull (CIdx m)) := by
  have hτ := yw_tabTau_le hL t r
  have h1 := yw_simAvg_law m b B t r (tabTau L t r) hτ (fun _ => (0 : ℝ)) f
  have hnull : (nullLaw : (CIdx m → Bool) → ℝ) = prodLaw (fun _ : CIdx m => (0 : ℝ)) := rfl
  rw [hnull, h1]
  have hg : gNull (CIdx m) = gShift (fun _ : CIdx m => (0 : ℝ)) := by
    unfold gShift
    have : (fun x : CIdx m → ℝ => x + fun _ => (0 : ℝ)) = id := by
      funext x; funext j; simp
    rw [this, Measure.map_id]
  rw [hg]
  have h2 := yw_integral_digitVec (m := m) B (fun _ => (0 : ℝ))
    (fun d => f (fun j => truncRec B b (d j)))
  have h3 : (fun y : CIdx m → ℝ => f (digitVec b y)) =
      fun y => (fun d : CIdx m → Bool × Fin (2 ^ B) => f (fun j => truncRec B b (d j))) (digitVec B y) := by
    funext y
    congr 1
    funext j
    exact (yw_truncRec_digit B b hb (y j)).symm
  rw [h3, h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [yw_qS_zero, yw_qT_null]

theorem yw_sim_tv (m b B t r : ℕ) (hb : b ≤ B) (ht : t ≤ B) {L : ℝ} (hL : 1 ≤ L) (μ : CIdx m → ℝ)
    (hμ : ∀ j, |L * μ j| ≤ 1 / 2) (f : (CIdx m → Bool × Fin (2 ^ b)) → ℝ) (hf : ∀ d, 0 ≤ f d ∧ f d ≤ 1) :
    |expect (prodLaw (fun j => L * μ j)) (simAvg m b B t r (tabTau L t r) f) -
        ∫ y, f (digitVec b y) ∂(gShift μ)| ≤ ywErrSim L t r μ := by
  have hL0 : 0 < L := by linarith
  have hτ := yw_tabTau_le hL0 t r
  have hg := yw_tabG_abs hL0 t r
  have h1 := yw_simAvg_law m b B t r (tabTau L t r) hτ (fun j => L * μ j)
    f
  have h2 := yw_integral_digitVec (m := m) B μ (fun d => f (fun j => truncRec B b (d j)))
  have h3 : (fun y : CIdx m → ℝ => f (digitVec b y)) =
      fun y => (fun d : CIdx m → Bool × Fin (2 ^ B) => f (fun j => truncRec B b (d j))) (digitVec B y) := by
    funext y
    congr 1
    funext j
    exact (yw_truncRec_digit B b hb (y j)).symm
  rw [h3, h2, h1]
  have hμ1 : ∀ j, |μ j| ≤ 1 / 2 := by
    intro j
    have := hμ j
    rw [abs_mul, abs_of_pos hL0] at this
    nlinarith [abs_nonneg (μ j)]
  have hq : ∀ (j : CIdx m) (a : Bool × Fin (2 ^ B)),
      0 < qS B t (tabG L t r) (L * μ j) a := fun j a =>
    lt_of_lt_of_le (by positivity) (yw_qS_pos B t (tabG L t r) hg (hμ j) a)
  have key := yw_prod_test_le (fun (j : CIdx m) a => qT B (μ j) a)
    (fun (j : CIdx m) a => qS B t (tabG L t r) (L * μ j) a) hq
    (fun j a => yw_qT_nonneg B (μ j) a) (fun j => yw_qT_sum B (μ j)) (fun j => yw_qS_sum B t _ _)
    (fun d => f (fun j => truncRec B b (d j))) (fun d => hf _)
  -- per-coordinate chi-square
  have hchi : ∀ j : CIdx m, ∑ a, qT B (μ j) a ^ 2 / qS B t (tabG L t r) (L * μ j) a - 1 ≤
      4 * (Real.exp 1 - 2) * μ j ^ 4 + 4 * ywTab L t r * μ j ^ 2 := by
    intro j
    set c := μ j with hc
    have h0 := yw_coord_chi B t ht (tabG L t r) hg (L := L) (c := c) (hμ j)
    refine h0.trans ?_
    have hI1 := yo_coord_main_integrable c
    have hI2 := yw_tab_integrable hL0 B t r ht
    have hup : Integrable (fun y => 2 * (1 + c * y - Real.exp (c * y - c ^ 2 / 2)) ^ 2 +
        2 * c ^ 2 * (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2) (gaussianReal 0 1) :=
      (hI1.const_mul 2).add (hI2.const_mul (2 * c ^ 2))
    have hmono : ∫ y, (Real.exp (c * y - c ^ 2 / 2) -
        (1 + sgn (decide (0 < y)) * (L * c) * tabG L t r (topBits B t (pitIdx B y).val))) ^ 2 ∂(gaussianReal 0 1) ≤
        ∫ y, (2 * (1 + c * y - Real.exp (c * y - c ^ 2 / 2)) ^ 2 +
        2 * c ^ 2 * (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2) ∂(gaussianReal 0 1) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) hup
        (Filter.Eventually.of_forall fun y => yw_pointwise c L y _)
    have hsplit : ∫ y, (2 * (1 + c * y - Real.exp (c * y - c ^ 2 / 2)) ^ 2 +
        2 * c ^ 2 * (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2) ∂(gaussianReal 0 1) =
        2 * (Real.exp (c ^ 2) - 1 - c ^ 2) + 2 * c ^ 2 *
          ∫ y, (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2 ∂(gaussianReal 0 1) := by
      rw [integral_add (hI1.const_mul 2) (hI2.const_mul (2 * c ^ 2)), integral_const_mul,
        integral_const_mul, yo_coord_main_exact]
    have hT := yw_tab_err hL0 B t r ht
    have hc2 : c ^ 2 ≤ 1 := by
      have := hμ1 j
      nlinarith [abs_nonneg c, sq_abs c]
    have hl4 := l4b (sq_nonneg c) hc2
    have hc2' : 0 ≤ c ^ 2 := sq_nonneg c
    have hx : 2 * c ^ 2 * ∫ y, (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2 ∂(gaussianReal 0 1) ≤
        2 * c ^ 2 * ywTab L t r := mul_le_mul_of_nonneg_left hT (by positivity)
    have e4 : (c ^ 2) ^ 2 = c ^ 4 := by ring
    rw [e4] at hl4
    nlinarith [hmono, hsplit, hx, hl4]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hchi j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hE : 1 / 2 * Real.sqrt (Real.exp (∑ j : CIdx m, (∑ a, qT B (μ j) a ^ 2 /
      qS B t (tabG L t r) (L * μ j) a - 1)) - 1) ≤ ywErrSim L t r μ := by
    unfold ywErrSim
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have := Real.exp_le_exp.2 hsum
    linarith
  have key' : |∑ x : CIdx m → Bool × Fin (2 ^ B), f (fun j => truncRec B b (x j)) *
        ∏ j, qT B (μ j) (x j) - ∑ x : CIdx m → Bool × Fin (2 ^ B), f (fun j => truncRec B b (x j)) *
        ∏ j, qS B t (fun i => 2 * (tabTau L t r i : ℝ) / 2 ^ r - 1) (L * μ j) (x j)| ≤
        1 / 2 * Real.sqrt (Real.exp (∑ j : CIdx m, (∑ a, qT B (μ j) a ^ 2 /
          qS B t (tabG L t r) (L * μ j) a - 1)) - 1) := by
    simp_rw [mul_comm (f _)] at key ⊢
    exact key
  have := key'.trans hE
  rw [abs_sub_comm]
  exact this

end GwPaper.Yw

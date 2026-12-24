-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwQS
import GwPaper.YwDigitLaw

/-!
# Yw: per-sample chi-square of the digital record against the simulated law (package)

For `|L c| ≤ 1/2`, `|g| ≤ 1`, `t ≤ B`:
`∑_d qT(c)(d)²/qS(Lc)(d) - 1 ≤ 2 ∫ (e^{cy - c²/2} - P(y))² dN(0,1)`, `P(y) = 1 + sgn(y > 0) · Lc · g(top_t k(y))`.
(The record is a coarsening of `y`; the conditional expectation on the bins is an `L²` contraction.)

Proof plan. Both laws sum to `1` (`yw_qT_sum`, `yw_qS_sum`), so the left side is `∑_d (qT - qS)²/qS`.
Write `qT(d) = ∫_{bin d} e^{cy - c²/2} dγ` (`yw_qT_eq_integral`) and `qS(d) = ∫_{bin d} P dγ`: on the bin `d = (s, k)`
the function `P` is the constant `P_d = 1 + sgn s · Lc · g(top_t k)` (the bin fixes `decide (0 < y)` and
`pitIdx B y`), and `γ(bin d) = qT B 0 d = 2^{-(B+1)}` (`yw_qT_null`), so `qS(d) = γ(bin d) P_d / 1`
(`qS` unfolds to `P_d/2/2^B`). Cauchy-Schwarz on the bin (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`,
or `(∫_S h)² ≤ γ(S) ∫_S h²` via `sq_integral_le`-type lemma / Jensen `ConvexOn.map_integral_le`):
`(qT(d) - qS(d))² ≤ γ(bin d) ∫_{bin d} (e^{..} - P)²`; and `qS(d) = γ(bin d) P_d ≥ γ(bin d)/2`. Hence the `d`-term
is `≤ 2 ∫_{bin d} (e^{..} - P)²`; sum over the partition (`integral_finset_sum`/`setIntegral` over the disjoint
union `measure_biUnion_finset`, `integral_iUnion_fintype`-type lemma). Integrability: `(e^{cy-c²/2} - P)² ≤
2 e^{2cy - c²} + 2 (3/2)²` (`yo_integrable_exp`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- Cauchy-Schwarz on a cell: `(∫_S h)² ≤ γ(S) ∫_S h²`. -/
private lemma yw_cs_cell {γ : Measure ℝ} [IsProbabilityMeasure γ] {S : Set ℝ} (hS : MeasurableSet S)
    {h : ℝ → ℝ} (hh : Integrable h γ) (hh2 : Integrable (fun y => h y ^ 2) γ) (hm : 0 < γ.real S) :
    (∫ y, S.indicator h y ∂γ) ^ 2 ≤ γ.real S * ∫ y, S.indicator (fun y => h y ^ 2) y ∂γ := by
  set m := γ.real S with hmdef
  set I := ∫ y, S.indicator h y ∂γ with hI
  set J := ∫ y, S.indicator (fun y => h y ^ 2) y ∂γ with hJ
  have key : ∫ y, S.indicator (fun y => (m * h y - I) ^ 2) y ∂γ = m ^ 2 * J - m * I ^ 2 := by
    have e : ∀ y, S.indicator (fun y => (m * h y - I) ^ 2) y =
        m ^ 2 * S.indicator (fun y => h y ^ 2) y - 2 * m * I * S.indicator h y + I ^ 2 * S.indicator (fun _ => (1:ℝ)) y := by
      intro y
      by_cases hy : y ∈ S <;> simp [Set.indicator, hy] <;> ring
    simp_rw [e]
    have i1 : Integrable (S.indicator (fun y => h y ^ 2)) γ := hh2.indicator hS
    have i2 : Integrable (S.indicator h) γ := hh.indicator hS
    have i3 : Integrable (S.indicator (fun _ => (1:ℝ))) γ := (integrable_const (1:ℝ)).indicator hS
    have j1 := i1.const_mul (m ^ 2)
    have j2 := i2.const_mul (2 * m * I)
    have j3 := i3.const_mul (I ^ 2)
    have k1 := integral_add (j1.sub j2) j3
    have k2 := integral_sub j1 j2
    simp only [Pi.sub_apply] at k1
    rw [k1, k2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_indicator_const _ hS]
    simp only [smul_eq_mul, mul_one]
    rw [← hJ, ← hI, ← hmdef]
    ring
  have hnn : 0 ≤ ∫ y, S.indicator (fun y => (m * h y - I) ^ 2) y ∂γ :=
    integral_nonneg fun y => by
      by_cases hy : y ∈ S <;> simp [Set.indicator, hy] <;> positivity
  rw [key] at hnn
  have : m * (m * J - I ^ 2) ≥ 0 := by nlinarith
  have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ m * (m * J - I ^ 2)) hm
  nlinarith

theorem yw_coord_chi (B t : ℕ) (ht : t ≤ B) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) {L c : ℝ}
    (hLc : |L * c| ≤ 1 / 2) :
    ∑ d, qT B c d ^ 2 / qS B t g (L * c) d - 1 ≤
      2 * ∫ y, (Real.exp (c * y - c ^ 2 / 2) -
        (1 + sgn (decide (0 < y)) * (L * c) * g (topBits B t (pitIdx B y).val))) ^ 2 ∂(gaussianReal 0 1) := by
  set γ := gaussianReal 0 1 with hγ
  set f : ℝ → ℝ := fun y => Real.exp (c * y - c ^ 2 / 2) with hf
  set Pf : Bool × Fin (2 ^ B) → ℝ := fun d => 1 + sgn d.1 * (L * c) * g (topBits B t d.2.val) with hPf
  set P : ℝ → ℝ := fun y => Pf (digit B y) with hP
  set h : ℝ → ℝ := fun y => f y - P y with hhdef
  have hPeq : ∀ y, 1 + sgn (decide (0 < y)) * (L * c) * g (topBits B t (pitIdx B y).val) = P y := fun y => rfl
  simp_rw [hPeq]
  change ∑ d, qT B c d ^ 2 / qS B t g (L * c) d - 1 ≤ 2 * ∫ y, (f y - P y) ^ 2 ∂γ
  have hPb : ∀ d, 1 / 2 ≤ Pf d ∧ Pf d ≤ 3 / 2 := by
    intro d
    have hs : |sgn d.1| = 1 := by cases d.1 <;> simp [sgn]
    have key : |sgn d.1 * (L * c) * g (topBits B t d.2.val)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, hs, one_mul]
      calc |L * c| * |g (topBits B t d.2.val)| ≤ (1 / 2) * 1 :=
            mul_le_mul hLc (hg _) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by norm_num
    have := abs_le.mp key
    simp only [hPf]
    constructor <;> linarith [this.1, this.2]
  have hfm : Measurable f := by simp only [hf]; fun_prop
  have hPm : Measurable P := (measurable_of_finite Pf).comp (yw_measurable_digit B)
  have hPbd : ∀ y, |P y| ≤ 3 / 2 := fun y => by
    have := hPb (digit B y)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hfi : Integrable f γ := by
    have := yo_integrable_exp c (-(c ^ 2 / 2))
    simpa [hf, sub_eq_add_neg] using this
  have hfi2 : Integrable (fun y => f y ^ 2) γ := by
    have := yo_integrable_exp (2 * c) (-(c ^ 2))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hf]
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast; ring
  have hPi : Integrable P γ :=
    Integrable.of_bound (C := 3 / 2) hPm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hPbd y)
  have hPi2 : Integrable (fun y => P y ^ 2) γ :=
    Integrable.of_bound (C := 9 / 4) (hPm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      have := hPbd y
      have h0 := abs_nonneg (P y)
      simp only [Real.norm_eq_abs, abs_pow]
      nlinarith)
  have hhi : Integrable h γ := hfi.sub hPi
  have hhi2 : Integrable (fun y => h y ^ 2) γ := by
    have e : ∀ y, h y ^ 2 = f y ^ 2 - 2 * (f y * P y) + P y ^ 2 := fun y => by simp only [hhdef]; ring
    simp_rw [e]
    have hfP : Integrable (fun y => f y * P y) γ :=
      hfi.mul_bdd hPm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hPbd y)
    exact (hfi2.sub (hfP.const_mul 2)).add hPi2
  -- cells
  have hcell : ∀ d : Bool × Fin (2 ^ B), MeasurableSet {y : ℝ | digit B y = d} := fun d =>
    (yw_measurable_digit B) (measurableSet_singleton d)
  have hmass : ∀ d : Bool × Fin (2 ^ B), γ.real {y : ℝ | digit B y = d} = 1 / 2 ^ (B + 1) := by
    intro d
    have := yw_qT_null B d
    simpa [qT, measureReal_def, hγ] using this
  have hqS : ∀ d, qS B t g (L * c) d = Pf d * (1 / 2 ^ (B + 1)) := by
    intro d
    simp only [qS, hPf]
    rw [pow_succ]
    field_simp
  have hdiff : ∀ d, qT B c d - qS B t g (L * c) d = ∫ y, {y : ℝ | digit B y = d}.indicator h y ∂γ := by
    intro d
    have e1 : qT B c d = ∫ y, {y : ℝ | digit B y = d}.indicator f y ∂γ := yw_qT_eq_integral B c d
    have e2 : qS B t g (L * c) d = ∫ y, {y : ℝ | digit B y = d}.indicator P y ∂γ := by
      have : ∀ y, {y : ℝ | digit B y = d}.indicator P y = {y : ℝ | digit B y = d}.indicator (fun _ => Pf d) y := by
        intro y
        by_cases hy : y ∈ {y : ℝ | digit B y = d}
        · simp only [Set.indicator, hy, ite_true]
          have : digit B y = d := hy
          simp [hP, this]
        · simp [Set.indicator, hy]
      simp_rw [this]
      rw [integral_indicator_const _ (hcell d), hqS, hmass]
      simp [mul_comm]
    have e3 : ∀ y, {y : ℝ | digit B y = d}.indicator h y =
        {y : ℝ | digit B y = d}.indicator f y - {y : ℝ | digit B y = d}.indicator P y := by
      intro y; by_cases hy : y ∈ {y : ℝ | digit B y = d} <;> simp [Set.indicator, hy, hhdef]
    rw [e1, e2]
    simp_rw [e3]
    rw [integral_sub (hfi.indicator (hcell d)) (hPi.indicator (hcell d))]
  have hterm : ∀ d, (qT B c d - qS B t g (L * c) d) ^ 2 / qS B t g (L * c) d ≤
      2 * ∫ y, {y : ℝ | digit B y = d}.indicator (fun y => h y ^ 2) y ∂γ := by
    intro d
    have hmpos : 0 < γ.real {y : ℝ | digit B y = d} := by rw [hmass]; positivity
    have cs := yw_cs_cell (hcell d) hhi hhi2 hmpos
    rw [← hdiff] at cs
    have hJ : 0 ≤ ∫ y, {y : ℝ | digit B y = d}.indicator (fun y => h y ^ 2) y ∂γ :=
      integral_nonneg fun y => by
        by_cases hy : y ∈ {y : ℝ | digit B y = d} <;> simp [Set.indicator, hy] <;> positivity
    have hq : 0 < qS B t g (L * c) d := by
      have := yw_qS_pos B t g hg hLc d
      exact lt_of_lt_of_le (by positivity) this
    rw [div_le_iff₀ hq]
    have hq2 : γ.real {y : ℝ | digit B y = d} / 2 ≤ qS B t g (L * c) d := by
      rw [hqS, hmass]; nlinarith [(hPb d).1, (by positivity : (0:ℝ) < 1 / 2 ^ (B + 1))]
    nlinarith
  have hsum1 : ∑ d, (qT B c d - qS B t g (L * c) d) ^ 2 / qS B t g (L * c) d =
      ∑ d, qT B c d ^ 2 / qS B t g (L * c) d - 1 := by
    have hne : ∀ d, qS B t g (L * c) d ≠ 0 := fun d => by
      have := yw_qS_pos B t g hg hLc d
      exact (lt_of_lt_of_le (by positivity) this).ne'
    have e : ∀ d, (qT B c d - qS B t g (L * c) d) ^ 2 / qS B t g (L * c) d =
        qT B c d ^ 2 / qS B t g (L * c) d - 2 * qT B c d + qS B t g (L * c) d := by
      intro d; field_simp [hne d]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, yw_qT_sum, yw_qS_sum]
    ring
  have hpart : ∑ d : Bool × Fin (2 ^ B), ∫ y, {y : ℝ | digit B y = d}.indicator (fun y => h y ^ 2) y ∂γ =
      ∫ y, h y ^ 2 ∂γ := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show ∑ d, {y' : ℝ | digit B y' = d}.indicator (fun y => h y ^ 2) y = h y ^ 2
      rw [Finset.sum_eq_single (digit B y)]
      · simp
      · intro d _ hd
        have : y ∉ {y' : ℝ | digit B y' = d} := fun h => hd h.symm
        simp [this]
      · simp
    · intro d _
      exact hhi2.indicator (hcell d)
  rw [← hsum1, ← hpart, Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => hterm d

end GwPaper.Yw

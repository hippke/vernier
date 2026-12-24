-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChNumCov
import GwPaper.ChEMG
import GwPaper.NvMain

/-!
# Ch: numeric leaf, tail cells `0 ≤ k < 40` of direction 2  [kernel]

`Σ_{k=0}^{39} chPeCell ȳ t s k ≤ 508 / 10 ^ 8` with `ȳ = 11.43372`, `t = chCaq 2 2`, `s = chSp 2`
(value 5.074e-6; U7's arb cell sums agree after the reflection `q ↦ -q`).

## Proof plan
Interval evaluation of 40 cells, each `(Φ̄(q₀) - Φ̄(q₁)) · min 1 (chEmg(cmin, s, ȳ/2))` with `q₀ = -8 + k/10`.
Enclosures of `t` and `s` from `ch_num_enclose` (`s = √(chCa - t²)`, `Real.sqrt_le_sqrt`, `Real.le_sqrt`); `cmin` is a
`min` of two quadratic expressions in `t` (monotone in `t` on each cell: linear). `chEmg` needs upper bounds of
`Φ̄(c/s)`, `exp(-μc + μ²s²/2)`, and `1 - Φ̄(c/s - μs)` (`Φ̄` is antitone: `chPhibar` is a measure of `Ioi`; use the
lower end of the argument interval); the cell probabilities need lower bounds of `Φ̄(q₁)` and upper bounds of `Φ̄(q₀)`.
Gaussian tail and exp enclosures: Nv toolkit (`NvGaussTail`, `NvGaussCdf`, `NvExpIv`; `Nv.Phi` relates to `chPhibar` by
`chPhibar z = 1 - Nv.Phi z`), `decide +kernel` on the integer interval arithmetic with the soundness lemma (GwQ5/Sound
pattern). If one compile exceeds the 6 GB cap, split the cell range into private lemmas proved in separate helper files
named `ChNumPE2a_1`, `ChNumPE2a_2` (and report it).

## Proof as implemented
`Φ̄` is enclosed by the series `Φ(z) - 1/2 = φ(z) Σ z^{2n+1}/(2n+1)!!` with remainder `z^{2N}/((2N-1)!! 2)`
(`pphi_series`, derivative + monotonicity argument), evaluated in Horner form by the Nv evaluator (`puE`, `plE`).
For the large-argument tail term (`z ∈ [5.7, 9.9]`) the cancellation `1/2 - φ S` needs `π` to about 30 digits:
`pu2E` uses the upper bound `π < 3.1415926535897932384626433832795029` (Mathlib's `pi_lt_sqrtTwoAddSeries 60`
checked with the Nv evaluator). Cells `20 ≤ k < 40` use `emg_ub` (`pemg_ub`) with rational enclosures of `t` and `s`;
cells `k < 20` use the weight bound `1` (their total is `≤ 10^-9`). Twelve `decide +kernel` checks of 2 or 10 cells each.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private abbrev pphi (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

private lemma pphi_even (x : ℝ) : pphi (-x) = pphi x := by
  simp [pphi, gaussianPDFReal_def]

private lemma pphi_fun : pphi = fun x => Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π) := by
  funext y; exact GwPaper.Nv.gaussPdf_eq y

private lemma pphi_deriv (x : ℝ) : HasDerivAt pphi (-x * pphi x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1
    simp
  have h2 := (h1.exp).div_const (Real.sqrt (2 * π))
  rw [← pphi_fun] at h2
  convert h2 using 1
  show -x * gaussianPDFReal 0 1 x = _
  rw [GwPaper.Nv.gaussPdf_eq]; ring

private lemma pphi_cont : Continuous pphi := by
  rw [pphi_fun]; fun_prop

private lemma pPhi_eq (w : ℝ) : GwPaper.Nv.Phi w = 1 / 2 + ∫ x in (0:ℝ)..w, pphi x := by
  rcases le_total 0 w with h | h
  · have := GwPaper.Nv.Phi_sub h
    rw [GwPaper.Nv.Phi_zero] at this
    simp only [pphi]; linarith
  · have := GwPaper.Nv.Phi_sub h
    rw [GwPaper.Nv.Phi_zero] at this
    rw [intervalIntegral.integral_symm]
    simp only [pphi]; linarith

private lemma pPhi_deriv (w : ℝ) : HasDerivAt GwPaper.Nv.Phi (pphi w) w := by
  have h : HasDerivAt (fun w => ∫ x in (0:ℝ)..w, pphi x) (pphi w) w :=
    intervalIntegral.integral_hasDerivAt_right (pphi_cont.intervalIntegrable _ _)
      (pphi_cont.stronglyMeasurableAtFilter _ _) pphi_cont.continuousAt
  have h2 := h.const_add (1 / 2 : ℝ)
  have : GwPaper.Nv.Phi = fun w => 1 / 2 + ∫ x in (0:ℝ)..w, pphi x := funext pPhi_eq
  rw [this]; exact h2


-- series part 2 (to be appended after S1 content, inside namespace)
private def pdc (N : ℕ) : ℕ := Nat.doubleFactorial (2 * N - 1)

private lemma pdc_pos (N : ℕ) : 0 < pdc N := Nat.doubleFactorial_pos _

private lemma pdc_succ_nat (N : ℕ) : pdc (N + 1) = (2 * N + 1) * pdc N := by
  rcases N with _ | M
  · simp [pdc]
  · have h1 : 2 * (M + 1 + 1) - 1 = (2 * M + 1) + 2 := by omega
    have h2 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
    simp only [pdc, h1, h2]
    rw [Nat.doubleFactorial_add_two]
    ring

private lemma pdc_succ (N : ℕ) : (pdc (N + 1) : ℝ) = (2 * N + 1) * (pdc N : ℝ) := by
  rw [pdc_succ_nat]; push_cast; ring

private def pgS (N : ℕ) (z : ℝ) : ℝ :=
  pphi z * ∑ n ∈ Finset.range N, z ^ (2 * n + 1) / (pdc (n + 1) : ℝ)

private lemma pgS_deriv (N : ℕ) (z : ℝ) :
    HasDerivAt (pgS N) (pphi z * (1 - z ^ (2 * N) / (pdc N : ℝ))) z := by
  induction N with
  | zero =>
    have : pgS 0 = fun _ => 0 := by funext x; simp [pgS]
    rw [this]
    have h : (pdc 0 : ℝ) = 1 := by simp [pdc]
    rw [h]; simp
    exact hasDerivAt_const _ _
  | succ N ih =>
    have hc : (0:ℝ) < pdc (N + 1) := by exact_mod_cast pdc_pos _
    have hc0 : (0:ℝ) < pdc N := by exact_mod_cast pdc_pos _
    have e : pgS (N + 1) = fun x => pgS N x + pphi x * (x ^ (2 * N + 1) / (pdc (N + 1) : ℝ)) := by
      funext x; simp [pgS, Finset.sum_range_succ, mul_add]
    rw [e]
    have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1) / (pdc (N + 1) : ℝ))
        (((2 * N + 1 : ℕ) : ℝ) * z ^ (2 * N) / (pdc (N + 1) : ℝ)) z := by
      have := (hasDerivAt_pow (2 * N + 1) z).div_const (pdc (N + 1) : ℝ)
      simpa using this
    have h2 := (pphi_deriv z).mul h1
    have h3 := ih.add h2
    convert h3 using 1
    rw [pdc_succ]
    push_cast
    field_simp
    ring

private lemma pgS_odd (N : ℕ) (z : ℝ) : pgS N (-z) = - pgS N z := by
  unfold pgS
  rw [pphi_even]
  have : ∀ n ∈ Finset.range N, (-z) ^ (2 * n + 1) / (pdc (n + 1) : ℝ) = -(z ^ (2 * n + 1) / (pdc (n + 1) : ℝ)) := by
    intro n _
    rw [Odd.neg_pow ⟨n, rfl⟩]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]; ring

private def pH (N : ℕ) (z : ℝ) : ℝ := GwPaper.Nv.Phi z - 1 / 2 - pgS N z

private lemma pH_deriv (N : ℕ) (z : ℝ) :
    HasDerivAt (pH N) (pphi z * (z ^ (2 * N) / (pdc N : ℝ))) z := by
  have := ((pPhi_deriv z).sub_const (1/2 : ℝ)).sub (pgS_deriv N z)
  exact this.congr_deriv (by ring)

private lemma pH_zero (N : ℕ) : pH N 0 = 0 := by
  simp [pH, pgS, GwPaper.Nv.Phi_zero]

private lemma pH_nonneg {N : ℕ} {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pH N z := by
  have hmono : Monotone (pH N) := by
    apply monotone_of_deriv_nonneg
    · intro x; exact (pH_deriv N x).differentiableAt
    · intro x
      rw [(pH_deriv N x).deriv]
      have hc : (0:ℝ) < pdc N := by exact_mod_cast pdc_pos _
      have h0 : 0 ≤ pphi x := gaussianPDFReal_nonneg _ _ _
      have : 0 ≤ x ^ (2 * N) := by rw [pow_mul]; positivity
      positivity
  have := hmono hz
  rwa [pH_zero] at this

private lemma pH_le {N : ℕ} {z : ℝ} (hz : 0 ≤ z) : pH N z ≤ z ^ (2 * N) / (pdc N : ℝ) / 2 := by
  have hc : (0:ℝ) < pdc N := by exact_mod_cast pdc_pos _
  set K : ℝ → ℝ := fun x => (z ^ (2 * N) / (pdc N : ℝ)) * (GwPaper.Nv.Phi x - 1 / 2) - pH N x with hK
  have hKd : ∀ x, HasDerivAt K (pphi x * (z ^ (2 * N) / (pdc N : ℝ)) - pphi x * (x ^ (2 * N) / (pdc N : ℝ))) x := by
    intro x
    have := (((pPhi_deriv x).sub_const (1/2 : ℝ)).const_mul (z ^ (2 * N) / (pdc N : ℝ))).sub (pH_deriv N x)
    exact this.congr_deriv (by ring)
  have hmono : MonotoneOn K (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun x _ => (hKd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hKd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hKd x).deriv]
      have h0 : 0 ≤ pphi x := gaussianPDFReal_nonneg _ _ _
      have : x ^ (2 * N) ≤ z ^ (2 * N) := pow_le_pow_left₀ hx.1.le hx.2.le _
      have h3 : x ^ (2 * N) / (pdc N : ℝ) ≤ z ^ (2 * N) / (pdc N : ℝ) := div_le_div_of_nonneg_right this hc.le
      nlinarith
  have hK0 : K 0 = 0 := by simp [hK, pH_zero, GwPaper.Nv.Phi_zero]
  have hKz := hmono (left_mem_Icc.2 hz) (right_mem_Icc.2 hz) hz
  rw [hK0] at hKz
  have hPhi : GwPaper.Nv.Phi z ≤ 1 := by unfold GwPaper.Nv.Phi; exact cdf_le_one _ _
  have hp : 0 ≤ z ^ (2 * N) / (pdc N : ℝ) := by
    have : 0 ≤ z ^ (2 * N) := by positivity
    positivity
  simp only [hK] at hKz
  nlinarith

private theorem pphi_series (N : ℕ) (z : ℝ) :
    |GwPaper.Nv.Phi z - 1 / 2 - pgS N z| ≤ z ^ (2 * N) / (pdc N : ℝ) / 2 := by
  change |pH N z| ≤ _
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg (pH_nonneg h)]; exact pH_le h
  · have h' : 0 ≤ -z := by linarith
    have hodd : pH N z = - pH N (-z) := by
      simp only [pH, pgS_odd, GwPaper.Nv.Phi_neg]; ring
    rw [hodd, abs_neg, abs_of_nonneg (pH_nonneg h')]
    have := pH_le (N := N) h'
    rwa [Even.neg_pow ⟨N, by ring⟩] at this

-- part 3: chPhibar facts, expressions, emg bound, cell bound
private lemma pPhibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  unfold chPhibar
  rw [GwPaper.Nv.Phi_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma pPhibar_neg (x : ℝ) : chPhibar (-x) = 1 - chPhibar x := by
  rw [pPhibar_eq, pPhibar_eq, GwPaper.Nv.Phi_neg]

private lemma pPhibar_anti {a b : ℝ} (h : a ≤ b) : chPhibar b ≤ chPhibar a := by
  rw [pPhibar_eq, pPhibar_eq]
  have : GwPaper.Nv.Phi a ≤ GwPaper.Nv.Phi b := by
    unfold GwPaper.Nv.Phi; exact monotone_cdf _ h
  linarith

private lemma pPhibar_nonneg (z : ℝ) : 0 ≤ chPhibar z := measureReal_nonneg

/-! Horner forms (avoid dividing by huge constants in fixed-point arithmetic) -/

private def phornR (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, m => 1 + x / (2 * (m : ℝ) + 3) * phornR x k (m + 1)

private def pTm (x : ℝ) (m j : ℕ) : ℝ := ∏ i ∈ Finset.range j, x / (2 * ((m + i : ℕ) : ℝ) + 3)

private lemma pTm_succ (x : ℝ) (m j : ℕ) :
    pTm x m (j + 1) = x / (2 * (m : ℝ) + 3) * pTm x (m + 1) j := by
  have h2 : ∏ i ∈ Finset.range j, x / (2 * ((m + (i + 1) : ℕ) : ℝ) + 3) = pTm x (m + 1) j := by
    unfold pTm
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring_nf
  unfold pTm
  rw [Finset.prod_range_succ' (fun i => x / (2 * ((m + i : ℕ) : ℝ) + 3)) j]
  have h3 : ((m + 0 : ℕ) : ℝ) = m := by simp
  rw [h3]
  unfold pTm at h2
  rw [h2]; ring

private lemma phornR_eq (x : ℝ) : ∀ k m : ℕ, phornR x k m = ∑ j ∈ Finset.range k, pTm x m j := by
  intro k
  induction k with
  | zero => intro m; simp [phornR]
  | succ k ih =>
    intro m
    rw [Finset.sum_range_succ']
    simp only [phornR]
    rw [ih (m + 1), Finset.mul_sum]
    have h0 : pTm x m 0 = 1 := by simp [pTm]
    have hs : ∑ j ∈ Finset.range k, x / (2 * (m : ℝ) + 3) * pTm x (m + 1) j =
        ∑ j ∈ Finset.range k, pTm x m (j + 1) :=
      Finset.sum_congr rfl (fun j _ => (pTm_succ x m j).symm)
    rw [hs, h0]
    ring

private lemma pTm_zero (x : ℝ) : ∀ j : ℕ, pTm x 0 j = x ^ j / (pdc (j + 1) : ℝ) := by
  intro j
  induction j with
  | zero => simp [pTm, pdc, Nat.doubleFactorial]
  | succ j ih =>
    have hpos : (0:ℝ) < pdc (j + 1) := by exact_mod_cast pdc_pos _
    have e := pdc_succ (j + 1)
    unfold pTm at ih ⊢
    rw [Finset.prod_range_succ, ih]
    push_cast at e ⊢
    rw [e]
    field_simp
    ring

private lemma pgS_horner (N : ℕ) (z : ℝ) : pgS N z = pphi z * (z * phornR (z ^ 2) N 0) := by
  unfold pgS
  rw [phornR_eq]
  have h : ∑ n ∈ Finset.range N, z ^ (2 * n + 1) / (pdc (n + 1) : ℝ) =
      z * ∑ j ∈ Finset.range N, pTm (z ^ 2) 0 j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pTm_zero, ← pow_mul]; ring
  rw [h]

open GwPaper.Nv in
private def phornE (z2 : NvExpr) : ℕ → ℕ → NvExpr
  | 0, _ => .rat 0 1
  | k + 1, m => .add (.rat 1 1) (.mul (.div z2 (.rat (2 * (m : ℤ) + 3) 1)) (phornE z2 k (m + 1)))

open GwPaper.Nv in
private lemma phornE_eval (z2 : NvExpr) : ∀ k m : ℕ, (phornE z2 k m).eval = phornR z2.eval k m := by
  intro k
  induction k with
  | zero => intro m; simp [phornE, phornR, NvExpr.eval]
  | succ k ih =>
    intro m
    simp only [phornE, phornR, NvExpr.eval, ih]
    push_cast
    ring

open GwPaper.Nv in
private def pprodE (z2 : NvExpr) : ℕ → NvExpr
  | 0 => .rat 1 1
  | n + 1 => .mul (pprodE z2 n) (.div z2 (.rat (2 * (n : ℤ) + 1) 1))

open GwPaper.Nv in
private lemma pprodE_eval (z2 : NvExpr) : ∀ n : ℕ, (pprodE z2 n).eval = z2.eval ^ n / (pdc n : ℝ) := by
  intro n
  induction n with
  | zero => simp [pprodE, pdc, NvExpr.eval]
  | succ n ih =>
    have hpos : (0:ℝ) < pdc n := by exact_mod_cast pdc_pos _
    have e := pdc_succ n
    simp only [pprodE, NvExpr.eval, ih]
    push_cast
    rw [e]
    field_simp
    ring

open GwPaper.Nv in
/-- the normal density times `Σ_{n<N} z^{2n+1}/(2n+1)!!` -/
private def pgE (N : ℕ) (z : NvExpr) : NvExpr :=
  .mul (gaussPdfE z) (.mul z (phornE (.npow z 2) N 0))

open GwPaper.Nv in
private def peE (N : ℕ) (z : NvExpr) : NvExpr :=
  .div (pprodE (.npow z 2) N) (.rat 2 1)

open GwPaper.Nv in
private lemma pgE_eval (N : ℕ) (z : NvExpr) : (pgE N z).eval = pgS N z.eval := by
  rw [pgS_horner]
  simp only [pgE, NvExpr.eval, eval_gaussPdfE, phornE_eval, pphi]

open GwPaper.Nv in
private lemma peE_eval (N : ℕ) (z : NvExpr) : (peE N z).eval = z.eval ^ (2 * N) / (pdc N : ℝ) / 2 := by
  simp only [peE, NvExpr.eval, pprodE_eval, pow_mul]
  norm_num

open GwPaper.Nv in
private def puE (N : ℕ) (z : NvExpr) : NvExpr := .add (.sub (.rat 1 2) (pgE N z)) (peE N z)

open GwPaper.Nv in
private def plE (N : ℕ) (z : NvExpr) : NvExpr := .sub (.sub (.rat 1 2) (pgE N z)) (peE N z)

open GwPaper.Nv in
private lemma puE_ge (N : ℕ) (z : NvExpr) : chPhibar z.eval ≤ (puE N z).eval := by
  have h := (abs_le.1 (pphi_series N z.eval)).1
  simp only [puE, NvExpr.eval, pgE_eval, peE_eval]
  rw [pPhibar_eq]
  norm_num
  linarith

open GwPaper.Nv in
private lemma plE_le (N : ℕ) (z : NvExpr) : (plE N z).eval ≤ chPhibar z.eval := by
  have h := (abs_le.1 (pphi_series N z.eval)).2
  simp only [plE, NvExpr.eval, pgE_eval, peE_eval]
  rw [pPhibar_eq]
  norm_num
  linarith

/-! High-precision upper bound of `π` (for the cancellation in the large-`z` tail) -/

open GwPaper.Nv in
private def pPiE : ℕ → NvExpr
  | 0 => .rat 0 1
  | n + 1 => .sqrt (.add (.rat 2 1) (pPiE n))

open GwPaper.Nv in
private lemma pPiE_eval : ∀ n : ℕ, (pPiE n).eval = Real.sqrtTwoAddSeries 0 n := by
  intro n
  induction n with
  | zero => simp [pPiE, NvExpr.eval, Real.sqrtTwoAddSeries]
  | succ n ih => simp [pPiE, NvExpr.eval, ih, Real.sqrtTwoAddSeries]

open GwPaper.Nv in
private def pPiX : NvExpr := .mul (.rat (2 ^ 61) 1) (.sqrt (.sub (.rat 2 1) (pPiE 60)))

open GwPaper.Nv in
set_option maxRecDepth 100000 in
private lemma pPiX_eval : pPiX.eval = 2 ^ (60 + 1) * Real.sqrt (2 - Real.sqrtTwoAddSeries 0 60) := by
  simp only [pPiX, NvExpr.eval, pPiE_eval]
  generalize Real.sqrtTwoAddSeries 0 60 = S
  norm_num

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma ppi_chk : NvExpr.checkLe 256 (.add pPiX (.rat 1 (4 ^ 60))) 31415926535897932384626433832795029 (10 ^ 34) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxRecDepth 100000 in
private lemma pi_lt_hi : π < (31415926535897932384626433832795029 : ℝ) / 10 ^ 34 := by
  have h1 := Real.pi_lt_sqrtTwoAddSeries 60
  have h2 := nv_le ppi_chk
  simp only [NvExpr.eval, pPiX_eval] at h2
  generalize Real.sqrtTwoAddSeries 0 60 = S at h1 h2
  norm_num at h1 h2 ⊢
  linarith

open GwPaper.Nv in
private def pSE : NvExpr := .mul (.rat 2 1) (.rat 31415926535897932384626433832795029 (10 ^ 34))

open GwPaper.Nv in
private lemma pSE_ge : 2 * π ≤ pSE.eval := by
  have := pi_lt_hi
  simp only [pSE, NvExpr.eval]
  norm_num
  linarith

open GwPaper.Nv in
private def pgloE (N : ℕ) (z : NvExpr) : NvExpr :=
  .mul (.div (.exp (.neg (.div (.npow z 2) (.rat 2 1)))) (.sqrt pSE)) (.mul z (phornE (.npow z 2) N 0))

open GwPaper.Nv in
private def pu2E (N : ℕ) (z : NvExpr) : NvExpr := .add (.sub (.rat 1 2) (pgloE N z)) (peE N z)

open GwPaper.Nv in
private lemma pgloE_le (N : ℕ) (z : NvExpr) (hz : 0 ≤ z.eval) : (pgloE N z).eval ≤ pgS N z.eval := by
  have e2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hS : 0 < pSE.eval := lt_of_lt_of_le (by positivity) pSE_ge
  have hsq : Real.sqrt (2 * π) ≤ Real.sqrt pSE.eval := Real.sqrt_le_sqrt pSE_ge
  have hφ : Real.exp (-(z.eval ^ 2 / 2)) / Real.sqrt pSE.eval ≤ pphi z.eval := by
    rw [pphi, GwPaper.Nv.gaussPdf_eq]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.2 (by positivity)) hsq
  have hH : 0 ≤ z.eval * phornR (z.eval ^ 2) N 0 := by
    rw [phornR_eq]
    refine mul_nonneg hz (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ => ?_)
    positivity
  simp only [pgloE, NvExpr.eval, phornE_eval, e2]
  rw [pgS_horner]
  exact mul_le_mul_of_nonneg_right hφ hH

open GwPaper.Nv in
private lemma pu2E_ge (N : ℕ) (z : NvExpr) (hz : 0 ≤ z.eval) : chPhibar z.eval ≤ (pu2E N z).eval := by
  have h := (abs_le.1 (pphi_series N z.eval)).1
  have h2 := pgloE_le N z hz
  simp only [pu2E, NvExpr.eval, peE_eval]
  rw [pPhibar_eq]
  norm_num
  linarith

private lemma pemg_ub {s μ c cl cu sL sU zA zB eU PA PB : ℝ} (hμ : 0 < μ) (hsL : 0 < sL)
    (h1 : sL ≤ s) (h2 : s ≤ sU) (hcl : cl ≤ c) (hcu : c ≤ cu)
    (hzA1 : zA ≤ cl / sL) (hzA2 : zA ≤ cl / sU) (hzB : zB ≤ μ * sL - cu / sL)
    (hmon : 0 ≤ μ * sL ^ 2 + cu)
    (heU : Real.exp (-(μ * cl) + μ ^ 2 * sU ^ 2 / 2) ≤ eU)
    (hPA : chPhibar zA ≤ PA) (hPB : chPhibar zB ≤ PB) :
    chEmg c s μ ≤ PA + eU * PB := by
  have hs : 0 < s := lt_of_lt_of_le hsL h1
  have hsU : 0 < sU := lt_of_lt_of_le hs h2
  have hA : zA ≤ c / s := by
    have h3 : cl / s ≤ c / s := div_le_div_of_nonneg_right hcl hs.le
    have h4 : zA ≤ cl / s := by
      rcases le_total 0 cl with h | h
      · exact hzA2.trans (div_le_div_of_nonneg_left h hs h2)
      · refine hzA1.trans ?_
        rw [div_le_div_iff₀ hsL hs]; nlinarith
    linarith
  have hB : zB ≤ μ * s - c / s := by
    have h3 : cu / s ≥ c / s := div_le_div_of_nonneg_right hcu hs.le
    have h4 : μ * sL - cu / sL ≤ μ * s - cu / s := by
      rw [← sub_nonneg]
      have e : μ * s - cu / s - (μ * sL - cu / sL) = (s - sL) * (μ * s * sL + cu) / (s * sL) := by
        field_simp; ring
      rw [e]
      apply div_nonneg
      · apply mul_nonneg (by linarith)
        have h6 : μ * sL ^ 2 ≤ μ * s * sL := by
          nlinarith [mul_nonneg hμ.le (mul_nonneg hsL.le (sub_nonneg.2 h1))]
        linarith
      · positivity
    linarith
  have hexp : Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) ≤ eU := by
    refine le_trans (Real.exp_le_exp.2 ?_) heU
    have h7 : s ^ 2 ≤ sU ^ 2 := by nlinarith
    have h8 : μ ^ 2 * s ^ 2 ≤ μ ^ 2 * sU ^ 2 := mul_le_mul_of_nonneg_left h7 (sq_nonneg μ)
    have h9 : μ * cl ≤ μ * c := mul_le_mul_of_nonneg_left hcl hμ.le
    linarith
  have hone : 1 - chPhibar (c / s - μ * s) ≤ PB := by
    have : 1 - chPhibar (c / s - μ * s) = chPhibar (μ * s - c / s) := by
      rw [← pPhibar_neg]; congr 1; ring
    rw [this]
    exact (pPhibar_anti hB).trans hPB
  unfold chEmg
  have hPB0 : 0 ≤ 1 - chPhibar (c / s - μ * s) := by
    have := (pPhibar_nonneg (μ * s - c / s))
    have e : 1 - chPhibar (c / s - μ * s) = chPhibar (μ * s - c / s) := by
      rw [← pPhibar_neg]; congr 1; ring
    rw [e]; exact this
  have := mul_le_mul hexp hone hPB0 ((Real.exp_pos _).le.trans hexp)
  have h5 : chPhibar (c / s) ≤ PA := (pPhibar_anti hA).trans hPA
  linarith

private lemma pcell_core {yb t s W PU PL q0 : ℝ} (hq : q0 + (q0 + 1 / 10) ≤ 0) (hyb : 0 < yb)
    (ht : t ≤ 0) (hs : 0 < s)
    (hE : chEmg (yb - t * q0 - q0 ^ 2 / yb) s (yb / 2) ≤ W)
    (hPU : chPhibar (-(q0 + 1 / 10)) ≤ PU) (hPL : PL ≤ chPhibar (-q0)) :
    (chPhibar q0 - chPhibar (q0 + 1 / 10)) *
      min 1 (chEmg (min (yb - t * q0 - q0 ^ 2 / yb) (yb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / yb)) s (yb / 2))
      ≤ (PU - PL) * W := by
  have hc : yb - t * q0 - q0 ^ 2 / yb ≤ yb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / yb := by
    have h1 : (q0 + 1 / 10) ^ 2 / yb - q0 ^ 2 / yb ≤ 0 := by
      rw [← sub_div]; apply div_nonpos_of_nonpos_of_nonneg _ hyb.le
      nlinarith
    nlinarith
  rw [min_eq_left hc]
  have hE0 := ch_emg_nonneg (s := s) (μ := yb / 2) hs (by linarith) (yb - t * q0 - q0 ^ 2 / yb)
  have hprob : chPhibar q0 - chPhibar (q0 + 1 / 10) = chPhibar (-(q0 + 1 / 10)) - chPhibar (-q0) := by
    have e1 := pPhibar_neg q0
    have e2 := pPhibar_neg (q0 + 1 / 10)
    linarith
  have hprob0 : 0 ≤ chPhibar q0 - chPhibar (q0 + 1 / 10) := by
    have := pPhibar_anti (a := q0) (b := q0 + 1 / 10) (by linarith)
    linarith
  have hmin1 : min 1 (chEmg (yb - t * q0 - q0 ^ 2 / yb) s (yb / 2)) ≤ W := (min_le_right _ _).trans hE
  have hW0 : 0 ≤ W := hE0.trans hE
  calc _ ≤ (chPhibar q0 - chPhibar (q0 + 1 / 10)) * W := mul_le_mul_of_nonneg_left hmin1 hprob0
    _ ≤ (PU - PL) * W := by
        apply mul_le_mul_of_nonneg_right _ hW0
        rw [hprob]; linarith

/-- cell bound from a bound `W` of the EMG weight -/
private lemma pcell_of_emg {yb t s W PU PL : ℝ} (k : ℕ) (hk : k ≤ 79) (hyb : 0 < yb) (ht : t ≤ 0)
    (hs : 0 < s)
    (hE : chEmg (yb - t * (-8 + (k : ℝ) / 10) - (-8 + (k : ℝ) / 10) ^ 2 / yb) s (yb / 2) ≤ W)
    (hPU : chPhibar (-(-8 + (k : ℝ) / 10 + 1 / 10)) ≤ PU) (hPL : PL ≤ chPhibar (-(-8 + (k : ℝ) / 10))) :
    chPeCell yb t s k ≤ (PU - PL) * W := by
  have hk' : (k : ℝ) ≤ 79 := by exact_mod_cast hk
  exact pcell_core (q0 := -8 + (k : ℝ) / 10) (by linarith) hyb ht hs hE hPU hPL

-- part 4: rational data, cell lemmas, assembly
private def pybq : ℚ := 1143372 / 100000
private def pmuq : ℚ := pybq / 2
private def ptLq : ℚ := -1930778 / 10 ^ 6
private def ptUq : ℚ := -1930776 / 10 ^ 6
private def psLq : ℚ := 127870102 / 10 ^ 8
private def psUq : ℚ := 127870483 / 10 ^ 8
private lemma ptLq_cast : ((ptLq : ℚ) : ℝ) = -1930778 / 10 ^ 6 := by norm_num [ptLq]
private lemma ptUq_cast : ((ptUq : ℚ) : ℝ) = -1930776 / 10 ^ 6 := by norm_num [ptUq]
private lemma psLq_cast : ((psLq : ℚ) : ℝ) = 127870102 / 10 ^ 8 := by norm_num [psLq]
private lemma psUq_cast : ((psUq : ℚ) : ℝ) = 127870483 / 10 ^ 8 := by norm_num [psUq]
private def pq0 (k : ℕ) : ℚ := -8 + (k : ℚ) / 10
private def pcl (k : ℕ) : ℚ := pybq - ptLq * pq0 k - pq0 k ^ 2 / pybq
private def pcu (k : ℕ) : ℚ := pybq - ptUq * pq0 k - pq0 k ^ 2 / pybq
private def prd (x : ℚ) : ℚ := (((x * 10 ^ 8).num / ((x * 10 ^ 8).den : ℤ) : ℤ) : ℚ) / 10 ^ 8
private def pzA (k : ℕ) : ℚ := prd (min (pcl k / psLq) (pcl k / psUq))
private def pzB (k : ℕ) : ℚ := prd (pmuq * psLq - pcu k / psLq)
private def pee (k : ℕ) : ℚ := -(pmuq * pcl k) + pmuq ^ 2 * psUq ^ 2 / 2

private def pok (k : ℕ) : Prop :=
  pzA k ≤ pcl k / psLq ∧ pzA k ≤ pcl k / psUq ∧ pzB k ≤ pmuq * psLq - pcu k / psLq ∧
    0 ≤ pmuq * psLq ^ 2 + pcu k ∧ 0 ≤ pzB k

private instance (k : ℕ) : Decidable (pok k) := by unfold pok; infer_instance

private lemma pok_all : ∀ k : ℕ, k < 20 → pok (20 + k) := by decide +kernel

open GwPaper.Nv in
private def ratE (q : ℚ) : NvExpr := .rat q.num q.den

open GwPaper.Nv in
private lemma ratE_eval (q : ℚ) : (ratE q).eval = (q : ℝ) := by
  simp only [ratE, NvExpr.eval]
  rw [Rat.cast_def]

open GwPaper.Nv in
private def pcrudeE (N1 : ℕ) (k : ℕ) : NvExpr :=
  .sub (puE N1 (ratE (-(pq0 k + 1 / 10)))) (plE N1 (ratE (-(pq0 k))))

open GwPaper.Nv in
private def pcellE (N1 N2 N3 : ℕ) (k : ℕ) : NvExpr :=
  .mul (pcrudeE N1 k)
    (.add (puE N2 (ratE (pzA k))) (.mul (.exp (ratE (pee k))) (pu2E N3 (ratE (pzB k)))))

private lemma pq0_cast (k : ℕ) : ((pq0 k : ℚ) : ℝ) = -8 + (k : ℝ) / 10 := by
  simp [pq0]

private lemma pybq_cast : ((pybq : ℚ) : ℝ) = chYb := by
  simp [pybq, chYb]

open GwPaper.Nv in
private lemma pcrudeE_ge (N1 : ℕ) {t s : ℝ} (k : ℕ) (hk : k ≤ 79) (ht : t ≤ 0) (hs : 0 < s) :
    chPeCell chYb t s k ≤ (pcrudeE N1 k).eval := by
  have hyb : (0:ℝ) < chYb := by unfold chYb; norm_num
  have := pcell_of_emg (W := 1) (PU := (puE N1 (ratE (-(pq0 k + 1 / 10)))).eval)
    (PL := (plE N1 (ratE (-(pq0 k)))).eval) k hk hyb ht hs
    (ch_emg_le_one hs (by linarith) _) ?_ ?_
  · simpa [pcrudeE, NvExpr.eval] using this
  · refine le_trans (le_of_eq ?_) (puE_ge N1 (ratE (-(pq0 k + 1 / 10))))
    rw [ratE_eval]; push_cast; rw [pq0_cast]
  · refine le_trans (plE_le N1 (ratE (-(pq0 k)))) (le_of_eq ?_)
    rw [ratE_eval]; push_cast; rw [pq0_cast]

open GwPaper.Nv in
private lemma pcellE_ge (N1 N2 N3 : ℕ) {t s : ℝ} (k : ℕ) (hk : k < 20)
    (htL : (ptLq : ℝ) ≤ t) (htU : t ≤ (ptUq : ℝ)) (hsL : (psLq : ℝ) ≤ s) (hsU : s ≤ (psUq : ℝ)) :
    chPeCell chYb t s (20 + k) ≤ (pcellE N1 N2 N3 (20 + k)).eval := by
  obtain ⟨hA1, hA2, hB, hmon, hB0⟩ := pok_all k hk
  have hyb : (0:ℝ) < chYb := by unfold chYb; norm_num
  have hsLpos : (0:ℝ) < (psLq : ℝ) := by unfold psLq; norm_num
  have hs : 0 < s := lt_of_lt_of_le hsLpos hsL
  have ht0 : t ≤ 0 := htU.trans (by unfold ptUq; norm_num)
  have hk79 : 20 + k ≤ 79 := by omega
  set K := 20 + k with hK
  have hmu : (chYb / 2 : ℝ) = (pmuq : ℝ) := by
    rw [← pybq_cast]; simp [pmuq]
  have hq0 : -8 + (K : ℝ) / 10 = ((pq0 K : ℚ) : ℝ) := (pq0_cast K).symm
  have hq0neg : (pq0 K : ℝ) ≤ 0 := by
    rw [pq0_cast]; have : (K : ℝ) ≤ 79 := by exact_mod_cast hk79
    linarith
  -- bounds on c
  have hcl : ((pcl K : ℚ) : ℝ) ≤ chYb - t * (-8 + (K : ℝ) / 10) - (-8 + (K : ℝ) / 10) ^ 2 / chYb := by
    rw [hq0]
    have : ((pcl K : ℚ) : ℝ) = chYb - (ptLq : ℝ) * (pq0 K : ℝ) - (pq0 K : ℝ) ^ 2 / chYb := by
      simp only [pcl]; push_cast; rw [pybq_cast]
    rw [this]
    nlinarith
  have hcu : chYb - t * (-8 + (K : ℝ) / 10) - (-8 + (K : ℝ) / 10) ^ 2 / chYb ≤ ((pcu K : ℚ) : ℝ) := by
    rw [hq0]
    have : ((pcu K : ℚ) : ℝ) = chYb - (ptUq : ℝ) * (pq0 K : ℝ) - (pq0 K : ℝ) ^ 2 / chYb := by
      simp only [pcu]; push_cast; rw [pybq_cast]
    rw [this]
    nlinarith
  have hE : chEmg (chYb - t * (-8 + (K : ℝ) / 10) - (-8 + (K : ℝ) / 10) ^ 2 / chYb) s (chYb / 2) ≤
      (puE N2 (ratE (pzA K))).eval + (Real.exp (ratE (pee K)).eval) * (pu2E N3 (ratE (pzB K))).eval := by
    rw [hmu]
    refine pemg_ub (μ := (pmuq : ℝ)) (cl := ((pcl K : ℚ) : ℝ)) (cu := ((pcu K : ℚ) : ℝ)) (sL := (psLq : ℝ))
      (sU := (psUq : ℝ)) (zA := (pzA K : ℝ)) (zB := (pzB K : ℝ)) (by rw [← hmu]; linarith)
      hsLpos hsL hsU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hcl
    · exact hcu
    · exact_mod_cast hA1
    · exact_mod_cast hA2
    · exact_mod_cast hB
    · exact_mod_cast hmon
    · rw [ratE_eval]
      refine Real.exp_le_exp.2 (le_of_eq ?_)
      push_cast [pee]; ring
    · have := puE_ge N2 (ratE (pzA K)); rw [ratE_eval] at this; exact this
    · have := pu2E_ge N3 (ratE (pzB K)) (by rw [ratE_eval]; exact_mod_cast hB0); rw [ratE_eval] at this; exact this
  have := pcell_of_emg (W := (puE N2 (ratE (pzA K))).eval +
      (Real.exp (ratE (pee K)).eval) * (pu2E N3 (ratE (pzB K))).eval)
    (PU := (puE N1 (ratE (-(pq0 K + 1 / 10)))).eval)
    (PL := (plE N1 (ratE (-(pq0 K)))).eval) K hk79 hyb ht0 hs hE ?_ ?_
  · simpa [pcellE, pcrudeE, NvExpr.eval] using this
  · refine le_trans (le_of_eq ?_) (puE_ge N1 (ratE (-(pq0 K + 1 / 10))))
    rw [ratE_eval]; push_cast; rw [pq0_cast]
  · refine le_trans (plE_le N1 (ratE (-(pq0 K)))) (le_of_eq ?_)
    rw [ratE_eval]; push_cast; rw [pq0_cast]

open GwPaper.Nv in
private lemma pcrude_group (s e n : ℕ) (he : s + n = e) (hn : e ≤ 80) {t sp : ℝ} (ht : t ≤ 0) (hs : 0 < sp) :
    ∑ k ∈ Finset.Ico s e, chPeCell chYb t sp k ≤ (sumFromE (pcrudeE 150) s n).eval := by
  subst he
  rw [eval_sumFromE, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  exact pcrudeE_ge 150 (t := t) (s := sp) (s + i) (by omega) ht hs

open GwPaper.Nv in
private lemma pemg_group (s e n : ℕ) (he : s + n = e) (hs0 : 20 ≤ s) (hn : e ≤ 40) {t sp : ℝ}
    (htL : (ptLq : ℝ) ≤ t) (htU : t ≤ (ptUq : ℝ)) (hsL : (psLq : ℝ) ≤ sp) (hsU : sp ≤ (psUq : ℝ)) :
    ∑ k ∈ Finset.Ico s e, chPeCell chYb t sp k ≤ (sumFromE (pcellE 150 70 230) s n).eval := by
  subst he
  rw [eval_sumFromE, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have := pcellE_ge 150 70 230 (t := t) (s := sp) (s + i - 20) (by omega) htL htU hsL hsU
  rwa [show 20 + (s + i - 20) = s + i by omega] at this


open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_c0 : NvExpr.checkLe 256 (sumFromE (pcrudeE 150) 0 10) 1 (10 ^ 11) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_c1 : NvExpr.checkLe 256 (sumFromE (pcrudeE 150) 10 10) 986 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e0 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 20 2) 2318 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e1 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 22 2) 7266 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e2 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 24 2) 21446 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e3 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 26 2) 58525 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e4 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 28 2) 144506 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e5 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 30 2) 315910 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e6 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 32 2) 600367 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e7 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 34 2) 978556 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e8 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 36 2) 1356092 (10 ^ 12) = true := by
  decide +kernel

open GwPaper.Nv in
set_option maxHeartbeats 4000000 in
private lemma pe_chk_e9 : NvExpr.checkLe 256 (sumFromE (pcellE 150 70 230) 38 2) 1590320 (10 ^ 12) = true := by
  decide +kernel


-- part 5: final assembly
open GwPaper.Nv in
private theorem pe2a_main :
    chPeChunk chYb (chCaq 2 2) (chSp 2) 0 40 ≤ 508 / 10 ^ 8 := by
  obtain ⟨-, -, hCa, -, -, hT⟩ := ch_num_enclose
  rw [abs_le] at hCa hT
  have htL : (ptLq : ℝ) ≤ chCaq 2 2 := by rw [ptLq_cast]; linarith [hT.1]
  have htU : chCaq 2 2 ≤ (ptUq : ℝ) := by rw [ptUq_cast]; linarith [hT.2]
  have hsq : chSp 2 = Real.sqrt (chCa 2 2 - chCaq 2 2 ^ 2) := rfl
  have ht2L : chCaq 2 2 ^ 2 ≤ (1930778 / 10 ^ 6) ^ 2 := by
    rw [ptLq_cast] at htL; rw [ptUq_cast] at htU; nlinarith
  have ht2U : (1930776 / 10 ^ 6 : ℝ) ^ 2 ≤ chCaq 2 2 ^ 2 := by
    rw [ptLq_cast] at htL; rw [ptUq_cast] at htU; nlinarith
  have hsL : (psLq : ℝ) ≤ chSp 2 := by
    rw [hsq, psLq_cast]
    have hle : ((127870102 / 10 ^ 8 : ℝ)) ^ 2 ≤ chCa 2 2 - chCaq 2 2 ^ 2 := by
      norm_num at ht2L ⊢; nlinarith [hCa.1]
    calc (127870102 / 10 ^ 8 : ℝ) = Real.sqrt ((127870102 / 10 ^ 8 : ℝ) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hle
  have hsU : chSp 2 ≤ (psUq : ℝ) := by
    rw [hsq, psUq_cast]
    apply Real.sqrt_le_iff.2
    refine ⟨by norm_num, ?_⟩
    norm_num at ht2U ⊢; nlinarith [hCa.2]
  have ht0 : chCaq 2 2 ≤ 0 := htU.trans (by simp only [ptUq]; norm_num)
  have hspos : 0 < chSp 2 := lt_of_lt_of_le (by simp only [psLq]; norm_num) hsL
  have g0 := pcrude_group 0 10 10 rfl (by norm_num) ht0 hspos
  have g1 := pcrude_group 10 20 10 rfl (by norm_num) ht0 hspos
  have e0 := pemg_group 20 22 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e1 := pemg_group 22 24 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e2 := pemg_group 24 26 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e3 := pemg_group 26 28 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e4 := pemg_group 28 30 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e5 := pemg_group 30 32 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e6 := pemg_group 32 34 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e7 := pemg_group 34 36 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e8 := pemg_group 36 38 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have e9 := pemg_group 38 40 2 rfl (by norm_num) (by norm_num) htL htU hsL hsU
  have c0 := nv_le (pe_chk_c0)
  have c1 := nv_le (pe_chk_c1)
  have d0 := nv_le (pe_chk_e0)
  have d1 := nv_le (pe_chk_e1)
  have d2 := nv_le (pe_chk_e2)
  have d3 := nv_le (pe_chk_e3)
  have d4 := nv_le (pe_chk_e4)
  have d5 := nv_le (pe_chk_e5)
  have d6 := nv_le (pe_chk_e6)
  have d7 := nv_le (pe_chk_e7)
  have d8 := nv_le (pe_chk_e8)
  have d9 := nv_le (pe_chk_e9)
  unfold chPeChunk
  rw [← Finset.sum_Ico_consecutive _ (show 0 ≤ 10 by norm_num) (show 10 ≤ 40 by norm_num),
    ← Finset.sum_Ico_consecutive _ (show 10 ≤ 20 by norm_num) (show 20 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 20 ≤ 22 by norm_num) (show 22 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 22 ≤ 24 by norm_num) (show 24 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 24 ≤ 26 by norm_num) (show 26 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 26 ≤ 28 by norm_num) (show 28 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 28 ≤ 30 by norm_num) (show 30 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 30 ≤ 32 by norm_num) (show 32 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 32 ≤ 34 by norm_num) (show 34 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 34 ≤ 36 by norm_num) (show 36 ≤ 40 by norm_num)]
  rw [← Finset.sum_Ico_consecutive _ (show 36 ≤ 38 by norm_num) (show 38 ≤ 40 by norm_num)]
  norm_num at c0 c1 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
  linarith


theorem ch_num_pe_2_0 :
    chPeChunk chYb (chCaq 2 2) (chSp 2) 0 40 ≤ 508 / 10 ^ 8 := by
  exact pe2a_main

end GwPaper.Cr

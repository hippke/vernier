-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwPaper.NvMain

/-!
# CkNumChi3 (numeric leaf): `ckPq b ≤ √(2/π) ∫_{b/20}^{(b+1)/20} ρ² e^{-ρ²/2} dρ`, `b < 120`

`ckPq b` is 99 % of the exact value (rounded down at 1e-9), so a relative error of 1 % is allowed.

## Plan
* On a subcell `[q₁, q₂]`: `∫ ρ² e^{-ρ²/2} ≥ e^{-q₂²/2} (q₂³ - q₁³)/3` (`intervalIntegral.integral_mono_on`,
  `Real.exp_le_exp`, `integral_pow`); relative error `≤ ρ h/2`; with 20 subcells per cell (`h = 1/400`) the error is
  `≤ 0.0075 < 0.01` for `ρ ≤ 6`. `√(2/π) ≥ 0.7978845` (`Real.pi_lt_d6`-type bound).
* Kernel check of the 2400 subcell values with rational lower bounds of `e^{-q²/2}` (pattern `GwQ5`/`CfTay`: Taylor lower
  bound with `exp(-x) = exp(-x/2^k)^{2^k}` and a soundness lemma), or `GwPaper.Nv*` interval evaluation.
* `ck_Pq_nonneg`: `decide`.
Expected 150-280 lines (two files if needed: checker + soundness).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-! ## Analytic lower bound on one subcell -/

/-- On `[q₁, q₂] ⊂ [0, ∞)`: `∫ ρ² e^{-ρ²/2} ≥ e^{-q₂²/2} (q₂³ - q₁³)/3`. -/
private lemma cknc_sub {q₁ q₂ : ℝ} (h0 : 0 ≤ q₁) (h : q₁ ≤ q₂) :
    Real.exp (-(q₂ ^ 2) / 2) * ((q₂ ^ 3 - q₁ ^ 3) / 3) ≤
      ∫ ρ in q₁..q₂, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by
  have hc : Continuous fun ρ : ℝ => ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by fun_prop
  have hint : ∫ ρ in q₁..q₂, ρ ^ 2 * Real.exp (-(q₂ ^ 2) / 2) =
      Real.exp (-(q₂ ^ 2) / 2) * ((q₂ ^ 3 - q₁ ^ 3) / 3) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    push_cast
    ring
  rw [← hint]
  have hc2 : Continuous fun ρ : ℝ => ρ ^ 2 * Real.exp (-(q₂ ^ 2) / 2) := by fun_prop
  refine intervalIntegral.integral_mono_on h (hc2.intervalIntegrable _ _) (hc.intervalIntegrable _ _) ?_
  intro x hx
  have hx0 : 0 ≤ x := le_trans h0 hx.1
  have : x ^ 2 ≤ q₂ ^ 2 := by nlinarith [hx.2]
  have hexp : Real.exp (-(q₂ ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left hexp (sq_nonneg x)

/-- Subdivision of the cell `b` into `n` equal subcells. -/
private lemma cknc_cell (b n : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range n,
      (Real.exp (-(((((b * n + j + 1 : ℕ) : ℝ) / (20 * n)) ^ 2)) / 2) *
        (((((b * n + j + 1 : ℕ) : ℝ) / (20 * n)) ^ 3 - (((b * n + j : ℕ) : ℝ) / (20 * n)) ^ 3) / 3)) ≤
      ∫ ρ in ((b : ℝ) / 20)..(((b : ℝ) + 1) / 20), ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : Continuous fun ρ : ℝ => ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by fun_prop
  set a : ℕ → ℝ := fun k => ((b * n + k : ℕ) : ℝ) / (20 * n) with ha
  have h0 : a 0 = (b : ℝ) / 20 := by
    simp only [ha]; push_cast; field_simp; ring
  have hn' : a n = ((b : ℝ) + 1) / 20 := by
    simp only [ha]; push_cast; field_simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (n := n)
    (f := fun ρ : ℝ => ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)) (fun k _ => hc.intervalIntegrable (a k) (a (k + 1)))
  rw [h0, hn'] at hsum
  rw [← hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq1 : 0 ≤ a j := by simp only [ha]; positivity
  have hq : a j ≤ a (j + 1) := by
    simp only [ha]; push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have := cknc_sub hq1 hq
  simpa [ha, add_assoc] using this

/-! ## The numeric checker -/

/-- Number of subcells of cell `b`. -/
def cknc_n (b : ℕ) : ℕ := b / 8 + 2

/-- The subcell endpoint `(b n + j) / (20 n)` as an expression. -/
def cknc_q (b n j : ℕ) : GwPaper.Nv.NvExpr := .rat ((b * n + j : ℕ) : ℤ) (20 * n)

/-- Subcell term `e^{-q₂²/2} (q₂³ - q₁³)/3`. -/
def cknc_term (b n j : ℕ) : GwPaper.Nv.NvExpr :=
  .mul (.exp (.neg (.div (.npow (cknc_q b n (j + 1)) 2) (.rat 2 1))))
    (.div (.sub (.npow (cknc_q b n (j + 1)) 3) (.npow (cknc_q b n j) 3)) (.rat 3 1))

/-- `√(2/π) Σ_j term j`. -/
def cknc_e (b : ℕ) : GwPaper.Nv.NvExpr :=
  .mul (.sqrt (.div (.rat 2 1) .pi)) (GwPaper.Nv.sumE (cknc_term b (cknc_n b)) (cknc_n b))

/-- Kernel check of cell `b`. -/
def cknc_chk (b : ℕ) : Bool :=
  GwPaper.Nv.NvExpr.checkGe 64 (cknc_e b) (ckPq b).num (ckPq b).den

private lemma cknc_chk_sound {b : ℕ} (h : cknc_chk b = true) :
    ((ckPq b : ℚ) : ℝ) ≤ (cknc_e b).eval := by
  have := GwPaper.Nv.nv_ge h
  rw [Rat.cast_def]
  exact this

private lemma cknc_eval (b : ℕ) : (cknc_e b).eval = Real.sqrt (2 / π) *
    ∑ j ∈ Finset.range (cknc_n b),
      (Real.exp (-(((((b * cknc_n b + j + 1 : ℕ) : ℝ) / (20 * (cknc_n b : ℝ))) ^ 2)) / 2) *
        (((((b * cknc_n b + j + 1 : ℕ) : ℝ) / (20 * (cknc_n b : ℝ))) ^ 3 -
          (((b * cknc_n b + j : ℕ) : ℝ) / (20 * (cknc_n b : ℝ))) ^ 3) / 3)) := by
  simp only [cknc_e, GwPaper.Nv.NvExpr.eval]
  rw [GwPaper.Nv.eval_sumE]
  congr 1
  · norm_num
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cknc_term, cknc_q, GwPaper.Nv.NvExpr.eval]
  push_cast
  ring_nf

private theorem cknc_blk0 : ∀ b < 10, cknc_chk (b + 0) = true := by decide +kernel

private theorem cknc_blk1 : ∀ b < 10, cknc_chk (b + 10) = true := by decide +kernel

private theorem cknc_blk2 : ∀ b < 10, cknc_chk (b + 20) = true := by decide +kernel

private theorem cknc_blk3 : ∀ b < 10, cknc_chk (b + 30) = true := by decide +kernel

private theorem cknc_blk4 : ∀ b < 10, cknc_chk (b + 40) = true := by decide +kernel

private theorem cknc_blk5 : ∀ b < 10, cknc_chk (b + 50) = true := by decide +kernel

private theorem cknc_blk6 : ∀ b < 10, cknc_chk (b + 60) = true := by decide +kernel

private theorem cknc_blk7 : ∀ b < 10, cknc_chk (b + 70) = true := by decide +kernel

private theorem cknc_blk8 : ∀ b < 10, cknc_chk (b + 80) = true := by decide +kernel

private theorem cknc_blk9 : ∀ b < 10, cknc_chk (b + 90) = true := by decide +kernel

private theorem cknc_blk10 : ∀ b < 10, cknc_chk (b + 100) = true := by decide +kernel

private theorem cknc_blk11 : ∀ b < 10, cknc_chk (b + 110) = true := by decide +kernel

private theorem cknc_all : ∀ b < 120, cknc_chk b = true := by
  intro b hb
  have hb' : b = b % 10 + 10 * (b / 10) := by omega
  have hk : b / 10 < 12 := by omega
  have hr : b % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize b % 10 = r at hb' hr
  generalize b / 10 = k at hb' hk
  subst hb'
  interval_cases k
  · exact cknc_blk0 r hr
  · simpa [add_comm] using cknc_blk1 r hr
  · simpa [add_comm] using cknc_blk2 r hr
  · simpa [add_comm] using cknc_blk3 r hr
  · simpa [add_comm] using cknc_blk4 r hr
  · simpa [add_comm] using cknc_blk5 r hr
  · simpa [add_comm] using cknc_blk6 r hr
  · simpa [add_comm] using cknc_blk7 r hr
  · simpa [add_comm] using cknc_blk8 r hr
  · simpa [add_comm] using cknc_blk9 r hr
  · simpa [add_comm] using cknc_blk10 r hr
  · simpa [add_comm] using cknc_blk11 r hr

private theorem cknc_pq_nonneg_lt : ∀ b < 120, 0 ≤ ckPq b := by decide +kernel

theorem ck_Pq_nonneg (b : ℕ) : 0 ≤ ckPq b := by
  by_cases hb : b < 120
  · exact cknc_pq_nonneg_lt b hb
  · have hlen : 120 ≤ ckPqTab.length := by decide +kernel
    have : ckPq b = 0 := by
      unfold ckPq
      exact List.getD_eq_default _ _ (by have : ckPqTab.length = 120 := by decide +kernel
                                         omega)
    rw [this]

theorem ck_num_chi3 : ∀ b < 120, ((ckPq b : ℚ) : ℝ) ≤
    Real.sqrt (2 / π) * ∫ ρ in ((ckRho b : ℚ) : ℝ)..((ckRho (b + 1) : ℚ) : ℝ), ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by
  intro b hb
  have h1 := cknc_chk_sound (cknc_all b hb)
  rw [cknc_eval] at h1
  have h2 := cknc_cell b (cknc_n b) (by unfold cknc_n; omega)
  have h3 : ((ckRho b : ℚ) : ℝ) = (b : ℝ) / 20 := by simp [ckRho]
  have h4 : ((ckRho (b + 1) : ℚ) : ℝ) = ((b : ℝ) + 1) / 20 := by simp [ckRho]
  rw [h3, h4]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

end GwPaper.Cr

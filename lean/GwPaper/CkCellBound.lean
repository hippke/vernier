-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkStepRule
import GwPaper.CkLevSpec
import GwPaper.CkNumPhi
import GwPaper.CkVarBd
import GwPaper.CkGaussLevel

/-!
# CkCellBound: the conditional detection probability on a cell is at least the cell level

For `(d₀, g)` in cell `(a, b)` with `ckLev a b ≠ 0`: the step is `s = τ û`, `û = ckDir g`; with `u = g/|g|`:
`ckMean s d₀ g = |d₀| Re γ̃(s) + |g| (Σ Re β_a û_a + Σ Re β_a (u - û)_a) ≥ r_a A + ρ_b (τ - τ³K4/6 - τδ) ≥ ckSup + y_k σ_up`,
`ckSig2 s ≤ σ_up² = τ⁴(K4/3 - 1/4)`; then `ck_gauss_level` with `L = L_k ≤ Φ(y_k)`. Source: U6 R' (v)-(vi) with the
direction net (the design notes of part Ci Sect. 5 item 3).

## Plan
1. `ckLev = 0`: `ENNReal.ofReal 0 = 0 ≤ _`.
2. Else `ck_lev_spec`; `τ > 0` forces `b ≥ 1`, so `|g| ≥ ρ_b > 0`, `g ≠ 0` (`ck_cellB_spec`); `τ ≤ ckTmax`, so `ckStepRule`
   takes the step branch (`if_pos`), `s = τ • ckDir g`.
3. Mean: `ck_gm_re_ge`, `ck_beta_dir_ge` with `u = ckDir g` (`ck_dir_unit`), `ck_beta_re_abs` with `w = u - û` and
   `ck_dir_close` (loss `τ δ`), `g = |g| u`; monotonicity in `r ≥ r_a`, `ρ ≥ ρ_b` because `A ≥ 0`, `B ≥ 0` (`ck_cellA_spec`,
   `ck_cellB_spec`, `Real.sqrt` of `twoF d₀`); `√xThr ≤ ckSup` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`, `norm_num`).
4. Variance: `ck_sig2_le` (`τ ≤ 9/20`, unit `û`), `ck_sig2_nonneg`.
5. `ck_gauss_level` with `y = y_k`, `v_up = σ_up²`, `L = L_k`, `ck_num_phi k`; casts `ℚ → ℝ` by `push_cast`.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_cell_bound {d0 : V4} {g : Fin 3 → ℝ} (h1 : 843 / 100 ≤ Real.sqrt (twoF d0)) (h2 : twoF d0 < xThr)
    (h3 : ckNorm3 g < 6) :
    ENNReal.ofReal ((ckLev (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) ≤
      gaussianReal (ckMean (ckStepRule d0 g) d0 g) (ckSig2 (ckStepRule d0 g)).toNNReal (Ici (Real.sqrt xThr)) := by
  set r : ℝ := Real.sqrt (twoF d0) with hr
  set ρ : ℝ := ckNorm3 g with hρ
  set a : ℕ := ckCellA r with ha
  set b : ℕ := ckCellB ρ with hb
  by_cases h0 : ckLev a b = 0
  · rw [h0]; simp
  obtain ⟨k, hk16, hLk, hτpos, hτmax, hBq, hdq, hlevq⟩ := ck_lev_spec h0
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : r ^ 2 < xThr := by
    have hpos : 0 < r := by linarith
    have : 0 ≤ twoF d0 := by
      by_contra hneg
      push Not at hneg
      have : r = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith
    rw [hr, Real.sq_sqrt this]; exact h2
  obtain ⟨-, hRa, -, -⟩ := ck_cellA_spec h1 hr2
  obtain ⟨-, hρb, -⟩ := ck_cellB_spec hρ0 h3
  -- positivity of ρ_b
  have hρbq : 0 < ckRho b := by
    by_contra h
    have h' : ckRho b = 0 := le_antisymm (not_lt.1 h) (by unfold ckRho; positivity)
    rw [ckTau, h'] at hτpos
    simp at hτpos
  have hρbr : 0 < ((ckRho b : ℚ) : ℝ) := by exact_mod_cast hρbq
  have hρpos : 0 < ρ := lt_of_lt_of_le hρbr hρb
  have hg : g ≠ 0 := by
    intro h
    have : ρ = 0 := by rw [hρ, h]; simp [ckNorm3]
    linarith
  -- the step
  have hstep : ckStepRule d0 g = ((ckTau a b : ℚ) : ℝ) • ckDir g := by
    unfold ckStepRule
    exact if_pos ⟨h1, h2, h3, hτmax⟩
  rw [hstep, hLk]
  set τ : ℝ := ((ckTau a b : ℚ) : ℝ) with hτ
  set u : Fin 3 → ℝ := ckDir g with hu_def
  have hu : ∑ i, u i ^ 2 = 1 := ck_dir_unit hg
  have hτ0 : 0 < τ := by rw [hτ]; exact_mod_cast hτpos
  have hτ9 : τ ≤ 9 / 20 := by
    have : τ ≤ ((ckTmax : ℚ) : ℝ) := by rw [hτ]; exact_mod_cast hτmax
    simpa [ckTmax] using this
  -- real versions of the rational facts
  have hBr : 0 ≤ τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ) := by rw [hτ]; exact_mod_cast hBq
  have hdr : 0 ≤ ((ckR a : ℚ) : ℝ) * (1 - τ ^ 2 / 2) +
      ((ckRho b : ℚ) : ℝ) * (τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ)) - (ckSup : ℝ) := by
    rw [hτ]; exact_mod_cast hdq
  have hlevr : (((ckY k : ℚ) : ℝ)) ^ 2 * (τ ^ 4 * ((ckK4 : ℝ) / 3 - 1 / 4)) ≤
      (((ckR a : ℚ) : ℝ) * (1 - τ ^ 2 / 2) +
      ((ckRho b : ℚ) : ℝ) * (τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ)) - (ckSup : ℝ)) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hlevq
    push_cast at h
    rw [hτ]; exact h
  -- mean bound
  have hA := ck_gm_re_ge hτ0.le hu
  have hS := ck_beta_dir_ge hτ0.le hu
  set w : Fin 3 → ℝ := fun i => g i / ρ - u i with hw
  have hwn : ckNorm3 w ≤ (ckDel : ℝ) := ck_dir_close hg
  have hW := ck_beta_re_abs hτ0.le hu w
  have hWd : |∑ i, (ckBeta (τ • u) i).re * w i| ≤ τ * (ckDel : ℝ) :=
    hW.trans (mul_le_mul_of_nonneg_left hwn hτ0.le)
  have hgsplit : ∑ i, (ckBeta (τ • u) i).re * g i =
      ρ * ∑ i, (ckBeta (τ • u) i).re * u i + ρ * ∑ i, (ckBeta (τ • u) i).re * w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw]
    field_simp
    ring
  have hWl := (abs_le.1 hWd).1
  have hτ2 : τ ^ 2 ≤ 81 / 400 := by nlinarith
  have hA0 : 0 ≤ 1 - τ ^ 2 / 2 := by nlinarith
  have hmean : ((ckR a : ℚ) : ℝ) * (1 - τ ^ 2 / 2) +
      ((ckRho b : ℚ) : ℝ) * (τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ)) ≤
      ckMean (τ • u) d0 g := by
    unfold ckMean
    rw [hgsplit]
    have e1 : ((ckR a : ℚ) : ℝ) * (1 - τ ^ 2 / 2) ≤ r * (ckGm (τ • u)).re :=
      mul_le_mul hRa hA hA0 (by linarith)
    have e2 : ((ckRho b : ℚ) : ℝ) * (τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ)) ≤
        ρ * (∑ i, (ckBeta (τ • u) i).re * u i) + ρ * ∑ i, (ckBeta (τ • u) i).re * w i := by
      have : ρ * (τ - τ ^ 3 * (ckK4 : ℝ) / 6 - τ * (ckDel : ℝ)) ≤
          ρ * (∑ i, (ckBeta (τ • u) i).re * u i) + ρ * ∑ i, (ckBeta (τ • u) i).re * w i := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hρ0
      refine le_trans ?_ this
      exact mul_le_mul hρb (le_refl _) hBr hρ0
    linarith
  -- the Gaussian estimate
  have hsup : Real.sqrt xThr ≤ (ckSup : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · unfold ckSup; push_cast; norm_num
    · unfold xThr ckSup; push_cast; norm_num
  set m := ckMean (τ • u) d0 g with hm
  have hmc : Real.sqrt xThr ≤ m := by linarith
  have hlev : (((ckY k : ℚ) : ℝ)) ^ 2 * (τ ^ 4 * ((ckK4 : ℝ) / 3 - 1 / 4)) ≤ (m - Real.sqrt xThr) ^ 2 := by
    refine hlevr.trans ?_
    exact pow_le_pow_left₀ hdr (by linarith) 2
  have hy0 : 0 ≤ (((ckY k : ℚ)) : ℝ) := by unfold ckY; positivity
  have hsig := ck_sig2_le hτ0.le hτ9 hu
  have hsig0 := ck_sig2_nonneg (τ • u)
  exact ck_gauss_level hsig0 hsig hy0 hmc hlev (ck_num_phi k (by omega))

end GwPaper.Cr

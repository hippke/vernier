-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtDefs

/-!
# Part Yt, package `YtBasic`: elementary facts about the Yt objects

Source: none beyond the definitions (`YtDefs.lean`).

Statements and plans (all short):
* `ytBumpC_eq_one` (checked to compile): `unfold ytBumpC; rw [ytBump.one_of_mem_closedBall]; · simp;
  · simp [Metric.mem_closedBall, ytBump]; norm_num at h ⊢; exact h`.
* `ytBumpC_eq_zero`: `ContDiffBump.zero_of_le_dist` (`rOut = 1/2`, `Real.dist_eq`).
* `norm_ytBumpC_le_one`: `Complex.norm_real`, `Real.norm_eq_abs`, `abs_of_nonneg ytBump.nonneg`, `ytBump.le_one`.
* `ytBumpS_apply`: `rfl` (or `HasCompactSupport.toSchwartzMap_toFun`).
* `ytW_integrable`, `ytW_continuous`: `SchwartzMap.integrable`, `SchwartzMap.continuous`.
* `ytMom_integrable`: `SchwartzMap.integrable_pow_mul volume ytW k` gives `Integrable (‖s‖^k * ‖ytW s‖)`;
  `Real.norm_eq_abs`.
* nonnegativity: `integral_nonneg` (pointwise `mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)`),
  then `positivity`; for `ytCT_nonneg` use `L ^ 3 ≥ 0` from `hL`.
* `mem_ytBox`: unfold, `Set.mem_prod`, `Set.mem_Icc`, `abs_le`; `tauto`/`constructor`.
* `measurableSet_ytBox`: `measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)`.
* `volume_ytBox`: `Measure.volume_eq_prod` (twice), `Measure.prod_prod`, `Real.volume_Icc`,
  `← ENNReal.ofReal_mul`, `ring_nf` (`(L - -L) = 2 L`, `(2L)^3 = 8 L^3`).
* `norm_ytPhase`: `Complex.norm_exp`, real part of `2π i x` is `0` (`Complex.mul_re`, `Complex.I_re`, ...),
  `Real.exp_zero`; or rewrite as `exp (↑(2π x) * I)` and use `Complex.norm_exp_ofReal_mul_I`.
* `continuous_ytPhase`: `fun_prop` after unfolding `ytPhase`, `dot3`, `cubicp`.
* `ytPhase_pair`: `dot3 lam (a - b) = dot3 lam a - dot3 lam b` (unfold `dot3`, `Prod.fst_sub`, `Prod.snd_sub`, ring),
  `Complex.exp_sub`, `← Complex.exp_conj`, `map_mul`, `Complex.conj_I`, `Complex.conj_ofReal`, then `ring_nf`
  (compare `chirp_pair`/`conj_exp_two_pi_I` in `Footprint/Discrete.lean`, which are private: copy the proof).
* `ytFrob_nonneg`, `ytDelta_nonneg`: `positivity`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem ytBumpC_eq_one {ξ : ℝ} (h : |ξ| ≤ 1 / 4) : ytBumpC ξ = 1 := by
  unfold ytBumpC
  rw [ytBump.one_of_mem_closedBall]
  · simp
  · simp only [Metric.mem_closedBall, ytBump, dist_zero_right, Real.norm_eq_abs]
    simpa using h

theorem ytBumpC_eq_zero {ξ : ℝ} (h : 1 / 2 ≤ |ξ|) : ytBumpC ξ = 0 := by
  unfold ytBumpC
  have hd : (1 / 2 : ℝ) ≤ dist ξ 0 := by simpa [Real.dist_eq] using h
  have h0 : ytBump ξ = 0 := ytBump.zero_of_le_dist (by simpa [ytBump] using hd)
  simp [h0]

theorem norm_ytBumpC_le_one (ξ : ℝ) : ‖ytBumpC ξ‖ ≤ 1 := by
  unfold ytBumpC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ytBump.nonneg]
  exact ytBump.le_one

theorem ytBumpS_apply (ξ : ℝ) : ytBumpS ξ = ytBumpC ξ := by
  rfl

theorem ytW_integrable : Integrable (fun s : ℝ => ytW s) := by
  exact ytW.integrable

theorem ytW_continuous : Continuous (fun s : ℝ => ytW s) := by
  exact ytW.continuous

theorem ytMom_integrable (k : ℕ) : Integrable (fun s : ℝ => |s| ^ k * ‖ytW s‖) := by
  simpa [Real.norm_eq_abs] using SchwartzMap.integrable_pow_mul volume ytW k

theorem ytMom_nonneg (k : ℕ) : 0 ≤ ytMom k := by
  unfold ytMom
  apply integral_nonneg
  intro s
  exact mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)

theorem ytDelta0_nonneg : 0 ≤ ytDelta0 := by
  unfold ytDelta0
  have h2 := ytMom_nonneg 2
  have h3 := ytMom_nonneg 3
  exact div_nonneg (mul_nonneg Real.pi_pos.le (add_nonneg h2 h3)) (by norm_num)

theorem ytE0_nonneg : 0 ≤ ytE0 := by
  unfold ytE0
  exact add_nonneg (mul_nonneg (by norm_num) ytDelta0_nonneg) (sq_nonneg _)

theorem ytCT_nonneg {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ ytCT M L := by
  unfold ytCT
  refine mul_nonneg (mul_nonneg (by norm_num) hM) (add_nonneg (by positivity) ?_)
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL 3)) (pow_nonneg ytE0_nonneg 6)

theorem ytDelta_nonneg {L T B : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    0 ≤ ytDelta L T B := by
  unfold ytDelta
  have h2 := ytMom_nonneg 2
  have h3 := ytMom_nonneg 3
  refine mul_nonneg (mul_nonneg (by positivity) hL) (add_nonneg ?_ ?_)
  · exact div_nonneg (mul_nonneg (by linarith) h2) (by positivity)
  · exact div_nonneg h3 (pow_nonneg hB 3)

theorem ytFrob_nonneg {n : ℕ} (Kc : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ ytFrob Kc := by
  unfold ytFrob
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by positivity

theorem mem_ytBox {L : ℝ} {lam : ℝ × ℝ × ℝ} :
    lam ∈ ytBox L ↔ |lam.1| ≤ L ∧ |lam.2.1| ≤ L ∧ |lam.2.2| ≤ L := by
  simp only [ytBox, Set.mem_prod, Set.mem_Icc, abs_le]

theorem measurableSet_ytBox (L : ℝ) : MeasurableSet (ytBox L) := by
  unfold ytBox
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_ytBox {L : ℝ} (hL : 0 ≤ L) :
    volume (ytBox L) = ENNReal.ofReal (8 * L ^ 3) := by
  have hL2 : (0 : ℝ) ≤ L - -L := by linarith
  unfold ytBox
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc]
  rw [← ENNReal.ofReal_mul hL2, ← ENNReal.ofReal_mul hL2]
  congr 1
  ring

theorem norm_ytPhase (lam : ℝ × ℝ × ℝ) (t : ℝ) : ‖ytPhase lam t‖ = 1 := by
  unfold ytPhase
  rw [show (2 * Real.pi * Complex.I * (dot3 lam (cubicp t) : ℂ))
      = ((2 * Real.pi * dot3 lam (cubicp t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_ytPhase (lam : ℝ × ℝ × ℝ) : Continuous (ytPhase lam) := by
  unfold ytPhase dot3 cubicp
  fun_prop

/-- The pair phase factorises: `e(λ·(p(t) - p(u))) = e(λ·p(t)) · conj e(λ·p(u))`. -/
theorem ytPhase_pair (lam : ℝ × ℝ × ℝ) (t u : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp t - cubicp u) : ℂ)) =
      ytPhase lam t * (starRingEnd ℂ) (ytPhase lam u) := by
  unfold ytPhase
  have hd : dot3 lam (cubicp t - cubicp u) = dot3 lam (cubicp t) - dot3 lam (cubicp u) := by
    unfold dot3 cubicp
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hd, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

end GwExponent.Algebra

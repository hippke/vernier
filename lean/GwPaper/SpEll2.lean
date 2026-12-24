-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SbBesDeriv
import GwPaper.ScEllDeriv

/-!
# SpEll2

`ell2` as `sbBesF 0`, its derivative `spEll2D`, monotonicity and convexity facts.
Plan: `sp_ell2_eq` by `unfold ell2 sbBesF; congr; funext; simp [sq]` (`(k+0)! = k!`). Derivative: chain rule with
`SbBesDeriv.sbBesF_hasDerivAt 0` at `λu/4` (as `ScEllDeriv.sc_hasDerivAt_ell`). Nonnegativity: `sbBesF_nonneg`.
Monotonicity on `[0,∞)`: `spEll2D` is `e^{-λ/2}(λ/4) sbBesF 1 (λu/4)`, `sbBesF_mono`; `ell2` monotone from `deriv ≥ 0`
(`monotoneOn_of_deriv_nonneg` on `Ici 0`, convex).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_ell2_eq (lam u : ℝ) : ell2 lam u = Real.exp (-lam / 2) * sbBesF 0 (lam * u / 4) := by
  unfold ell2 sbBesF
  congr 1
  congr 1
  funext k
  simp [sq]

theorem sp_hasDerivAt_ell2 (lam u : ℝ) : HasDerivAt (ell2 lam) (spEll2D lam u) u := by
  have hfun : ell2 lam = fun v => Real.exp (-lam / 2) * sbBesF 0 (lam * v / 4) :=
    funext (fun v => sp_ell2_eq lam v)
  have h1 : HasDerivAt (fun z : ℝ => lam * z / 4) (lam / 4) u :=
    (((hasDerivAt_id' u).const_mul lam).div_const 4).congr_deriv (by ring)
  have h2 := ((sbBesF_hasDerivAt 0 (lam * u / 4)).comp u h1).const_mul (Real.exp (-lam / 2))
  rw [hfun]
  refine HasDerivAt.congr_deriv h2 ?_
  unfold spEll2D
  simp only [zero_add]
  ring

theorem sp_deriv_ell2 (lam u : ℝ) : deriv (ell2 lam) u = spEll2D lam u := by
  exact (sp_hasDerivAt_ell2 lam u).deriv

theorem sp_continuous_ell2 (lam : ℝ) : Continuous (ell2 lam) := by
  exact continuous_iff_continuousAt.2 fun u => (sp_hasDerivAt_ell2 lam u).continuousAt

theorem sp_continuous_ell2D (lam : ℝ) : Continuous (spEll2D lam) := by
  have hc : Continuous (fun z : ℝ => lam * z / 4) :=
    (continuous_const.mul continuous_id).div_const 4
  have h : Continuous (fun z : ℝ => Real.exp (-lam / 2) * (lam / 4) * sbBesF 1 (lam * z / 4)) :=
    (continuous_const.mul continuous_const).mul ((sbBesF_continuous 1).comp hc)
  exact h

theorem sp_ell2_zero (lam : ℝ) : ell2 lam 0 = Real.exp (-lam / 2) := by
  rw [sp_ell2_eq]
  simp [sbBesF_zero]

theorem sp_ell2D_nonneg {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) : 0 ≤ spEll2D lam u := by
  unfold spEll2D
  have h4 : 0 ≤ lam / 4 := div_nonneg hlam (by norm_num)
  have hz : 0 ≤ lam * u / 4 := div_nonneg (mul_nonneg hlam hu) (by norm_num)
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) h4) (sbBesF_nonneg 1 hz)

theorem sp_ell2D_monoOn {lam : ℝ} (hlam : 0 ≤ lam) : MonotoneOn (spEll2D lam) (Ici 0) := by
  intro u hu v hv huv
  have hu' : (0 : ℝ) ≤ u := hu
  have hv' : (0 : ℝ) ≤ v := hv
  have hz : 0 ≤ lam * u / 4 := div_nonneg (mul_nonneg hlam hu') (by norm_num)
  have hzw : lam * u / 4 ≤ lam * v / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv hlam) (by norm_num)
  have hpre : 0 ≤ Real.exp (-lam / 2) * (lam / 4) :=
    mul_nonneg (Real.exp_nonneg _) (div_nonneg hlam (by norm_num))
  unfold spEll2D
  exact mul_le_mul_of_nonneg_left (sbBesF_mono 1 hz hzw) hpre

theorem sp_ell2_monoOn {lam : ℝ} (hlam : 0 ≤ lam) : MonotoneOn (ell2 lam) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact (sp_continuous_ell2 lam).continuousOn
  · exact fun x _ => ((sp_hasDerivAt_ell2 lam x).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [sp_deriv_ell2]
    exact sp_ell2D_nonneg hlam (le_of_lt (Set.mem_Ioi.mp hx))

theorem sp_ell2_pos (lam u : ℝ) (hlam : 0 ≤ lam) (hu : 0 ≤ u) : 0 < ell2 lam u := by
  rw [sp_ell2_eq]
  have hz : 0 ≤ lam * u / 4 := div_nonneg (mul_nonneg hlam hu) (by norm_num)
  have hb : (0 : ℝ) < 1 / ((Nat.factorial 0 : ℕ) : ℝ) := by norm_num
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hb (sbBesF_ge 0 hz))

end GwPaper.Sp

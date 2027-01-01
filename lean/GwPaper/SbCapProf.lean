-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbEllConvex
import GwPaper.SbObs

/-!
# SbCapProf: the cap profile `capProf` lies below `ell` and above `e^{-λ/2}`; bounds on `capProfD`

For `λ ≥ 0`, `t > 0`, `0 ≤ s ≤ sTan λ t`, `y ≥ 0`: `e^{-λ/2} ≤ capProf λ t s y ≤ ell λ y`, linear growth bound,
`0 ≤ capProfD ≤ sbCapM` on `y > 0`; the degenerate profile `capProf λ 0 0 = e^{-λ/2}` on `y > 0`.

Source: the U4 smooth-cap notes, sect. 3 (feasibility: `Λ₄(y) - Λ₄(t) ≥ Λ₄'(t)(y-t)` and
`H(y) - Λ₄(t) ≤ s(y-t)(t+2)/(2t²)`, hence `H ≤ Λ₄` for `0 ≤ s ≤ s_tan`).

## Proof plan
* `sbCapProf_le_ell`: `unfold capProf; split_ifs with h`; inside `le_rfl`; outside (`t < y`):
  `s * obsF t y ≤ s * ((y-t)(t+2)/(2t²))` (`mul_le_mul_of_nonneg_left (sbObsF_le ht h.le) hs`)
  `≤ sTan λ t * ((y-t)(t+2)/(2t²))` (`mul_le_mul_of_nonneg_right hst`, the factor is `≥ 0`)
  `= sbEll1 λ t * (y - t)` (`sTan`, `sbEll_deriv`, `field_simp; ring`, `t + 2 ≠ 0`, `t ≠ 0`)
  `≤ ell λ y - ell λ t` (`sbEll_tangent hlam ht.le h.le`).
* `sbCapProf_ge`: inside `sbEll_ge hlam hy`; outside `sbEll_ge hlam ht.le` plus `s * obsF ≥ 0`
  (`sbObsF_nonneg ht h.le`).
* `sbCapProf_le_lin`: inside `ell λ y ≤ ell λ t` (`sbEll_monoOn hlam`) and the linear term `≥ 0`; outside
  `sbObsF_le` and `y - t ≤ y`.
* `sbCapProf_zero`: `unfold capProf; rw [if_neg (not_le.2 hy)]`; `s = 0`: `zero_mul, add_zero, sbEll_zero`.
* `sbCapProfD_nonneg`, `sbCapProfD_le_M`: `unfold capProfD; split_ifs`; inside `sbEll_deriv`, `sbEll1_nonneg`,
  `sbEll1_mono` (`y ≤ t`) and `s (t+2)/(2t²) ≥ 0`; outside `(y+2)/(2y²) ≤ (t+2)/(2t²)` for `t ≤ y`
  (`div_le_div_iff₀`, `nlinarith`), times `s ≥ 0`; `sbEll1_nonneg hlam ht.le`.
* `sbCapM_nonneg`: `add_nonneg (sbEll1_nonneg hlam ht.le) (by positivity)`.
* measurability: `Measurable.ite measurableSet_Iic`-style (`measurableSet_le measurable_id measurable_const`)
  with `(sbEll_continuous lam).measurable`, `measurable_const.add (measurable_const.mul (obsF measurable:
  by unfold obsF; fun_prop/measurability))`; for `capProfD` use `measurable_deriv (ell lam)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapProf_le_ell {lam t s y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s)
    (hst : s ≤ sTan lam t) (hy : 0 ≤ y) : capProf lam t s y ≤ ell lam y := by
  unfold capProf
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have hyt : t ≤ y := h.le
    have hobs : s * obsF t y ≤ s * ((y - t) * (t + 2) / (2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left (sbObsF_le ht hyt) hs
    have hfac : 0 ≤ (y - t) * (t + 2) / (2 * t ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hst' : s * ((y - t) * (t + 2) / (2 * t ^ 2))
        ≤ sTan lam t * ((y - t) * (t + 2) / (2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_right hst hfac
    have ht2 : (t + 2) ≠ 0 := (by linarith : (0 : ℝ) < t + 2).ne'
    have ht0 : t ≠ 0 := ht.ne'
    have hT : sTan lam t * ((y - t) * (t + 2) / (2 * t ^ 2)) = sbEll1 lam t * (y - t) := by
      unfold sTan
      rw [sbEll_deriv]
      field_simp
    have htan := sbEll_tangent hlam ht.le hyt
    linarith

theorem sbCapProf_ge {lam t s y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    Real.exp (-lam / 2) ≤ capProf lam t s y := by
  unfold capProf
  split_ifs with h
  · exact sbEll_ge hlam hy
  · have h1 := sbEll_ge hlam ht.le
    have h2 : 0 ≤ s * obsF t y := mul_nonneg hs (sbObsF_nonneg ht (not_le.mp h).le)
    linarith

theorem sbCapProf_le_lin {lam t s y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    capProf lam t s y ≤ ell lam t + s * (t + 2) / (2 * t ^ 2) * y := by
  unfold capProf
  have hK : 0 ≤ s * (t + 2) / (2 * t ^ 2) :=
    div_nonneg (mul_nonneg hs (by linarith)) (by positivity)
  split_ifs with h
  · have hmono := sbEll_monoOn hlam (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr ht.le) h
    have hlin : 0 ≤ s * (t + 2) / (2 * t ^ 2) * y := mul_nonneg hK hy
    linarith
  · push_neg at h
    have hyt : t ≤ y := h.le
    have hobs : s * obsF t y ≤ s * ((y - t) * (t + 2) / (2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left (sbObsF_le ht hyt) hs
    have h3 : s * ((y - t) * (t + 2) / (2 * t ^ 2)) = s * (t + 2) / (2 * t ^ 2) * (y - t) := by
      ring
    have h4 : s * (t + 2) / (2 * t ^ 2) * (y - t) ≤ s * (t + 2) / (2 * t ^ 2) * y :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    linarith

theorem sbCapProf_zero (lam : ℝ) {y : ℝ} (hy : 0 < y) : capProf lam 0 0 y = Real.exp (-lam / 2) := by
  unfold capProf
  rw [if_neg (not_le.2 hy), zero_mul, add_zero, sbEll_zero]

theorem sbCapProfD_nonneg {lam t s y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 < y) :
    0 ≤ capProfD lam t s y := by
  unfold capProfD
  split_ifs with h
  · rw [sbEll_deriv]
    exact sbEll1_nonneg hlam hy.le
  · exact div_nonneg (mul_nonneg hs (by linarith)) (by positivity)

theorem sbCapProfD_le_M {lam t s y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 < y) :
    capProfD lam t s y ≤ sbCapM lam t s := by
  unfold capProfD sbCapM
  have hK : 0 ≤ s * (t + 2) / (2 * t ^ 2) :=
    div_nonneg (mul_nonneg hs (by linarith)) (by positivity)
  have hE1 : 0 ≤ sbEll1 lam t := sbEll1_nonneg hlam ht.le
  split_ifs with h
  · rw [sbEll_deriv]
    have hmono := sbEll1_mono hlam hy.le h
    linarith
  · push_neg at h
    have hyt : t ≤ y := h.le
    have hg : (y + 2) / (2 * y ^ 2) ≤ (t + 2) / (2 * t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hyt) ht.le) hy.le,
        mul_nonneg (sub_nonneg.2 hyt) (by linarith : (0 : ℝ) ≤ y + t)]
    have hm := mul_le_mul_of_nonneg_left hg hs
    have e1 : s * (y + 2) / (2 * y ^ 2) = s * ((y + 2) / (2 * y ^ 2)) := by ring
    have e2 : s * (t + 2) / (2 * t ^ 2) = s * ((t + 2) / (2 * t ^ 2)) := by ring
    rw [e1]
    linarith

theorem sbCapM_nonneg {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) : 0 ≤ sbCapM lam t s := by
  unfold sbCapM
  exact add_nonneg (sbEll1_nonneg hlam ht.le) (div_nonneg (mul_nonneg hs (by linarith)) (by positivity))

theorem sbCapProf_measurable (lam t s : ℝ) : Measurable (capProf lam t s) := by
  show Measurable (fun y : ℝ => if y ≤ t then ell lam y else ell lam t + s * obsF t y)
  have hobs : Measurable (obsF t) := by
    show Measurable (fun y : ℝ => Real.log (y / t) / 2 + 1 / t - 1 / y)
    fun_prop
  exact Measurable.ite (measurableSet_Iic) (sbEll_continuous lam).measurable
    (measurable_const.add (measurable_const.mul hobs))

theorem sbCapProfD_measurable (lam t s : ℝ) : Measurable (capProfD lam t s) := by
  show Measurable (fun y : ℝ => if y ≤ t then deriv (ell lam) y else s * (y + 2) / (2 * y ^ 2))
  simp only [sbEll_deriv]
  exact Measurable.ite (measurableSet_Iic) (sbEll1_continuous lam).measurable (by fun_prop)

end GwPaper.Sg

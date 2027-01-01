-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdSqNorm: `‖cdG y‖² = ¼ ∫∫ cos(φ(s) - φ(t))` (package; the U6 overlap-integral notes, Lemma C1)

Mathematics: `‖z‖² = z · conj z`; `cdG y = ½ ∫ e^{iφ(s)} ds`, so
`‖cdG y‖² = ¼ ∫∫ e^{i(φ(s) - φ(t))} ds dt`, which is real; its real part is `¼ ∫∫ cos(φ(s) - φ(t))`.

Plan.
1. `Complex.sq_norm` / `Complex.normSq_eq_conj_mul_self`; `integral_conj` (`intervalIntegral` version via
   `intervalIntegral.integral_of_le` and `integral_conj`); product of two interval integrals as an iterated integral
   (`intervalIntegral.integral_mul_const`, `intervalIntegral.integral_const_mul`).
2. `Complex.exp_add`, `Complex.exp_conj`, `conj (I * ↑x) = -(I * ↑x)`.
3. Take real parts: `Complex.re` commutes with interval integrals of continuous functions
   (`intervalIntegral.integral_re`/`reCLM.intervalIntegral_comp_comm`), `Complex.exp_ofReal_mul_I_re`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_normSq_G (y : Θ) :
    ‖cdG y‖ ^ 2 = (1 / 4) * ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t) := by
  set f : ℝ → ℂ := fun s => Complex.exp (Complex.I * (cdPhi y s : ℂ)) with hf
  have hcont : Continuous f := by
    have : Continuous (cdPhi y) := by unfold cdPhi; fun_prop
    rw [hf]; fun_prop
  set A : ℂ := ∫ s in (-1 : ℝ)..1, f s with hA
  have hG : cdG y = (1 / 2 : ℂ) * A := rfl
  have hconjA : (starRingEnd ℂ) A = ∫ t in (-1 : ℝ)..1, (starRingEnd ℂ) (f t) := by
    rw [hA, intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    exact integral_conj.symm
  have hsq : ‖cdG y‖ ^ 2 = (1 / 4) * (A * (starRingEnd ℂ) A).re := by
    rw [hG, Complex.sq_norm, Complex.mul_conj, Complex.ofReal_re, map_mul]
    norm_num [Complex.normSq_apply]
  have hAc : ∀ t, A * (starRingEnd ℂ) (f t) = ∫ s in (-1 : ℝ)..1, f s * (starRingEnd ℂ) (f t) := by
    intro t; rw [hA, intervalIntegral.integral_mul_const]
  have hAcont : Continuous fun t => A * (starRingEnd ℂ) (f t) := by
    have := hcont.star
    exact continuous_const.mul (Complex.continuous_conj.comp hcont)
  have h1 : A * (starRingEnd ℂ) A = ∫ t in (-1 : ℝ)..1, A * (starRingEnd ℂ) (f t) := by
    rw [hconjA, intervalIntegral.integral_const_mul]
  have h2 : (A * (starRingEnd ℂ) A).re = ∫ t in (-1 : ℝ)..1, (A * (starRingEnd ℂ) (f t)).re := by
    rw [h1]
    exact (intervalIntegral.intervalIntegral_re (hAcont.intervalIntegrable _ _)).symm
  have h3 : ∀ s t, (f s * (starRingEnd ℂ) (f t)).re = Real.cos (cdPhi y s - cdPhi y t) := by
    intro s t
    rw [hf]
    simp only
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : Complex.I * (cdPhi y s : ℂ) + (starRingEnd ℂ) (Complex.I * (cdPhi y t : ℂ)) = ((cdPhi y s - cdPhi y t : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have h4 : ∀ t, (A * (starRingEnd ℂ) (f t)).re = ∫ s in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t) := by
    intro t
    rw [hAc]
    have hi : IntervalIntegrable (fun s => f s * (starRingEnd ℂ) (f t)) volume (-1) 1 :=
      (hcont.mul continuous_const).intervalIntegrable _ _
    have := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    simp_rw [h3]
  rw [hsq, h2]
  congr 1
  simp_rw [h4]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [← neg_sub, Real.cos_neg]

end GwPaper.Cr

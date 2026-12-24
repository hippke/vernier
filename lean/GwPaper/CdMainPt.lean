-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdCosT4
import GwPaper.CdSqNorm
import GwPaper.CdMoments
import GwPaper.CdQuartic

/-!
# CdMainPt: pointwise main-lobe bound `‖cdG y‖² ≤ cdP (cdV y)` for every `y` (package)

Mathematics: `‖G‖² = ¼∫∫ cos u ≤ ¼∫∫ (1 - u²/2 + u⁴/24) = 1 - cdV + (2 cdM4 + 6 cdV²)/24
= 1 - cdV + cdV²/4 + cdM4/12 ≤ 1 - cdV + (1/4 + 14/25) cdV² = cdP (cdV y)` (`14/25 = (168/25)/12`, `1/4 + 14/25 = 81/100`).

Plan. `cd_normSq_G`; `intervalIntegral.integral_mono_on` twice with `cd_cos_le_T4` (integrability: continuous
integrands on compact intervals, `Continuous.intervalIntegrable`, parametric continuity of the inner integral);
split the integral of the polynomial by `intervalIntegral.integral_add`/`integral_sub`/`integral_const`
(`∫∫ 1 = 4`), insert `cd_mom2`, `cd_mom4`; then `cd_M4_le` and `nlinarith`/`linarith` with `cdP`, `cdQ` unfolded.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cdmp_cont_param (F : ℝ → ℝ → ℝ) (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, F s t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _

theorem cd_normSq_le (y : Θ) : ‖cdG y‖ ^ 2 ≤ cdP (cdV y) := by
  have hphi : Continuous (cdPhi y) := by unfold cdPhi; fun_prop
  have hcos : ∀ s t : ℝ, Real.cos (cdPhi y s - cdPhi y t) ≤
      1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24 :=
    fun s t => cd_cos_le_T4 _
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (cdPhi y s - cdPhi y t)) :=
    fun s => by fun_prop
  have hT4C : ∀ s : ℝ, Continuous (fun t : ℝ =>
      1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24) :=
    fun s => by fun_prop
  have hcosS : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t)) :=
    cdmp_cont_param (fun s t => Real.cos (cdPhi y s - cdPhi y t)) (by fun_prop)
  have hT4S : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1,
      (1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24)) :=
    cdmp_cont_param (fun s t => 1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24)
      (by fun_prop)
  have hmono : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t) ≤
      ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
        (1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24) :=
    intervalIntegral.integral_mono_on (by norm_num) (hcosS.intervalIntegrable _ _)
      (hT4S.intervalIntegrable _ _)
      (fun s _ => intervalIntegral.integral_mono_on (by norm_num) ((hcosC s).intervalIntegrable _ _)
        ((hT4C s).intervalIntegrable _ _) (fun t _ => hcos s t))
  -- expansion of the polynomial majorant
  have hB1 : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 2) :=
    cdmp_cont_param (fun s t => (cdPhi y s - cdPhi y t) ^ 2) (by fun_prop)
  have hB2 : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 4) :=
    cdmp_cont_param (fun s t => (cdPhi y s - cdPhi y t) ^ 4) (by fun_prop)
  have hin : ∀ s : ℝ, ∫ t in (-1 : ℝ)..1,
      (1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24) =
      2 + (-(1 / 2)) * (∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 2) +
        (1 / 24) * (∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 4) := by
    intro s
    have e : ∀ t : ℝ, (1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24) =
        1 + (-(1 / 2)) * (cdPhi y s - cdPhi y t) ^ 2 + (1 / 24) * (cdPhi y s - cdPhi y t) ^ 4 := by
      intro t; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add ?_ ?_, intervalIntegral.integral_add ?_ ?_,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    · norm_num
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have hexp : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
      (1 - (cdPhi y s - cdPhi y t) ^ 2 / 2 + (cdPhi y s - cdPhi y t) ^ 4 / 24) =
      4 + (-(1 / 2)) * (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 2) +
        (1 / 24) * (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 4) := by
    simp_rw [hin]
    rw [intervalIntegral.integral_add ?_ ?_, intervalIntegral.integral_add ?_ ?_,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    · norm_num
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have m2 := cd_mom2 y
  have m4 := cd_mom4 y
  have hM := cd_M4_le y
  rw [cd_normSq_G y]
  unfold cdP cdQ
  rw [hexp] at hmono
  linarith

end GwPaper.Cr

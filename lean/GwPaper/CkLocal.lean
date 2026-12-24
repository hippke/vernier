-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkGamW
import GwPaper.CkStepRule
import GwPaper.CiSupTest
import GwPaper.CiGam
import GwPaper.CaMain

/-!
# CkLocal: detection at the step implies rejection by the supremum test

For a source at `θ₀ ∈ ckKin` and the shifted field `X'(θ) = X(θ + θ₀)`: if `2F` of the data at `θ₀` or at
`θ₀ + ckStep σ` (with `|σ| ≤ 0.45`) reaches `x`, the supremum test rejects. The data at `θ₀ + Δ` are
`X'(Δ) + Rcov(γ(-Δ)) A`; rotating by `ckRot Δ` leaves 2F unchanged and turns them into `ckXt X' s + Rcov(ckGm s) A`
(`ck_rot_gam`).

## Plan
* `ck_kin_mem`: `θ₀ + ckStep 0 = θ₀` (`ckStep 0 = 0`: `simp [ckStep]`), `ckNorm3 0 = 0 ≤ 9/20`.
* `ck_data_step`: `sigMean θ₀ A (θ₀ + Δ) = Rcov (gam (-Δ)) A` (`θ₀ - (θ₀ + Δ) = -Δ`), `ckXt` and `Matrix.mulVec_add`,
  `Matrix.mulVec_mulVec`, `ck_rot_gam`, `ck_twoF_rot`; `X' (ckStep s) = X (ckStep s + θ₀)`, `add_comm`.
* `ck_reject`: `ci_supTest_eq_one` with `f θ = twoF (X θ ω + sigMean θ₀ A θ)` continuous (as in `CiPowerMap`), at the point
  `θ₀` (case 1, `ci_sigMean_self`) or `θ₀ + ckStep σ ∈ Kbox` (case 2, `ckKin`, `ck_stepRule_norm`, `ck_data_step`).
Expected 80-150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ck_kin_mem {θ₀ : Θ} (h0 : θ₀ ∈ ckKin) : θ₀ ∈ Kbox := by
  have h := h0 0 (by simp [ckNorm3]; norm_num)
  have h1 : ckStep (0 : Fin 3 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [ckStep]
  simpa [h1] using h

theorem ck_data_step (θ₀ : Θ) (A : V4) (s : Fin 3 → ℝ) (ω : Ω) :
    twoF (X (θ₀ + ckStep s) ω + sigMean θ₀ A (θ₀ + ckStep s)) =
      twoF (ckXt (fun θ => X (θ + θ₀)) s ω + (Rcov (ckGm s)).mulVec A) := by
  have h1 : (Rcov (ckGm s)).mulVec A =
      (ckRot (ckStep s)).mulVec ((Rcov (gam (-(ckStep s)))).mulVec A) := by
    rw [← ck_rot_gam, Matrix.mulVec_mulVec]
  have h2 : ckXt (fun θ => X (θ + θ₀)) s ω + (Rcov (ckGm s)).mulVec A =
      (ckRot (ckStep s)).mulVec (X (θ₀ + ckStep s) ω + sigMean θ₀ A (θ₀ + ckStep s)) := by
    unfold ckXt sigMean
    have h3 : θ₀ - (θ₀ + ckStep s) = -(ckStep s) := by abel
    rw [Matrix.mulVec_add, h3, h1]
    simp only [add_comm (ckStep s) θ₀]
  rw [h2, ck_twoF_rot]

theorem ck_reject (hX : IsMIQField P X) {θ₀ : Θ} (h0 : θ₀ ∈ ckKin) (A : V4) (ω : Ω)
    (h : xThr ≤ twoF (X θ₀ ω + A) ∨
      (twoF (X θ₀ ω + A) < xThr ∧
        xThr ≤ twoF (ckXt (fun θ => X (θ + θ₀))
            (ckStepRule (X θ₀ ω + A) (ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω))) ω +
          (Rcov (ckGm (ckStepRule (X θ₀ ω + A) (ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω))))).mulVec A))) :
    supTest xThr (obs1 X θ₀ A ω) = 1 := by
  have hf : Continuous fun θ => twoF (X θ ω + sigMean θ₀ A θ) :=
    (show Continuous twoF by unfold twoF; fun_prop).comp ((hX.smooth ω).continuous.add (ci_sigMean_continuous θ₀ A))
  have hK := ck_kin_mem h0
  unfold obs1
  rcases h with h | ⟨_, h⟩
  · refine ci_supTest_eq_one hf hK ?_
    simpa [ci_sigMean_self] using h
  · have hmem : θ₀ + ckStep (ckStepRule (X θ₀ ω + A)
        (ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω))) ∈ Kbox :=
      h0 _ (ck_stepRule_norm _ _)
    refine ci_supTest_eq_one hf hmem ?_
    show xThr ≤ twoF _
    rw [ck_data_step]
    exact h

end GwPaper.Cr

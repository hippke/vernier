-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmPhase

/-!
# PmAmp: Eqs. (amp) and (local), amplitude factorisation

Source: paper Sect. 3.1. On the interval of midpoint `c` and length `ℓ`,
`Z_I(λ) = ∫_I x(t) e^{-iφ_λ(t)} dt = e^{-iφ_λ(c)} z_I(λ_c)`, with `z_I(μ) = ∫_{-ℓ/2}^{ℓ/2} x(c+u) e^{-iφ_μ(u)} du` and the local
kinematics `λ_c` of Eq. (local). No hypothesis on `x` is needed (interval integrals of non-integrable functions are `0` on both
sides). Consequences: `e^{iφ_λ(c)} Z_I(λ)` depends on `λ` only through `λ_c` (`ampZ_local_only`), and `λ ↦ λ_c` is a bijection
(no information is lost, `localKin_bijective`).

Proof plan:
* `ampZ_factor`: `unfold ampZ zloc`; `intervalIntegral.integral_comp_add_left` (`∫ u in a..b, f (c + u) = ∫ t in c+a..c+b, f t`)
  rewrites the left side as `∫_{-ℓ/2}^{ℓ/2} x(c+u) e^{-iφ_λ(c+u)} du` (`c + -ℓ/2 = c - ℓ/2`, `ring_nf`);
  `PmPhase.phase_local`, `Complex.ofReal_add`, `mul_add`, `neg_add`, `Complex.exp_add`; pull the constant out with
  `intervalIntegral.integral_const_mul` (after `mul_left_comm`).
* `ampZ_local_only`: `rw [ampZ_factor, ampZ_factor, h]`; `← mul_assoc`, `← Complex.exp_add`, `add_neg_cancel`, `Complex.exp_zero`.
* `localKin_bijective`: explicit inverse `μ ↦ ![μ 0 - μ 1 c + μ 2 c²/2, μ 1 - μ 2 c, μ 2]`
  (`Function.bijective_iff_has_inverse`; `funext i; fin_cases i; simp [localKin]; ring`).

Helper lemmas: `private` or prefix `pmAmp_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem ampZ_factor (x : ℝ → ℂ) (lam : Fin 3 → ℝ) (c ℓ : ℝ) :
    ampZ x lam (c - ℓ / 2) (c + ℓ / 2) =
      Complex.exp (-(Complex.I * (phase 2 0 lam c : ℂ))) * zloc x c ℓ (localKin lam c) := by
  unfold ampZ zloc
  have e1 : c + -ℓ / 2 = c - ℓ / 2 := by ring
  have hL := intervalIntegral.integral_comp_add_left (a := -ℓ / 2) (b := ℓ / 2)
    (fun t : ℝ => x t * Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ)))) c
  rw [e1] at hL
  rw [← hL]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  show x (c + u) * Complex.exp (-(Complex.I * (phase 2 0 lam (c + u) : ℂ)))
      = Complex.exp (-(Complex.I * (phase 2 0 lam c : ℂ))) *
        (x (c + u) * Complex.exp (-(Complex.I * (phase 2 0 (localKin lam c) u : ℂ))))
  rw [phase_local, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
  ring

theorem ampZ_local_only (x : ℝ → ℂ) (lam lam' : Fin 3 → ℝ) (c ℓ : ℝ) (h : localKin lam c = localKin lam' c) :
    Complex.exp (Complex.I * (phase 2 0 lam c : ℂ)) * ampZ x lam (c - ℓ / 2) (c + ℓ / 2) =
      Complex.exp (Complex.I * (phase 2 0 lam' c : ℂ)) * ampZ x lam' (c - ℓ / 2) (c + ℓ / 2) := by
  rw [ampZ_factor, ampZ_factor, h]
  simp only [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem localKin_bijective (c : ℝ) : Function.Bijective (fun lam : Fin 3 → ℝ => localKin lam c) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun μ => ![μ 0 - μ 1 * c + μ 2 * c ^ 2 / 2, μ 1 - μ 2 * c, μ 2], ?_, ?_⟩
  · intro lam
    funext i
    fin_cases i
    all_goals simp [localKin]
    all_goals ring
  · intro μ
    funext i
    fin_cases i
    all_goals simp [localKin]
    all_goals ring


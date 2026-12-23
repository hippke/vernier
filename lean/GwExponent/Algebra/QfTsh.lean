-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QfMoment
import GwExponent.Algebra.TshPair

/-!
# The Tsh statements are the special case `A = P` (package `QfTsh`)

For orthonormal `e`, `A = tshP e` (the projection matrix): `qfForm (tshP e) y = rspFormSq e y` and
`qfFrob (tshP e) = r`, so `qf_moment8` with `A = tshP e` is exactly `tsh_moment8` (`r⁴ K8`).

Proof plan.
* `qf_form_tshP`: `unfold qfForm; exact (tsh_formSq_pair e y).symm`.
* `qf_frob_tshP`: `unfold qfFrob; exact tsh_P_frob he`.
* `qf_moment8_tshP`: `have h := qf_moment8 μ (tshP e) hF; rw [qf_frob_tshP he] at h; simpa only [qf_form_tshP] using h`
  (or rewrite the function with `funext` before `exact`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem qf_form_tshP {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) : qfForm (tshP e) y = rspFormSq e y := by
  unfold qfForm
  exact (tsh_formSq_pair e y).symm

theorem qf_frob_tshP {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) : qfFrob (tshP e) = (r : ℝ) := by
  unfold qfFrob
  exact tsh_P_frob he

/-- `tsh_moment8` recovered from the quadratic-form bound. -/
theorem qf_moment8_tshP (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) :
    eθ (fun θ => rspFormSq e (μ θ) ^ 8) ≤ (r : ℝ) ^ 4 * K8 := by
  have h := qf_moment8 μ (tshP e) hF
  rw [qf_frob_tshP he] at h
  simpa only [qf_form_tshP] using h

end GwExponent.Algebra

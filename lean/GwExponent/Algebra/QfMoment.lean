-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QfPow4
import GwExponent.Algebra.QfCoefNorm
import GwExponent.Algebra.LevMarkov

/-!
# Quadratic-form frame bound: moment and Markov forms (package `QfMoment`)

Source: `CROSSCORR.md`, Thm CC (ii) step "(F) with `c = A^{⊗4}`", sect. 7 items 2-3.
For every real matrix `A` and `FrameBound μ 8 K8`:
  `E_θ (μ_θᵀ A μ_θ)⁸ ≤ ‖A‖_F⁸ K8`  (written `qfFrob A ^ 4 * K8`, `qfFrob = ‖A‖_F²`),
  `P_θ(|μ_θᵀ A μ_θ| ≥ s) ≤ ‖A‖_F⁸ K8 / s⁸` for `s > 0`.

Proof plan (copy `TshMoment`):
* `qf_moment8`: `qfForm A (μ θ) ^ 8 = (∑_w qfCoef A w * ∏_t μ θ (w t)) ^ 2`
  (`rw [show x ^ 8 = (x ^ 4) ^ 2 by ring, qf_form_pow4]`), rewrite under `eθ` with `funext`; then `hF (qfCoef A)`,
  `rw [qf_coef_norm A] at h`, `mul_comm`.
* `qf_markov`: filter `s ≤ |q θ|` ⊆ filter `s ^ 8 ≤ q θ ^ 8` (`pow_le_pow_left₀ hs.le h 8` gives `s^8 ≤ |q|^8`, and
  `|q| ^ 8 = q ^ 8` by `Even.pow_abs ⟨4, rfl⟩` or `pow_abs` + `abs_of_nonneg (by positivity)`); `lmass` monotone
  (`unfold lmass; div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)`);
  `lev_lmass_filter_le` with `X θ = q θ ^ 8` (`hX` by `positivity` / `Even.pow_nonneg`), threshold `s ^ 8 > 0`;
  then `div_le_div_of_nonneg_right (qf_moment8 …) (pow_pos hs 8).le`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [Fintype Θ] [DecidableEq Θ] in
/-- Eighth power of a quadratic form as the square of the degree-8 coefficient pairing:
`qfForm A y ^ 8 = (∑_w qfCoef A w * ∏_t y (w t))²` (from `qf_form_pow4`, `8 = 4 * 2`). -/
private lemma qf_pow8_eq (μ : Θ → ι → ℝ) (A : ι → ι → ℝ) (θ : Θ) :
    qfForm A (μ θ) ^ 8 = (∑ w : Fin 8 → ι, qfCoef A w * ∏ t, μ θ (w t)) ^ 2 := by
  rw [show qfForm A (μ θ) ^ 8 = (qfForm A (μ θ) ^ 4) ^ 2 by ring, qf_form_pow4]

omit [DecidableEq Θ] in
/-- Moment of order 8 of an arbitrary quadratic form: `E_θ (μ_θᵀ A μ_θ)⁸ ≤ ‖A‖_F⁸ K8`. -/
theorem qf_moment8 (μ : Θ → ι → ℝ) (A : ι → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) :
    eθ (fun θ => qfForm A (μ θ) ^ 8) ≤ qfFrob A ^ 4 * K8 := by
  have hfun : (fun θ => qfForm A (μ θ) ^ 8) =
      fun θ => (∑ w : Fin 8 → ι, qfCoef A w * ∏ t, μ θ (w t)) ^ 2 :=
    funext (qf_pow8_eq μ A)
  rw [hfun]
  have h := hF (qfCoef A)
  rw [qf_coef_norm A] at h
  calc eθ (fun θ => (∑ w : Fin 8 → ι, qfCoef A w * ∏ t, μ θ (w t)) ^ 2)
      ≤ K8 * qfFrob A ^ 4 := h
    _ = qfFrob A ^ 4 * K8 := mul_comm _ _

/-- Markov form: `P_θ(|μ_θᵀ A μ_θ| ≥ s) ≤ ‖A‖_F⁸ K8 / s⁸` for `s > 0`. The event `s ≤ |q|` is contained
in `s⁸ ≤ q⁸` (since `|q|⁸ = q⁸`), then `lmass` is monotone, Markov (`lev_lmass_filter_le`) and `qf_moment8`. -/
theorem qf_markov (μ : Θ → ι → ℝ) (A : ι → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ |qfForm A (μ θ)|)) ≤ qfFrob A ^ 4 * K8 / s ^ 8 := by
  have hX : ∀ θ, 0 ≤ qfForm A (μ θ) ^ 8 := fun θ => Even.pow_nonneg (by norm_num) _
  have hsub : univ.filter (fun θ => s ≤ |qfForm A (μ θ)|) ⊆
      univ.filter (fun θ => s ^ 8 ≤ qfForm A (μ θ) ^ 8) := by
    intro θ hθ
    rw [Finset.mem_filter] at hθ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h8 := pow_le_pow_left₀ hs.le hθ.2 8
    rwa [pow_abs, abs_of_nonneg (hX θ)] at h8
  have hmono : lmass (univ.filter (fun θ => s ≤ |qfForm A (μ θ)|)) ≤
      lmass (univ.filter (fun θ => s ^ 8 ≤ qfForm A (μ θ) ^ 8)) := by
    unfold lmass
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  refine hmono.trans ((lev_lmass_filter_le (X := fun θ => qfForm A (μ θ) ^ 8) hX
    (pow_pos hs 8)).trans ?_)
  exact div_le_div_of_nonneg_right (qf_moment8 μ A hF) (pow_pos hs 8).le

end GwExponent.Algebra

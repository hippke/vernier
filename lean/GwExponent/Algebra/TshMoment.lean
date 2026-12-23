-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshPow4
import GwExponent.Algebra.TshCoefNorm
import GwExponent.Algebra.RspProjNorm
import GwExponent.Algebra.LevMarkov

/-!
# Lemma P4: moment and Markov forms (package `TshMoment`)

Source: `TREESHARED.md` sect. 2, Lemma P4. For orthonormal `e : Fin r → ℝ^ι` and
`FrameBound μ 8 K8`:
  `E_θ (rspFormSq e μ_θ)⁸ ≤ r⁴ K8`  (the existing `rsp_formSq_moment8` has `r⁸ K8`),
  `P_θ(rspFormSq e μ_θ ≥ s) ≤ r⁴ K8 / s⁸` for `s > 0`
(the notes' `C_0 h¹⁶ D⁴/(N s⁸)` with `K8 = C_0 h¹⁶/N`, `D = r`).

Proof plan.
* `tsh_moment8`: `rspFormSq e (μ θ) ^ 8 = (∑_w tshCoef e w * ∏_t μ θ (w t)) ^ 2` (`pow_mul` with `8 = 4 * 2`, i.e.
  `show x ^ 8 = (x ^ 4) ^ 2 by ring`, then `tsh_formSq_pow4`); rewrite under `eθ` (`simp only` / `congr` with `funext`);
  then `hF (tshCoef e)` and `tsh_coef_norm he`, `mul_comm`.
* `tsh_markov`: the filter `s ≤ X θ` is contained in `s ^ 8 ≤ X θ ^ 8` (`pow_le_pow_left₀ hs.le h 8`); `lmass` monotone
  (as in `RspCell`: `unfold lmass; div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)`);
  `lev_lmass_filter_le` with `X θ = rspFormSq e (μ θ) ^ 8` (`pow_nonneg (rsp_formSq_nonneg _ _)`), threshold `s ^ 8 > 0`;
  then `tsh_moment8` and `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [Fintype Θ] [DecidableEq Θ] in
/-- Fourth power of the response form as the square of the degree-4 tensor pairing:
`rspFormSq e y ^ 8 = (rspFormSq e y ^ 4) ^ 2 = (∑_w tshCoef e w ∏_t y (w t))²` (`tsh_formSq_pow4`). -/
private lemma tsh_pow8_eq (μ : Θ → ι → ℝ) {r : ℕ} (e : Fin r → ι → ℝ) (θ : Θ) :
    rspFormSq e (μ θ) ^ 8 = (∑ w : Fin 8 → ι, tshCoef e w * ∏ t, μ θ (w t)) ^ 2 := by
  rw [show rspFormSq e (μ θ) ^ 8 = (rspFormSq e (μ θ) ^ 4) ^ 2 by ring, tsh_formSq_pow4]

/-- Moment of order 8 of the projected form: `E_θ ⟨μ_θ, P μ_θ⟩⁸ ≤ r⁴ K8`. The tensor pairing is
bounded by the frame bound at length 8 with coefficients `c = tshCoef e`, whose squared norm is `r⁴`
(`tsh_coef_norm`). -/
theorem tsh_moment8 (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) :
    eθ (fun θ => rspFormSq e (μ θ) ^ 8) ≤ (r : ℝ) ^ 4 * K8 := by
  have hfun : (fun θ => rspFormSq e (μ θ) ^ 8) =
      fun θ => (∑ w : Fin 8 → ι, tshCoef e w * ∏ t, μ θ (w t)) ^ 2 :=
    funext (tsh_pow8_eq μ e)
  rw [hfun]
  have h := hF (tshCoef e)
  rw [tsh_coef_norm he] at h
  calc eθ (fun θ => (∑ w : Fin 8 → ι, tshCoef e w * ∏ t, μ θ (w t)) ^ 2)
      ≤ K8 * (r : ℝ) ^ 4 := h
    _ = (r : ℝ) ^ 4 * K8 := mul_comm _ _

/-- Markov bound for the projected form: `P_θ(⟨μ_θ, P μ_θ⟩ ≥ s) ≤ r⁴ K8 / s⁸` for `s > 0`. The event
`s ≤ rspFormSq` is contained in `s⁸ ≤ rspFormSq⁸`, then Markov (`lev_lmass_filter_le`) and `tsh_moment8`. -/
theorem tsh_markov (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ rspFormSq e (μ θ))) ≤ (r : ℝ) ^ 4 * K8 / s ^ 8 := by
  have hX : ∀ θ, 0 ≤ rspFormSq e (μ θ) ^ 8 := fun θ => pow_nonneg (rsp_formSq_nonneg _ _) 8
  have hsub : univ.filter (fun θ => s ≤ rspFormSq e (μ θ)) ⊆
      univ.filter (fun θ => s ^ 8 ≤ rspFormSq e (μ θ) ^ 8) := by
    intro θ hθ
    rw [Finset.mem_filter] at hθ ⊢
    exact ⟨Finset.mem_univ _, pow_le_pow_left₀ hs.le hθ.2 8⟩
  have hmono : lmass (univ.filter (fun θ => s ≤ rspFormSq e (μ θ))) ≤
      lmass (univ.filter (fun θ => s ^ 8 ≤ rspFormSq e (μ θ) ^ 8)) := by
    unfold lmass
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  refine hmono.trans ((lev_lmass_filter_le (X := fun θ => rspFormSq e (μ θ) ^ 8) hX
    (pow_pos hs 8)).trans ?_)
  exact div_le_div_of_nonneg_right (tsh_moment8 μ he hF) (pow_pos hs 8).le

end GwExponent.Algebra

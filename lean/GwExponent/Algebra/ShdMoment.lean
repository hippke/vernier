-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdHerm8
import GwExponent.Algebra.ShdWordQ
import GwExponent.Algebra.ShdFrameWord
import GwExponent.Algebra.ShdLiftEq
import GwExponent.Algebra.SpkSigma
import GwExponent.Algebra.SpkTail
import GwExponent.Algebra.SpkDilNorm

/-!
# Lemma S_k: operator-norm moments of real-letter and degree-k lifts (moments 16 and 8)

Setting: real letters `κ`, mean family `ν : Θ → κ → ℝ`, complex coefficients `B : κ → Matrix r c ℂ`,
`M(ν_θ) = rliftM B (ν θ) = ∑_l ν_θ(l) B_l`, `σ² = sigmaSq B`, `d_eff = deff B` (part Spk). Degree-k lifts are the linear
lifts over the letter type `Fin k → κ` with mean family `wordMean μ k` (`wliftM_wordMean`), and
`FrameBound μ (q k) K → FrameBound (wordMean μ k) q K` (`frame_wordMean`).

Statements.
* Moment 16 (SHARED.md Lemma S_1 for real letters; every `k` with frame length `8k`):
  `rlift_moment16` (`E_θ ‖M‖¹⁶ ≤ K σ¹⁴ hsSq B`, any `B`), `rlift_moment16_deff` (`≤ K σ¹⁶ d_eff`),
  `rlift_tail16` (`Pr_θ[‖M‖ ≥ s σ] ≤ K d_eff / s¹⁶`), `wlift_tail16` (degree `k`, `FrameBound μ (8k) K`).
* Moment 8 (SHARED.md Lemma S_2 exactly, frame length `4k`, useful for `k ≥ 2`):
  `rlift_moment8`, `rlift_moment8_deff`, `rlift_tail8`, `wlift_tail8`.

Constants: `K` itself (the notes' `C_0 h^{2qk}/N`). Real letters give the contraction constant `s` (part Spk has `2s`
and hence `2⁸`, because each complex sample carries two real letters), and `2‖X‖^{2q} ≤ ‖dil X^q‖_F²` cancels the `2`
of `∑_l ‖dil B_l‖_F² = 2 hsSq B`.
Deviation from the notes: for `k ≥ 3` the notes use moment `2⌈8/k⌉ ≤ 6`; here the moments are 16 (any `k`) and 8 (any `k`,
frame length `4k`). Moments `6, 4, …` would need step 1 for powers that are not powers of two (singular values).

Proof plan (about 150 lines).
* `rlift_moment16`: pointwise `‖M‖¹⁶ ≤ cfrob (dil M ^ 8) / 2` (`specNorm_pow16_le_dil`, SpkDilNorm); `eθ` monotone and
  linear (unfold `eθ`, `Finset.sum_le_sum`, `div_le_div_of_nonneg_right`, `Finset.sum_div`);
  `eθ_cfrob_dil_pow_le ν 8 hF B`; `sum_cfrob_wprod_dilB B (sigmaSq_nonneg B) (rowColBound_sigmaSq B) 7`
  (`Fin (7 + 1) = Fin 8` is defeq; use `show` if needed); `mul_le_mul_of_nonneg_left _ hK`; `ring`.
* `rlift_moment8`: the same with `specNorm_pow8_le_dil` (ShdHerm8), `q = 4`, `sum_cfrob_wprod_dilB … 3`.
* `_deff` versions: `hsSq B = deff B * sigmaSq B` (`deff`, `div_mul_cancel₀`); `ring`.
* tails: `labelFrac_le_markov` (SpkTail) with `φ = ‖M‖^{2q}` and `t = (s √σ²)^{2q}` (event inclusion by
  `pow_le_pow_left₀`), `(√σ²)² = σ²` (`Real.sq_sqrt`), then the `_deff` moment bound; `field_simp`
  (as in `SpkTail.spike_tail`).
* `wlift_tail16`, `wlift_tail8`: `frame_wordMean μ 8 k hF` resp. `frame_wordMean μ 4 k hF`, the `rlift` tail for the
  letter type `Fin k → κ`, and `wliftM_wordMean` (rewrite under `labelFrac`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ r c : Type*} [Fintype κ] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- `eθ` is monotone (private copy for this file). -/
private lemma shdM_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  gcongr with θ
  exact h θ

/-- `eθ` commutes with a constant factor (private copy for this file). -/
private lemma shdM_eθ_const_mul (c₀ : ℝ) (f : Θ → ℝ) : eθ (fun θ => c₀ * f θ) = c₀ * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum]
  ring

/-- Moment of the real-letter lift at word length `8`, in the form `2 E ≤ K · ∑_{|w|=8} ‖·‖_F²`: the pointwise
bound `2 ‖M‖¹⁶ ≤ ‖dil M ^ 8‖_F²` (`specNorm_pow16_le_dil`), the frame bound (`eθ_cfrob_dil_pow_le`) and the word sum
(`sum_cfrob_wprod_dilB`) combine to `E_θ ‖M‖¹⁶ ≤ K σ⁷ hsSq`. -/
theorem rlift_moment16 (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 8 K) (B : κ → Matrix r c ℂ) :
    eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 16) ≤ K * sigmaSq B ^ 7 * hsSq B := by
  -- step 1: `2 ‖M(ν_θ)‖¹⁶ ≤ ‖dil (M(ν_θ))⁸‖_F²`, pointwise in `θ`
  have hstep1 : eθ (fun θ => 2 * specNorm (rliftM B (ν θ)) ^ 16) ≤
      eθ (fun θ => cfrob (dil (rliftM B (ν θ)) ^ 8)) :=
    shdM_eθ_mono fun θ => specNorm_pow16_le_dil _
  rw [shdM_eθ_const_mul] at hstep1
  -- step 2: frame bound applied entrywise to the eighth power of the dilation
  have hstep2 := eθ_cfrob_dil_pow_le ν 8 hF B
  -- step 3: the word sum of length 8 over the real-letter dilations
  have hword : ∑ w : Fin 8 → κ, cfrob (wprod (fun l => dil (B l)) w) ≤ 2 * sigmaSq B ^ 7 * hsSq B :=
    sum_cfrob_wprod_dilB B (sigmaSq_nonneg B) (rowColBound_sigmaSq B) 7
  -- step 4: combine with `K ≥ 0`, then divide by 2
  have hK2 : K * ∑ w : Fin 8 → κ, cfrob (wprod (fun l => dil (B l)) w) ≤
      K * (2 * sigmaSq B ^ 7 * hsSq B) :=
    mul_le_mul_of_nonneg_left hword hK
  have e : K * (2 * sigmaSq B ^ 7 * hsSq B) = 2 * (K * sigmaSq B ^ 7 * hsSq B) := by ring
  have key : 2 * eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 16) ≤
      2 * (K * sigmaSq B ^ 7 * hsSq B) := by
    linarith
  linarith

/-- Moment 16 in the `deff` form: `hsSq = deff · σ²` (`σ² > 0`) turns `K σ⁷ hsSq` into `K σ⁸ deff`. -/
theorem rlift_moment16_deff (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 8 K)
    (B : κ → Matrix r c ℂ) (hσ : 0 < sigmaSq B) :
    eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 16) ≤ K * sigmaSq B ^ 8 * deff B := by
  have h := rlift_moment16 ν hK hF B
  have hdeff : hsSq B = deff B * sigmaSq B := by
    unfold deff
    rw [div_mul_cancel₀ _ hσ.ne']
  calc eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 16)
      ≤ K * sigmaSq B ^ 7 * hsSq B := h
    _ = K * sigmaSq B ^ 8 * deff B := by rw [hdeff]; ring

/-- Markov tail for the real-letter lift at power `16`: `Pr_θ[s σ ≤ ‖M‖] ≤ K d_eff / s¹⁶`. -/
theorem rlift_tail16 (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 8 K) (B : κ → Matrix r c ℂ)
    (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (ν θ))) ≤ K * deff B / s ^ 16 := by
  have hσpos : 0 < Real.sqrt (sigmaSq B) := Real.sqrt_pos.mpr hσ
  -- the event `s σ ≤ ‖M‖` is the event `(s σ)¹⁶ ≤ ‖M‖¹⁶`
  have hfrac : labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (ν θ))) =
      labelFrac (fun θ => (s * Real.sqrt (sigmaSq B)) ^ 16 ≤ specNorm (rliftM B (ν θ)) ^ 16) := by
    unfold labelFrac eθ
    congr 1
    apply Finset.sum_congr rfl
    intro θ _
    exact if_congr (pow_le_pow_iff_left₀ (mul_nonneg hs.le hσpos.le) (specNorm_nonneg _) (by norm_num)).symm
      rfl rfl
  rw [hfrac]
  refine le_trans (labelFrac_le_markov (fun θ => specNorm (rliftM B (ν θ)) ^ 16)
    (fun θ => pow_nonneg (specNorm_nonneg _) 16) (t := (s * Real.sqrt (sigmaSq B)) ^ 16)
    (pow_pos (mul_pos hs hσpos) 16)) ?_
  have hmom := rlift_moment16_deff ν hK hF B hσ
  have hsq : (s * Real.sqrt (sigmaSq B)) ^ 16 = s ^ 16 * sigmaSq B ^ 8 := by
    rw [mul_pow, show Real.sqrt (sigmaSq B) ^ 16 = (Real.sqrt (sigmaSq B) ^ 2) ^ 8 by ring,
      Real.sq_sqrt (sigmaSq_nonneg B)]
  rw [hsq, div_le_div_iff₀ (mul_pos (pow_pos hs 16) (pow_pos hσ 8)) (pow_pos hs 16)]
  have hs16 : 0 ≤ s ^ 16 := (pow_pos hs 16).le
  calc eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 16) * s ^ 16
      ≤ (K * sigmaSq B ^ 8 * deff B) * s ^ 16 := mul_le_mul_of_nonneg_right hmom hs16
    _ = K * deff B * (s ^ 16 * sigmaSq B ^ 8) := by ring

/-- Degree-`k` Markov tail at power `16`: the real-letter tail for the mean family `wordMean μ k`. -/
theorem wlift_tail16 (μ : Θ → κ → ℝ) (k : ℕ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ (8 * k) K)
    (B : (Fin k → κ) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) ≤ K * deff B / s ^ 16 := by
  have hw : labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) =
      labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (wordMean μ k θ))) := by
    simp only [wliftM_wordMean]
  rw [hw]
  exact rlift_tail16 (wordMean μ k) hK (frame_wordMean μ 8 k hF) B hσ hs

/-- Moment 8 for the real-letter lift (`q = 4`, frame length `4`): `E_θ ‖M‖⁸ ≤ K σ³ hsSq`. -/
theorem rlift_moment8 (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 4 K) (B : κ → Matrix r c ℂ) :
    eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 8) ≤ K * sigmaSq B ^ 3 * hsSq B := by
  -- step 1: `2 ‖M(ν_θ)‖⁸ ≤ ‖dil (M(ν_θ))⁴‖_F²`, pointwise in `θ`
  have hstep1 : eθ (fun θ => 2 * specNorm (rliftM B (ν θ)) ^ 8) ≤
      eθ (fun θ => cfrob (dil (rliftM B (ν θ)) ^ 4)) :=
    shdM_eθ_mono fun θ => specNorm_pow8_le_dil _
  rw [shdM_eθ_const_mul] at hstep1
  -- step 2: frame bound applied entrywise to the fourth power of the dilation
  have hstep2 := eθ_cfrob_dil_pow_le ν 4 hF B
  -- step 3: the word sum of length 4 over the real-letter dilations
  have hword : ∑ w : Fin 4 → κ, cfrob (wprod (fun l => dil (B l)) w) ≤ 2 * sigmaSq B ^ 3 * hsSq B :=
    sum_cfrob_wprod_dilB B (sigmaSq_nonneg B) (rowColBound_sigmaSq B) 3
  -- step 4: combine with `K ≥ 0`, then divide by 2
  have hK2 : K * ∑ w : Fin 4 → κ, cfrob (wprod (fun l => dil (B l)) w) ≤
      K * (2 * sigmaSq B ^ 3 * hsSq B) :=
    mul_le_mul_of_nonneg_left hword hK
  have e : K * (2 * sigmaSq B ^ 3 * hsSq B) = 2 * (K * sigmaSq B ^ 3 * hsSq B) := by ring
  have key : 2 * eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 8) ≤
      2 * (K * sigmaSq B ^ 3 * hsSq B) := by
    linarith
  linarith

/-- Moment 8 in the `deff` form: `K σ³ hsSq = K σ⁴ deff`. -/
theorem rlift_moment8_deff (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 4 K)
    (B : κ → Matrix r c ℂ) (hσ : 0 < sigmaSq B) :
    eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 8) ≤ K * sigmaSq B ^ 4 * deff B := by
  have h := rlift_moment8 ν hK hF B
  have hdeff : hsSq B = deff B * sigmaSq B := by
    unfold deff
    rw [div_mul_cancel₀ _ hσ.ne']
  calc eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 8)
      ≤ K * sigmaSq B ^ 3 * hsSq B := h
    _ = K * sigmaSq B ^ 4 * deff B := by rw [hdeff]; ring

/-- Markov tail for the real-letter lift at power `8`: `Pr_θ[s σ ≤ ‖M‖] ≤ K d_eff / s⁸`. -/
theorem rlift_tail8 (ν : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound ν 4 K) (B : κ → Matrix r c ℂ)
    (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (ν θ))) ≤ K * deff B / s ^ 8 := by
  have hσpos : 0 < Real.sqrt (sigmaSq B) := Real.sqrt_pos.mpr hσ
  have hfrac : labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (ν θ))) =
      labelFrac (fun θ => (s * Real.sqrt (sigmaSq B)) ^ 8 ≤ specNorm (rliftM B (ν θ)) ^ 8) := by
    unfold labelFrac eθ
    congr 1
    apply Finset.sum_congr rfl
    intro θ _
    exact if_congr (pow_le_pow_iff_left₀ (mul_nonneg hs.le hσpos.le) (specNorm_nonneg _) (by norm_num)).symm
      rfl rfl
  rw [hfrac]
  refine le_trans (labelFrac_le_markov (fun θ => specNorm (rliftM B (ν θ)) ^ 8)
    (fun θ => pow_nonneg (specNorm_nonneg _) 8) (t := (s * Real.sqrt (sigmaSq B)) ^ 8)
    (pow_pos (mul_pos hs hσpos) 8)) ?_
  have hmom := rlift_moment8_deff ν hK hF B hσ
  have hsq : (s * Real.sqrt (sigmaSq B)) ^ 8 = s ^ 8 * sigmaSq B ^ 4 := by
    rw [mul_pow, show Real.sqrt (sigmaSq B) ^ 8 = (Real.sqrt (sigmaSq B) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (sigmaSq_nonneg B)]
  rw [hsq, div_le_div_iff₀ (mul_pos (pow_pos hs 8) (pow_pos hσ 4)) (pow_pos hs 8)]
  have hs8 : 0 ≤ s ^ 8 := (pow_pos hs 8).le
  calc eθ (fun θ => specNorm (rliftM B (ν θ)) ^ 8) * s ^ 8
      ≤ (K * sigmaSq B ^ 4 * deff B) * s ^ 8 := mul_le_mul_of_nonneg_right hmom hs8
    _ = K * deff B * (s ^ 8 * sigmaSq B ^ 4) := by ring

/-- Degree-`k` Markov tail at power `8`: the real-letter tail for the mean family `wordMean μ k`. -/
theorem wlift_tail8 (μ : Θ → κ → ℝ) (k : ℕ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ (4 * k) K)
    (B : (Fin k → κ) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) ≤ K * deff B / s ^ 8 := by
  have hw : labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) =
      labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (rliftM B (wordMean μ k θ))) := by
    simp only [wliftM_wordMean]
  rw [hw]
  exact rlift_tail8 (wordMean μ k) hK (frame_wordMean μ 4 k hF) B hσ hs

end GwExponent.Algebra

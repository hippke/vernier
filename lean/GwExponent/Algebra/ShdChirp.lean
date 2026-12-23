-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdCB
import GwExponent.Algebra.Unconditional

/-!
# chirp instances (no hypothesis on the chirp)

Letters `CIdx m`, labels `Label m`, means `chirpMean m h`; `N = n² = m⁶`. Frame constants from
`chirp_frame_uncond m hm h j hj : FrameBound (chirpMean m h) j (729 Cbox8 h^(2j) / m⁶)` for `j ≥ 8`.

Statements.
* `chirp_wlift_tail` (Lemma S_k, `k ≥ 1`): `Pr_θ[‖M(μ_θ)‖ ≥ s σ_k] ≤ (729 Cbox8 h^(16k)/m⁶) d_eff,k / s¹⁶`.
* `chirp_thmD_mass` (Thm D, any multilinear determinant and profile), `chirp_thmD_had` (rank-one letters, any `M0`,
  Hadamard profile, no hypothesis besides `σ > 0`), `chirp_thmD_homog` (Cor D1, rank-one letters).
* `chirp_wlift_tail8` (Lemma S_k sharp, `k ≥ 2`): `Pr_θ[‖M(μ_θ)‖ ≥ s σ_k] ≤ (729 Cbox8 h^(8k)/m⁶) d_eff,k / s⁸`.
* `chirp_cb_mass8` (Thm CB): the chirp letters split into two classes by any bijection `e : κ₁ ⊕ κ₂ ≃ CIdx m`;
  the notes' form `C_0 h^16 d_eff,2 (κ_2/τ)^{8/j} / N` with `C_0 = 729 Cbox8`.

Proof plan (about 120 lines). In each proof: `hm6 : 0 < (m:ℝ)^6`; `hK : 0 ≤ 729 * Cbox8 * h^(2j) / m^6` by `positivity`
(even power: `Even.pow_nonneg` if needed, as in `SpkMain`); `hF := chirp_frame_uncond m hm h j hj` with
`j = 8 * k` (`hj : 8 ≤ 8 * k` by `omega`), `j = 4 * k` (`k ≥ 2`) or `j = 8`; then `wlift_tail16`,
`wlift_tail8`, `thmD_mass`, `thmD_mass_had`, `thmD_homog_r1`, `cb_mass8`; exponents `2 * (8 * k) = 16 * k` etc. by `ring_nf`. For `chirp_cb_mass8` use `frame_reindex e (chirpMean m h)`.
Normalise the constant with `norm_num` (`2 * 8 = 16`) where the statement writes `h ^ 16`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Nonnegativity of the frame constant `729 Cbox8 h^n / m^6` for an even exponent `n`. -/
private lemma chirp_K_nonneg (m : ℕ) (h : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ 729 * (Cbox8 : ℝ) * h ^ n / (m : ℝ) ^ 6 :=
  div_nonneg (mul_nonneg (by positivity) (hn.pow_nonneg h)) (by positivity)

section ChirpLift

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

theorem chirp_wlift_tail (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (B : (Fin k → CIdx m) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (chirpMean m h θ))) ≤
      (729 * (Cbox8 : ℝ) * h ^ (16 * k) / (m : ℝ) ^ 6) * deff B / s ^ 16 := by
  have hF : FrameBound (chirpMean m h) (8 * k) (729 * (Cbox8 : ℝ) * h ^ (16 * k) / (m : ℝ) ^ 6) := by
    have := chirp_frame_uncond m hm h (8 * k) (by omega)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  exact wlift_tail16 (chirpMean m h) k (chirp_K_nonneg m h (16 * k) ⟨8 * k, by ring⟩) hF B hσ hs

theorem chirp_wlift_tail8 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (B : (Fin k → CIdx m) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (chirpMean m h θ))) ≤
      (729 * (Cbox8 : ℝ) * h ^ (8 * k) / (m : ℝ) ^ 6) * deff B / s ^ 8 := by
  have hF : FrameBound (chirpMean m h) (4 * k) (729 * (Cbox8 : ℝ) * h ^ (8 * k) / (m : ℝ) ^ 6) := by
    have := chirp_frame_uncond m hm h (4 * k) (by omega)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  exact wlift_tail8 (chirpMean m h) k (chirp_K_nonneg m h (8 * k) ⟨4 * k, by ring⟩) hF B hσ hs

end ChirpLift

section ChirpDet

variable {d : ℕ}

theorem chirp_thmD_mass (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (M0 : Matrix (Fin d) (Fin d) ℝ)
    (A : CIdx m → Matrix (Fin d) (Fin d) ℝ) (hML : AffineEach (fun y => (M0 + linLift A y).det))
    {β : ℕ → ℝ} (hP : DetProfile M0 β) (hσ : 0 < sigmaSq (linCoef A)) {s t : ℝ} (hs : 0 < s)
    (hst : profB β d (s * Real.sqrt (sigmaSq (linCoef A))) ≤ t) :
    labelFrac (fun θ => t < |shift (chirpMean m h) (linDetFn M0 A) θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (linCoef A) / s ^ 16 := by
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact thmD_mass (chirpMean m h) (chirp_K_nonneg m h 16 ⟨8, by norm_num⟩) hF M0 A hML hP hσ hs hst

theorem chirp_thmD_had (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (M0 : Matrix (Fin d) (Fin d) ℝ)
    (U V : CIdx m → Fin d → ℝ) (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {s t : ℝ} (hs : 0 < s)
    (hst : profB (hadBeta M0) d (s * Real.sqrt (sigmaSq (linCoef (r1Mat U V)))) ≤ t) :
    labelFrac (fun θ => t < |shift (chirpMean m h) (linDetFn M0 (r1Mat U V)) θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (linCoef (r1Mat U V)) / s ^ 16 := by
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact thmD_mass_had (chirpMean m h) (chirp_K_nonneg m h 16 ⟨8, by norm_num⟩) hF M0 U V hσ hs hst

theorem chirp_thmD_homog (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hd : 1 ≤ d) (U V : CIdx m → Fin d → ℝ)
    (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {τ : ℝ} (hτ : 0 < τ)
    (hv : 0 < nullVar (linDetFn 0 (r1Mat U V))) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))) <
        |shift (chirpMean m h) (linDetFn 0 (r1Mat U V)) θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (linCoef (r1Mat U V)) *
        (Real.sqrt (sigmaSq (linCoef (r1Mat U V))) ^ d /
          (τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))))) ^ ((16 : ℝ) / d) := by
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact thmD_homog_r1 (chirpMean m h) (chirp_K_nonneg m h 16 ⟨8, by norm_num⟩) hF hd U V hσ hτ hv

end ChirpDet

section ChirpCB

variable {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] [Fintype R]

theorem chirp_cb_mass8 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (e : κ₁ ⊕ κ₂ ≃ CIdx m) {j : ℕ} (hj : 1 ≤ j)
    (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e' : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e')) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (cbDetFn a b c e')) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (cbDetFn a b c e')) <
        |shift (fun θ => chirpMean m h θ ∘ e) (cbDetFn a b c e') θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (cbCoef a b c e') *
        (Real.sqrt (sigmaSq (cbCoef a b c e')) ^ j / (τ * Real.sqrt (nullVar (cbDetFn a b c e')))) ^
          ((8 : ℝ) / j) := by
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact cb_mass8 (fun θ => chirpMean m h θ ∘ e) (chirp_K_nonneg m h 16 ⟨8, by norm_num⟩)
    (frame_reindex e (chirpMean m h) hF) hj a b c e' hσ hτ hv

end ChirpCB

end GwExponent.Algebra

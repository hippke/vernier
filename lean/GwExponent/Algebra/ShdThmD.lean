-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdMoment
import GwExponent.Algebra.ShdResponse
import GwExponent.Algebra.ShdProfile
import GwExponent.Algebra.ShdAux

/-!
# Shd package: Thm D (cofactor-profile bound) and Cor D1 (homogeneous determinants), sign model

## Thm D (cofactor-profile bound) in the sign model

Setting: letter matrices `A : κ → Matrix (Fin d) (Fin d) ℝ`, constant part `M0`, the determinant
`y ↦ det(M0 + ∑ y_l A_l)` multilinear in the data (`AffineEach`, e.g. rank-one letters), a profile `β` with
`DetProfile M0 β`. `σ² = sigmaSq (linCoef A)`, `d_eff = deff (linCoef A)` (the notes' `σ`, `d_eff` of Lemma S_1 with
`B_l = A_l`).

Statements.
* `thmD_pointwise` (Thm D (a), unnormalised): `|u_det(θ)| ≤ B(‖E(μ_θ)‖)`.
* `thmD_mass` (Thm D (b)): for `s > 0` and a threshold `t` with `B(s σ) ≤ t`:
  `Pr_θ[|u_det(θ)| > t] ≤ K d_eff / s¹⁶`, from `FrameBound μ 8 K`, `K ≥ 0`.
* `thmD_mass_r1`, `thmD_mass_had`: rank-one letters (no multilinearity hypothesis), and in addition the explicit
  Hadamard profile (no profile hypothesis).

Deviations: the event is `|u| > t` (strict) instead of the notes' `|ρ| ≥ τ` with `s_τ = sup{s : B(s) < τ}`; with the
non-strict hypothesis `B(sσ) ≤ t` this avoids the supremum. The normalised form is the case `t = τ sd_0`
(see `ShdMain`). Exponent 16 and constant `K` (real letters, `ShdMoment`).

Proof plan (about 80 lines).
* `thmD_pointwise`: `shift_linDet hML`; `hP.2 (linLift A (μ θ))`; `cmat_linLift`.
* `thmD_mass`: pointwise inclusion `t < |u θ| → s √σ² ≤ ‖rliftM (linCoef A) (μ θ)‖` (by contradiction: if
  `‖·‖ < s√σ²`, then `|u| ≤ B(‖·‖) ≤ B(s√σ²) ≤ t` by `profB_mono hP.1 d (specNorm_nonneg _) (le_of_lt _)`);
  `shd_labelFrac_mono`; `rlift_tail16 μ hK hF (linCoef A) hσ hs`.
* `thmD_mass_r1`: `affineEach_r1det`. `thmD_mass_had`: `thmD_mass_r1` with `detProfile_had`.

## Cor D1 (homogeneous determinants): charge `d_eff (κ/τ)^{16/d}`

Statement (`M0 = 0`, `d ≥ 1`, determinant multilinear in the data, `sd_0² = nullVar > 0`, `κ := σ^d / sd_0`):
`Pr_θ[|u_det(θ)| > τ sd_0] ≤ K d_eff (σ^d / (τ sd_0))^{16/d}`, i.e. `K d_eff (κ/τ)^{16/d}`.
`thmD_homog_r1`: rank-one letters (Cor D1 (i), sign model; includes Cauchy-Binet `det(U D_x Vᵀ)`, see `ShdCB`).

Source: SHARED.md Cor D1. Not formalised: Cor D1 (ii) and Cor D2 (Gaussian model), the numerical values of `κ`.

Proof plan (about 60 lines). `x := τ √nullVar > 0`, `σ' := √(sigmaSq …) > 0`; `shd_rpow_threshold hσ' hx hd` gives
`s > 0`, `(s σ')^d = x` and the last identity. `thmD_mass` with `M0 = 0`, `β = δ_d` (`detProfile_zero hd`), `t = x`,
`hst` from `profB_delta hd` and `(s σ')^d = x` (`le_of_eq`). Rewrite `K d_eff / s^16` with the third conjunct
(`K' = K d_eff`). `thmD_homog_r1`: `affineEach_r1det`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ] {d : ℕ}

theorem thmD_pointwise (M0 : Matrix (Fin d) (Fin d) ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) {β : ℕ → ℝ} (hP : DetProfile M0 β)
    (μ : Θ → κ → ℝ) (θ : Θ) :
    |shift μ (linDetFn M0 A) θ| ≤ profB β d (specNorm (rliftM (linCoef A) (μ θ))) := by
  have h := hP.2 (linLift A (μ θ))
  rw [cmat_linLift] at h
  rw [shift_linDet M0 A hML μ θ]
  exact h

theorem thmD_mass (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (M0 : Matrix (Fin d) (Fin d) ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) {β : ℕ → ℝ} (hP : DetProfile M0 β)
    (hσ : 0 < sigmaSq (linCoef A)) {s t : ℝ} (hs : 0 < s)
    (hst : profB β d (s * Real.sqrt (sigmaSq (linCoef A))) ≤ t) :
    labelFrac (fun θ => t < |shift μ (linDetFn M0 A) θ|) ≤ K * deff (linCoef A) / s ^ 16 := by
  have hpt : ∀ θ, t < |shift μ (linDetFn M0 A) θ| →
      s * Real.sqrt (sigmaSq (linCoef A)) ≤ specNorm (rliftM (linCoef A) (μ θ)) := by
    intro θ hθ
    by_contra hlt
    rw [not_le] at hlt
    have h1 := thmD_pointwise M0 A hML hP μ θ
    have h2 := profB_mono hP.1 d (specNorm_nonneg _) hlt.le
    linarith
  exact (shd_labelFrac_mono hpt).trans (rlift_tail16 μ hK hF (linCoef A) hσ hs)

theorem thmD_mass_r1 (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (M0 : Matrix (Fin d) (Fin d) ℝ) (U V : κ → Fin d → ℝ) {β : ℕ → ℝ} (hP : DetProfile M0 β)
    (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {s t : ℝ} (hs : 0 < s)
    (hst : profB β d (s * Real.sqrt (sigmaSq (linCoef (r1Mat U V)))) ≤ t) :
    labelFrac (fun θ => t < |shift μ (linDetFn M0 (r1Mat U V)) θ|) ≤
      K * deff (linCoef (r1Mat U V)) / s ^ 16 := by
  exact thmD_mass μ hK hF M0 (r1Mat U V) (affineEach_r1det M0 U V) hP hσ hs hst

theorem thmD_mass_had (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (M0 : Matrix (Fin d) (Fin d) ℝ) (U V : κ → Fin d → ℝ)
    (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {s t : ℝ} (hs : 0 < s)
    (hst : profB (hadBeta M0) d (s * Real.sqrt (sigmaSq (linCoef (r1Mat U V)))) ≤ t) :
    labelFrac (fun θ => t < |shift μ (linDetFn M0 (r1Mat U V)) θ|) ≤
      K * deff (linCoef (r1Mat U V)) / s ^ 16 := by
  exact thmD_mass_r1 μ hK hF M0 U V (detProfile_had M0) hσ hs hst

end GwExponent.Algebra

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ] {d : ℕ}

theorem thmD_homog (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K) (hd : 1 ≤ d)
    (A : κ → Matrix (Fin d) (Fin d) ℝ) (hML : AffineEach (fun y => ((0 : Matrix (Fin d) (Fin d) ℝ) + linLift A y).det))
    (hσ : 0 < sigmaSq (linCoef A)) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (linDetFn 0 A)) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn 0 A)) < |shift μ (linDetFn 0 A) θ|) ≤
      K * deff (linCoef A) *
        (Real.sqrt (sigmaSq (linCoef A)) ^ d / (τ * Real.sqrt (nullVar (linDetFn 0 A)))) ^ ((16 : ℝ) / d) := by
  set σ' := Real.sqrt (sigmaSq (linCoef A)) with hσdef
  set x := τ * Real.sqrt (nullVar (linDetFn 0 A)) with hxdef
  have hσ' : 0 < σ' := Real.sqrt_pos.mpr hσ
  have hx : 0 < x := mul_pos hτ (Real.sqrt_pos.mpr hv)
  obtain ⟨hs, hsd, hKs⟩ := shd_rpow_threshold hσ' hx hd (K * deff (linCoef A))
  have hst : profB (fun j => if j = d then (1 : ℝ) else 0) d (x ^ ((1 : ℝ) / d) / σ' * σ') ≤ x := by
    rw [profB_delta hd]
    exact hsd.le
  exact (thmD_mass μ hK hF 0 A hML (detProfile_zero hd) hσ hs hst).trans hKs.le

theorem thmD_homog_r1 (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K) (hd : 1 ≤ d)
    (U V : κ → Fin d → ℝ) (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {τ : ℝ} (hτ : 0 < τ)
    (hv : 0 < nullVar (linDetFn 0 (r1Mat U V))) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))) < |shift μ (linDetFn 0 (r1Mat U V)) θ|) ≤
      K * deff (linCoef (r1Mat U V)) *
        (Real.sqrt (sigmaSq (linCoef (r1Mat U V))) ^ d /
          (τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))))) ^ ((16 : ℝ) / d) := by
  exact thmD_homog μ hK hF hd (r1Mat U V) (affineEach_r1det 0 U V) hσ hτ hv

end GwExponent.Algebra

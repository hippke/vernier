-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdChirp

/-!
# Determinants and matrix products on shared data: headline theorems (SHARED.md sect. 1-4)

Setting (`ShdDefs`): real letters `κ`, mean family `μ : Θ → κ → ℝ`, sign model `prodLaw`, response
`shift μ f θ = E_θ f - E_0 f`, null standard deviation `√(nullVar f)`; spectral norms, `σ² = sigmaSq`, `d_eff = deff` of
the complex coefficient families (part Spk).

* Lemma M (sign side): `E_y F(X) = F(y)` for `F` affine in each coordinate (`shd_lemmaM`).
* Lemma R1: rank-one letters give the exact response `det(M0 + E(μ_θ)) - det M0` (`shd_lemmaR1`).
* Lemma S_k: `Pr_θ[‖M(μ_θ)‖ ≥ s σ_k] ≤ K d_eff,k / s¹⁶` from the frame bound at length `8k` (`shd_lemmaSk`);
  sharp `k = 2`: `≤ K d_eff,2 / s⁸` from the frame bound at length 8 (`shd_lemmaS2`).
* Thm D: exact row-subset response formula (`shd_thmD_rows`), pointwise profile bound (`shd_thmD_pointwise`),
  label mass `≤ K d_eff / s¹⁶` when `B(sσ) ≤ τ sd_0` (`shd_thmD_mass`), explicit Hadamard profile (`shd_thmD_had`).
* Cor D1: `Pr_θ[|ρ| > τ] ≤ K d_eff (κ/τ)^{16/d}`, `κ = σ^d / sd_0` (`shd_corD1`); Cauchy-Binet `det(U D_x Vᵀ)` is an
  instance (`shd_cauchy_binet_diag`).
* Thm CB: `Pr_θ[|ρ| > τ] ≤ K d_eff,2 (κ_2/τ)^{8/j}` for `det(M1(x) M2(x))`, any inner dimension (`shd_thmCB`).
* Chirp instances, no hypothesis on the chirp: `chirp_shd_lemmaSk`, `chirp_shd_thmD_had`, `chirp_shd_corD1`,
  `chirp_shd_thmCB`.

Proof plan: assembly only (each theorem is `exact` of a package theorem).
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- Lemma M (sign side). -/
theorem shd_lemmaM {F : (κ → ℝ) → ℝ} (hF : AffineEach F) (y : κ → ℝ) :
    mlExt (fun x => F (fun i => sgn (x i))) y = F y := by
  exact mlExt_eval_of_affineEach hF y

/-- Lemma R1 + Thm D (Rep), case (S): exact response of a rank-one-letter determinant. -/
theorem shd_lemmaR1 {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ) (U V : κ → n → ℝ)
    (μ : Θ → κ → ℝ) (θ : Θ) :
    shift μ (linDetFn M0 (r1Mat U V)) θ = (M0 + linLift (r1Mat U V) (μ θ)).det - M0.det := by
  exact shift_r1det M0 U V μ θ

/-- Lemma S_k (moment 16, every `k`). -/
theorem shd_lemmaSk {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (μ : Θ → κ → ℝ) (k : ℕ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ (8 * k) K)
    (B : (Fin k → κ) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) ≤
      K * deff B / s ^ 16 := by
  exact wlift_tail16 μ k hK hF B hσ hs

/-- Lemma S_2, sharp form of the notes (moment 8, frame length 8). -/
theorem shd_lemmaS2 {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ (4 * 2) K)
    (B : (Fin 2 → κ) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (μ θ))) ≤ K * deff B / s ^ 8 := by
  exact wlift_tail8 μ 2 hK hF B hσ hs

/-- Thm D, exact response formula grouped by row sets. -/
theorem shd_thmD_rows {n : Type*} [Fintype n] [DecidableEq n] (M0 E : Matrix n n ℝ) :
    (M0 + E).det - M0.det =
      ∑ S ∈ (univ : Finset (Finset n)).filter (fun S => S.Nonempty), (rowPiece M0 E S).det := by
  exact det_sub_rows M0 E

variable {d : ℕ}

/-- Thm D (a): pointwise cofactor-profile bound. -/
theorem shd_thmD_pointwise (M0 : Matrix (Fin d) (Fin d) ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) {β : ℕ → ℝ} (hP : DetProfile M0 β)
    (μ : Θ → κ → ℝ) (θ : Θ) :
    |shift μ (linDetFn M0 A) θ| ≤ profB β d (specNorm (rliftM (linCoef A) (μ θ))) := by
  exact thmD_pointwise M0 A hML hP μ θ

/-- Thm D (b), normalised: `Pr_θ[|ρ| > τ] ≤ K d_eff / s¹⁶` whenever `B(s σ) ≤ τ sd_0`. -/
theorem shd_thmD_mass (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (M0 : Matrix (Fin d) (Fin d) ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) {β : ℕ → ℝ} (hP : DetProfile M0 β)
    (hσ : 0 < sigmaSq (linCoef A)) {s τ : ℝ} (hs : 0 < s)
    (hst : profB β d (s * Real.sqrt (sigmaSq (linCoef A))) ≤ τ * Real.sqrt (nullVar (linDetFn M0 A))) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn M0 A)) < |shift μ (linDetFn M0 A) θ|) ≤
      K * deff (linCoef A) / s ^ 16 := by
  exact thmD_mass μ hK hF M0 A hML hP hσ hs hst

/-- Thm D with rank-one letters, any `M0`, explicit Hadamard profile. -/
theorem shd_thmD_had (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (M0 : Matrix (Fin d) (Fin d) ℝ) (U V : κ → Fin d → ℝ)
    (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {s t : ℝ} (hs : 0 < s)
    (hst : profB (hadBeta M0) d (s * Real.sqrt (sigmaSq (linCoef (r1Mat U V)))) ≤ t) :
    labelFrac (fun θ => t < |shift μ (linDetFn M0 (r1Mat U V)) θ|) ≤
      K * deff (linCoef (r1Mat U V)) / s ^ 16 := by
  exact thmD_mass_had μ hK hF M0 U V hσ hs hst

/-- Cor D1 (homogeneous determinants, multilinear in the data): charge `d_eff (κ/τ)^{16/d}`. -/
theorem shd_corD1 (μ : Θ → κ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K) (hd : 1 ≤ d)
    (A : κ → Matrix (Fin d) (Fin d) ℝ) (hML : AffineEach (fun y => ((0 : Matrix (Fin d) (Fin d) ℝ) + linLift A y).det))
    (hσ : 0 < sigmaSq (linCoef A)) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (linDetFn 0 A)) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn 0 A)) < |shift μ (linDetFn 0 A) θ|) ≤
      K * deff (linCoef A) *
        (Real.sqrt (sigmaSq (linCoef A)) ^ d / (τ * Real.sqrt (nullVar (linDetFn 0 A)))) ^ ((16 : ℝ) / d) := by
  exact thmD_homog μ hK hF hd A hML hσ hτ hv

/-- Cauchy-Binet `det(U D_x Vᵀ)` (inner dimension `|κ|`, fully shared data) is a rank-one-letter determinant. -/
theorem shd_cauchy_binet_diag (Um Vm : Matrix (Fin d) κ ℝ) :
    linDetFn 0 (r1Mat (fun l i => Um i l) (fun l i => Vm i l)) =
      fun x => (Um * diagonal (fun l => sgn (x l)) * Vmᵀ).det := by
  exact linDetFn_diag Um Vm

end Generic

section CB

variable {Θ : Type*} [Fintype Θ]
variable {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] [Fintype R]

/-- Thm CB (sharp form): `det(M1(x) M2(x))`, rank-one letters on disjoint classes, any inner dimension `R`. -/
theorem shd_thmCB (μ : Θ → κ₁ ⊕ κ₂ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K) {j : ℕ} (hj : 1 ≤ j)
    (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e)) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (cbDetFn a b c e)) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (cbDetFn a b c e)) < |shift μ (cbDetFn a b c e) θ|) ≤
      K * deff (cbCoef a b c e) *
        (Real.sqrt (sigmaSq (cbCoef a b c e)) ^ j / (τ * Real.sqrt (nullVar (cbDetFn a b c e)))) ^
          ((8 : ℝ) / j) := by
  exact cb_mass8 μ hK hF hj a b c e hσ hτ hv

/-- `d_eff,2 ≤ j` in Thm CB. -/
theorem shd_thmCB_deff {j : ℕ} (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e)) : deff (cbCoef a b c e) ≤ j := by
  exact cb_deff_le a b c e hσ

end CB

section Chirp

/-- Lemma S_k for the chirp. -/
theorem chirp_shd_lemmaSk {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (B : (Fin k → CIdx m) → Matrix r c ℂ) (hσ : 0 < sigmaSq B) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq B) ≤ specNorm (wliftM B (chirpMean m h θ))) ≤
      (729 * (Cbox8 : ℝ) * h ^ (16 * k) / (m : ℝ) ^ 6) * deff B / s ^ 16 := by
  exact chirp_wlift_tail m hm h k hk B hσ hs

/-- Thm D for the chirp: rank-one letters, any `M0`, Hadamard profile. -/
theorem chirp_shd_thmD_had {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (M0 : Matrix (Fin d) (Fin d) ℝ)
    (U V : CIdx m → Fin d → ℝ) (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {s t : ℝ} (hs : 0 < s)
    (hst : profB (hadBeta M0) d (s * Real.sqrt (sigmaSq (linCoef (r1Mat U V)))) ≤ t) :
    labelFrac (fun θ => t < |shift (chirpMean m h) (linDetFn M0 (r1Mat U V)) θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (linCoef (r1Mat U V)) / s ^ 16 := by
  exact chirp_thmD_had m hm h M0 U V hσ hs hst

/-- Cor D1 for the chirp (rank-one letters, `M0 = 0`). -/
theorem chirp_shd_corD1 {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hd : 1 ≤ d) (U V : CIdx m → Fin d → ℝ)
    (hσ : 0 < sigmaSq (linCoef (r1Mat U V))) {τ : ℝ} (hτ : 0 < τ)
    (hv : 0 < nullVar (linDetFn 0 (r1Mat U V))) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))) <
        |shift (chirpMean m h) (linDetFn 0 (r1Mat U V)) θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (linCoef (r1Mat U V)) *
        (Real.sqrt (sigmaSq (linCoef (r1Mat U V))) ^ d /
          (τ * Real.sqrt (nullVar (linDetFn 0 (r1Mat U V))))) ^ ((16 : ℝ) / d) := by
  exact chirp_thmD_homog m hm h hd U V hσ hτ hv

/-- Thm CB for the chirp (letters split by any bijection `e`): `C_0 h¹⁶ d_eff,2 (κ_2/τ)^{8/j} / N`. -/
theorem chirp_shd_thmCB {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] [Fintype R]
    (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (e : κ₁ ⊕ κ₂ ≃ CIdx m) {j : ℕ} (hj : 1 ≤ j)
    (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e' : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e')) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (cbDetFn a b c e')) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (cbDetFn a b c e')) <
        |shift (fun θ => chirpMean m h θ ∘ e) (cbDetFn a b c e') θ|) ≤
      (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * deff (cbCoef a b c e') *
        (Real.sqrt (sigmaSq (cbCoef a b c e')) ^ j / (τ * Real.sqrt (nullVar (cbDetFn a b c e')))) ^
          ((8 : ℝ) / j) := by
  exact chirp_cb_mass8 m hm h e hj a b c e' hσ hτ hv

end Chirp

end GwExponent.Algebra

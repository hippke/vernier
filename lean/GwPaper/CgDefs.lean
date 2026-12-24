-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cg: shared definitions of the Kac-Rice inequality (no sorry)

Target: `cg_kac_rice` in `GwPaper/CgMain.lean` (frozen):
`P(supStat (obs0 X) ≥ u) ≤ Σ_J faceVol J · riceDensity P X J u`.

## Route (perturbation + area formula; no Rice equality, no Bulinskaya lemma, no Sard)
Fix a path `G = 2F(·, ω)` (C² on `Θ = ℝ³`) with `max_K G ≥ u`, and `ε > 0`.
1. For `z ∈ Q_ε = [-ε, ε]³` (`cgCube ε`) let `θ_z` maximise `G - ⟨z, ·⟩` (`cgDot z`) over the compact box `K`.
   `θ_z = faceEmb J v₀` with `v₀ ∈ faceU J` (open) for some face `J`. The first-order condition along the face gives
   `cgGrad G J θ_z = cgW J z` (`w_i = ⟨z, faceTan J i⟩`), the second-order condition `-(cgHess G J θ_z) ⪰ 0`,
   `|w_i| ≤ (1 + 10⁻⁶) ε` and `G θ_z ≥ u - 1481 ε`. So `v₀ ∈ cgA G J u ε` and
   `cgW J z ∈ Φ_J '' cgA G J u ε` with `Φ_J v = cgGrad G J (faceEmb J v)` (`CgCover`).
2. Hence `Q_ε ⊆ ⋃_J (cgW J)⁻¹ (Φ_J '' A_J)`; slicing (`CgSlice`: `cgW J` is a coordinate projection plus a linear map
   of the other coordinates) gives `(2ε)³ ≤ Σ_J (2ε)^{3-k_J} vol(Φ_J '' A_J)`.
3. Area inequality (Mathlib `addHaar_image_le_lintegral_abs_det_fderiv`, NO injectivity needed):
   `vol(Φ_J '' A_J) ≤ ∫_{A_J} |det DΦ_J|`, `DΦ_J v = cgHess G J (faceEmb J v)` (`CgArea`).
4. Expectation (Tonelli) and stationarity (the law of the jet at `θ` equals that at `0`, from `ca_shift` and the
   Gaussian jet law of `CaMain`): `P(...) ≤ Σ_J faceVol J · (2ε)^{-k_J} E[ρ-integrand at 0]` for every `ε > 0`,
   then `limsup` (`CgLimsup`).

## Definitions of this file
* `faceU J`: open parameter domain of face `J` (so `faceVol J = volume (faceU J)` by definition).
* `cgCube ε`, `cgDot`, `cgW J`: perturbation cube, dot product, perturbation seen along the face tangents.
* `cgGrad G J θ`, `cgHess G J θ`: face gradient and face Hessian of `G : Θ → ℝ` at `θ` (exactly the objects of
  `riceDensity`, at a general point `θ`).
* `cgRiceVal G J u ε θ`: the integrand of `riceDensity` at the point `θ` for the path `G`.
* `cgA G J u ε`: the set of face parameters where the integrand condition holds.
* `cgField X ω`, `cgShift X θ₁`: the 2F path, the translated field.
* `cgRiceInt P X J u ε`, `cgRiceSeq P X J u ε`: inner expectation and the function whose `limsup` is `riceDensity`.
* Jet functionals `cgJ1`, `cgJ2`, `cgJVal`, `cgJGrad`, `cgJHess`, `cgJRice`: the same integrand written as a function of
  the jet vector `jetVec X ω : JetIdx → ℝ` (value, first and second partials of the 4 components at `0`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Faces and perturbations -/

/-- Open parameter domain of the face `J` in its free coordinates. -/
def faceU (J : Face) : Set (FreeIdx J → ℝ) := {v | faceEmb J v ∈ faceRelint J}

/-- The perturbation cube `Q_ε = [-ε, ε]³`. -/
def cgCube (ε : ℝ) : Set Θ := Set.pi univ fun _ => Icc (-ε) ε

/-- Euclidean dot product on `Θ`. -/
def cgDot (z θ : Θ) : ℝ := ∑ c, z c * θ c

/-- The perturbation seen along the face tangents: `w_i = ⟨z, faceTan J i⟩`. -/
def cgW (J : Face) (z : Θ) : FreeIdx J → ℝ := fun i => cgDot z (faceTan J i)

/-! ## Face gradient, face Hessian, Rice integrand at a general point -/

/-- Face gradient of `G` at `θ`: derivatives along the face tangents. -/
def cgGrad (G : Θ → ℝ) (J : Face) (θ : Θ) : FreeIdx J → ℝ := fun i => fderiv ℝ G θ (faceTan J i)

/-- Face Hessian of `G` at `θ` (same index convention as in `riceDensity`). -/
def cgHess (G : Θ → ℝ) (J : Face) (θ : Θ) : Matrix (FreeIdx J) (FreeIdx J) ℝ :=
  fun i j => fderiv ℝ (fun θ' => fderiv ℝ G θ' (faceTan J i)) θ (faceTan J j)

open Classical in
/-- The integrand of `riceDensity` for the path `G` at the point `θ`. -/
def cgRiceVal (G : Θ → ℝ) (J : Face) (u ε : ℝ) (θ : Θ) : ℝ :=
  if (∀ i : FreeIdx J, |fderiv ℝ G θ (faceTan J i)| ≤ (1 + 1 / 10 ^ 6) * ε) ∧ (-(cgHess G J θ)).PosSemidef ∧
      u - 1500 * ε ≤ G θ
    then |(cgHess G J θ).det| else 0

/-- Face parameters at which the Rice condition holds. -/
def cgA (G : Θ → ℝ) (J : Face) (u ε : ℝ) : Set (FreeIdx J → ℝ) :=
  {v | v ∈ faceU J ∧ (∀ i : FreeIdx J, |cgGrad G J (faceEmb J v) i| ≤ (1 + 1 / 10 ^ 6) * ε) ∧
    (-(cgHess G J (faceEmb J v))).PosSemidef ∧ u - 1500 * ε ≤ G (faceEmb J v)}

/-- The 2F path of the field. -/
def cgField {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) : Θ → ℝ := fun θ => twoF (X θ ω)

/-- The translated field `θ ↦ X (θ + θ₁)`. -/
def cgShift {Ω : Type*} (X : Θ → Ω → V4) (θ₁ : Θ) : Θ → Ω → V4 := fun θ => X (θ + θ₁)

/-- Inner expectation of `riceDensity` at level `u`, width `ε`. -/
def cgRiceInt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (J : Face) (u ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε 0) ∂P

/-- The function of `ε` whose `limsup` at `0+` is `riceDensity`. -/
def cgRiceSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (J : Face) (u ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) * cgRiceInt P X J u ε

/-! ## The integrand as a function of the jet -/

/-- Directional first derivative of component `c` along `a`, from the jet. -/
def cgJ1 (j : JetIdx → ℝ) (c : Fin 4) (a : Θ) : ℝ := ∑ k : Fin 3, a k * j (c, Sum.inr (Sum.inl k))

/-- Second derivative `D²X_c[a, b]` of component `c`, from the jet (`a` = first slot of `iteratedFDeriv`). -/
def cgJ2 (j : JetIdx → ℝ) (c : Fin 4) (a b : Θ) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, a k * b l * j (c, Sum.inr (Sum.inr (k, l)))

/-- Value of `2F` from the jet. -/
def cgJVal (j : JetIdx → ℝ) : ℝ := ∑ c : Fin 4, j (c, Sum.inl ()) ^ 2

/-- Face gradient of `2F` from the jet: `∂_i 2F = Σ_c 2 X_c ∂_i X_c`. -/
def cgJGrad (j : JetIdx → ℝ) (J : Face) : FreeIdx J → ℝ := fun i =>
  ∑ c : Fin 4, 2 * j (c, Sum.inl ()) * cgJ1 j c (faceTan J i)

/-- Face Hessian of `2F` from the jet: `H i i' = Σ_c 2 (∂_{i'} X_c ∂_i X_c + X_c D²X_c[t_{i'}, t_i])`. -/
def cgJHess (j : JetIdx → ℝ) (J : Face) : Matrix (FreeIdx J) (FreeIdx J) ℝ := fun i i' =>
  ∑ c : Fin 4, 2 * (cgJ1 j c (faceTan J i') * cgJ1 j c (faceTan J i) +
    j (c, Sum.inl ()) * cgJ2 j c (faceTan J i') (faceTan J i))

open Classical in
/-- The Rice integrand as a function of the jet. -/
def cgJRice (J : Face) (u ε : ℝ) (j : JetIdx → ℝ) : ℝ :=
  if (∀ i : FreeIdx J, |cgJGrad j J i| ≤ (1 + 1 / 10 ^ 6) * ε) ∧ (-(cgJHess j J)).PosSemidef ∧
      u - 1500 * ε ≤ cgJVal j
    then |(cgJHess j J).det| else 0

/-- `riceDensity` is the `limsup` of `cgRiceSeq` (definitional unfolding). -/
theorem cg_riceDensity_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (J : Face) (u : ℝ) :
    riceDensity P X J u = limsup (fun ε => cgRiceSeq P X J u ε) (𝓝[>] 0) := rfl

/-- `faceVol` is the volume of `faceU` (definitional unfolding). -/
theorem cg_faceVol_eq (J : Face) : faceVol J = volume (faceU J) := rfl

end GwPaper.Cr

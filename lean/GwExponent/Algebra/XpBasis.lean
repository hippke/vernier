-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: a balanced orthonormal basis of a segment subspace (package `XpBasis`)

Purpose: the note's Lemma TIL (general segment dimension `R_q`, exponent `∑_q E_q²/(4 R_q (1 - lam E_q/R_q))`) follows
from the one-dimensional version (`xp_stil`) by choosing, in each segment subspace `V`, an orthonormal basis in which
the projected signal `P_V s` has all `R = dim V` coordinates of equal square `‖P_V s‖²/R`: then the one-dimensional
exponent `∑ₖ lam Eₖ²/(4(1 - lam Eₖ))` with `Eₖ = E_q/R_q` is exactly the note's. (The note's proof via the
hypergeometric `₀F₁` bound is thereby avoided.)

* `xp_exists_balanced_basis`: for a subspace `V` of `Sp d` with `R = finrank V` and a vector `s` there is an
  orthonormal family `b : Fin R → Sp d` inside `V` with `‖P_V x‖² = ∑ᵢ ⟪bᵢ, x⟫²` for all `x` and
  `⟪bᵢ, s⟫² = ‖P_V s‖²/R` for all `i`.
  Plan: `e := stdOrthonormalBasis ℝ V` (an `OrthonormalBasis (Fin R) ℝ V`). If `P_V s = 0`, take `bᵢ = eᵢ`
  (all coordinates `⟪eᵢ, s⟫ = ⟪eᵢ, P_V s⟫ = 0`). Otherwise let `w := P_V s / ‖P_V s‖ ∈ V` and
  `f := (√R)⁻¹ • ∑ᵢ eᵢ ∈ V`, both unit vectors (`R ≥ 1` since `V ≠ ⊥`). Let `ρ : V ≃ₗᵢ[ℝ] V` be the reflection
  `reflection (ℝ ∙ (f - w))ᗮ` inside `V` (identity if `f = w`); `reflection_sub` (Projection/Reflection.lean)
  gives `ρ f = w`. Put `bᵢ := (ρ eᵢ : Sp d)`. Orthonormal: `ρ` is an isometry and the subtype is isometric
  (`OrthonormalBasis.orthonormal`, `Orthonormal.comp_linearIsometry`/`LinearIsometryEquiv`). Parseval:
  `‖P_V x‖² = ∑ᵢ ⟪bᵢ, P_V x⟫²` (`OrthonormalBasis.sum_inner_mul_inner`/`OrthonormalBasis.sum_sq_norm_inner_right`
  for the basis `e.map ρ` of `V`), and `⟪bᵢ, P_V x⟫ = ⟪bᵢ, x⟫` (`Submodule.inner_starProjection_left_eq_right`
  or `starProjection_inner_eq…`, `bᵢ ∈ V`). Balanced: `⟪bᵢ, s⟫ = ⟪bᵢ, P_V s⟫ = ‖P_V s‖ ⟪ρ eᵢ, ρ f⟫ =
  ‖P_V s‖ ⟪eᵢ, f⟫ = ‖P_V s‖/√R` (`LinearIsometryEquiv.inner_map_map`, `orthonormal` expansion of `⟪eᵢ, ∑ eⱼ⟫`);
  square it (`Real.sq_sqrt`).
-/

namespace GwExponent.Algebra

open GwExponent Submodule

/-- Core of `xp_exists_balanced_basis`, on the subspace `V` itself: an orthonormal basis of `V` whose
inner products with `w ∈ V` are all equal to `‖w‖/√R`. -/
private lemma exists_balanced_basis_aux {d : ℕ} (V : Submodule ℝ (Sp d)) (w : V) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i, inner ℝ (e i) w ^ 2 = ‖w‖ ^ 2 / Module.finrank ℝ V := by
  set R := Module.finrank ℝ V with hR
  let e : OrthonormalBasis (Fin R) ℝ V := stdOrthonormalBasis ℝ V
  by_cases hR0 : R = 0
  · refine ⟨e, fun i => ?_⟩
    exact (Fin.elim0 (hR0 ▸ i))
  have hRpos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR0
  -- the balanced unit vector `f`
  let c : EuclideanSpace ℝ (Fin R) := WithLp.toLp 2 (fun _ => (Real.sqrt R)⁻¹)
  let f : V := e.repr.symm c
  have hfn : ‖f‖ = 1 := by
    have h1 : ‖f‖ ^ 2 = 1 := by
      have : ‖f‖ = ‖c‖ := LinearIsometryEquiv.norm_map _ _
      rw [this, EuclideanSpace.norm_sq_eq]
      simp [c, inv_pow, Real.sq_sqrt hRpos.le]
      field_simp
    have h0 : 0 ≤ ‖f‖ := norm_nonneg _
    nlinarith
  have hef : ∀ i, inner ℝ (e i) f = (Real.sqrt R)⁻¹ := by
    intro i
    rw [← OrthonormalBasis.repr_apply_apply]
    simp [f, c]
  -- the reflection sending `‖w‖ • f` to `w`
  have hnorm : ‖‖w‖ • f‖ = ‖w‖ := by
    rw [norm_smul, hfn, norm_norm, mul_one]
  let ρ : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (‖w‖ • f - w))ᗮ
  have hρ : ρ (‖w‖ • f) = w := Submodule.reflection_sub hnorm
  refine ⟨e.map ρ, fun i => ?_⟩
  have h1 : inner ℝ (e.map ρ i) w = ‖w‖ * (Real.sqrt R)⁻¹ := by
    calc inner ℝ (e.map ρ i) w = inner ℝ (ρ (e i)) (ρ (‖w‖ • f)) := by
          rw [OrthonormalBasis.map_apply, hρ]
      _ = ‖w‖ * (Real.sqrt R)⁻¹ := by
          rw [LinearIsometryEquiv.inner_map_map]
          exact (inner_smul_right (𝕜 := ℝ) (e i) f ‖w‖).trans (by rw [hef])
  rw [h1, mul_pow, inv_pow, Real.sq_sqrt hRpos.le, div_eq_mul_inv]

theorem xp_exists_balanced_basis {d : ℕ} (V : Submodule ℝ (Sp d)) (s : Sp d) :
    ∃ b : Fin (Module.finrank ℝ V) → Sp d, Orthonormal ℝ b ∧ (∀ i, b i ∈ V) ∧
      (∀ x, ‖V.starProjection x‖ ^ 2 = ∑ i, inner ℝ (b i) x ^ 2) ∧
      ∀ i, inner ℝ (b i) s ^ 2 = ‖V.starProjection s‖ ^ 2 / Module.finrank ℝ V := by
  obtain ⟨e, he⟩ := exists_balanced_basis_aux V (V.orthogonalProjectionOnto s)
  have hP : ∀ x, ‖V.starProjection x‖ = ‖V.orthogonalProjectionOnto x‖ := fun x => rfl
  refine ⟨fun i => (e i : Sp d), ?_, fun i => (e i).2, ?_, ?_⟩
  · exact e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  · intro x
    rw [hP, ← e.sum_sq_norm_inner_right (V.orthogonalProjectionOnto x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : inner ℝ (e i) (V.orthogonalProjectionOnto x) = inner ℝ ((e i : V) : Sp d) x := by
      show inner ℝ ((e i : V) : Sp d) (V.starProjection _) = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (e i).2]
    rw [this, Real.norm_eq_abs, sq_abs]
  · intro i
    have : inner ℝ (e i) (V.orthogonalProjectionOnto s) = inner ℝ ((e i : V) : Sp d) s := by
      show inner ℝ ((e i : V) : Sp d) (V.starProjection _) = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (e i).2]
    show inner ℝ ((e i : V) : Sp d) s ^ 2 = ‖V.orthogonalProjectionOnto s‖ ^ 2 / _
    rw [← this]
    exact he i

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Finite support and length scaling of word series (package `HankelScale`)

* A word series supported on words of length `≤ D` has a finite-dimensional residual span.
* Scaling by `k₀^{-|I|}` (`k₀ ≠ 0`) keeps the support and the Hankel rank ("diagonal scaling by length keeps
  the Hankel rank").
* Norm of the scaled series under a degree-wise norm bound (used for Thm 2.1's `‖g'‖ ≤ √2 n^{3B/2} σ`).

Source: LOWER.md Thm 2.1, proof, first sentence.

Proof plan.
1. `residualSpan_fd`: `res g I = 0` for `|I| > D` (`SupportedLen`, `List.length_append`); the set of words of
   length `≤ D` is finite (`List.finite_length_le` or the image of `Σ j ≤ D, Fin j → ι` under `List.ofFn`), so
   `Set.range (res g)` is finite (`Set.Finite.subset`); `FiniteDimensional.span_of_finite`.
2. `hankelRank_scaleLen`: the linear equivalence `T v = (J ↦ v J / k₀^{|J|})` of `List ι → ℝ`
   (`LinearEquiv` built by hand, inverse multiplies by `k₀^{|J|}`) satisfies
   `res (scaleLen k₀ g) I = k₀^{-|I|} • T (res g I)` (`List.length_append`, `pow_add`); so
   `residualSpan (scaleLen k₀ g) = (residualSpan g).map T` (`Submodule.span_image`,
   `Submodule.span_smul_eq`-type lemma for nonzero scalars per generator: `Submodule.span_le` both ways),
   `LinearEquiv.finrank_map_eq`.
3. `normSqUpTo_scaleLen_le`: `lenNormSq (scaleLen k₀ g) j = k₀^{-2j} lenNormSq g j ≤ A² σ²`
   (`List.length_ofFn`, `Finset.sum_div`), sum over `j ≤ D`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaling by `k₀^{-|I|}` keeps the support: `g' I = g I / k₀^|I|` vanishes wherever `g` does. -/
theorem supportedLen_scaleLen (g : List ι → ℝ) (D : ℕ) (k0 : ℝ) (h : SupportedLen g D) :
    SupportedLen (scaleLen k0 g) D := by
  intro I hI
  simp [scaleLen, h I hI]

/-- A word series supported on words of length `≤ D` has finitely many distinct residuals: the residual of
a word longer than `D` is zero, and there are finitely many words of length `≤ D`. -/
theorem residualSpan_fd (g : List ι → ℝ) (D : ℕ) (h : SupportedLen g D) :
    FiniteDimensional ℝ (residualSpan g) := by
  have hfin : {I : List ι | I.length ≤ D}.Finite := List.finite_length_le ι D
  have hfin' : (insert (0 : List ι → ℝ) (res g '' {I : List ι | I.length ≤ D})).Finite :=
    (hfin.image (res g)).insert 0
  have hsub : Set.range (res g) ⊆ insert (0 : List ι → ℝ) (res g '' {I : List ι | I.length ≤ D}) := by
    rintro _ ⟨I, rfl⟩
    by_cases hI : I.length ≤ D
    · exact Set.mem_insert_of_mem _ ⟨I, hI, rfl⟩
    · have hzero : res g I = 0 := by
        funext J
        apply h
        simp only [List.length_append]
        omega
      rw [hzero]
      exact Set.mem_insert _ _
  exact FiniteDimensional.span_of_finite ℝ (hfin'.subset hsub)

/-- Linear automorphism `v ↦ (J ↦ v J / k₀^|J|)` of word series (`k₀ ≠ 0`). -/
private noncomputable def scaleEquiv (k0 : ℝ) (hk0 : k0 ≠ 0) : (List ι → ℝ) ≃ₗ[ℝ] (List ι → ℝ) where
  toFun := fun v J => v J / k0 ^ J.length
  invFun := fun v J => v J * k0 ^ J.length
  map_add' := fun v w => by
    funext J
    simp only [Pi.add_apply]
    ring
  map_smul' := fun c v => by
    funext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv := fun v => by
    funext J
    simp only
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hk0)]
  right_inv := fun v => by
    funext J
    simp only
    rw [mul_div_assoc, div_self (pow_ne_zero _ hk0), mul_one]

/-- Pointwise formula for `scaleEquiv`. -/
private lemma scaleEquiv_apply (k0 : ℝ) (hk0 : k0 ≠ 0) (v : List ι → ℝ) (J : List ι) :
    scaleEquiv k0 hk0 v J = v J / k0 ^ J.length := rfl

/-- Residuals of the scaled series: `res (scaleLen k₀ g) I = k₀^{-|I|} • T (res g I)` with `T = scaleEquiv`. -/
private lemma res_scaleLen (g : List ι → ℝ) (k0 : ℝ) (hk0 : k0 ≠ 0) (I : List ι) :
    res (scaleLen k0 g) I = (k0 ^ I.length)⁻¹ • scaleEquiv k0 hk0 (res g I) := by
  funext J
  simp only [res, scaleLen, scaleEquiv_apply, List.length_append, Pi.smul_apply, smul_eq_mul, pow_add]
  field_simp

/-- Two families of vectors related by nonzero scalars span the same submodule. -/
private lemma span_range_eq_of_smul {α : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b : α → M) (c : α → ℝ) (hc : ∀ i, c i ≠ 0) (h : ∀ i, a i = c i • b i) :
    Submodule.span ℝ (Set.range a) = Submodule.span ℝ (Set.range b) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hb : b i = (c i)⁻¹ • a i := by
      rw [h i, smul_smul, inv_mul_cancel₀ (hc i), one_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The residual space of the scaled series is the image of the residual space under `scaleEquiv`. -/
private lemma residualSpan_scaleLen (g : List ι → ℝ) (k0 : ℝ) (hk0 : k0 ≠ 0) :
    residualSpan (scaleLen k0 g) = (residualSpan g).map (scaleEquiv k0 hk0).toLinearMap := by
  unfold residualSpan
  rw [span_range_eq_of_smul (res (scaleLen k0 g)) (fun I => scaleEquiv k0 hk0 (res g I))
    (fun I => (k0 ^ I.length)⁻¹) (fun I => inv_ne_zero (pow_ne_zero _ hk0)) (res_scaleLen g k0 hk0)]
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Diagonal scaling by length keeps the Hankel rank: the scaling is a linear automorphism of the
ambient space that maps the residual space onto the scaled residual space. -/
theorem hankelRank_scaleLen (g : List ι → ℝ) (D : ℕ) (h : SupportedLen g D) {k0 : ℝ} (hk0 : k0 ≠ 0) :
    hankelRank (scaleLen k0 g) = hankelRank g := by
  unfold hankelRank
  rw [residualSpan_scaleLen g k0 hk0]
  exact LinearEquiv.finrank_map_eq (scaleEquiv k0 hk0) (residualSpan g)

theorem normSqUpTo_scaleLen_le (g : List ι → ℝ) (D : ℕ) {k0 A σ2 : ℝ} (hk0 : 0 < k0)
    (hg : ∀ j, lenNormSq g j ≤ (A * k0 ^ j) ^ 2 * σ2) :
    normSqUpTo (scaleLen k0 g) D ≤ ((D : ℝ) + 1) * A ^ 2 * σ2 := by
  -- each degree contributes at most `A² σ2`
  have hterm : ∀ j, lenNormSq (scaleLen k0 g) j ≤ A ^ 2 * σ2 := by
    intro j
    have e : lenNormSq (scaleLen k0 g) j = lenNormSq g j / (k0 ^ j) ^ 2 := by
      simp [lenNormSq, scaleLen, div_pow, Finset.sum_div]
    have hpos : 0 < (k0 ^ j) ^ 2 := pow_pos (pow_pos hk0 j) 2
    rw [e, div_le_iff₀ hpos]
    calc lenNormSq g j ≤ (A * k0 ^ j) ^ 2 * σ2 := hg j
      _ = A ^ 2 * σ2 * (k0 ^ j) ^ 2 := by ring
  unfold normSqUpTo
  calc ∑ j ∈ range (D + 1), lenNormSq (scaleLen k0 g) j
      ≤ ∑ _j ∈ range (D + 1), A ^ 2 * σ2 := Finset.sum_le_sum (fun j _ => hterm j)
    _ = ((D : ℝ) + 1) * A ^ 2 * σ2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

end GwExponent.Algebra

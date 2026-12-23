-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValSplit
import GwExponent.Algebra.ValCompSum

/-!
# Lemmas 1-2 of VALIANT.md: component response and support counting (package `ValCSLarge`)

Statements.
* `sum_tset_mem_sq`: `∑_{S : tset S ∈ 𝒰} (∏_{i∈S} μ_i)² = ∑_{U∈𝒰} ∏_{l∈U} ρ_l(μ)` with
  `ρ_l = timeWeight μ l = μ_{l0}² + μ_{l1}² + μ_{l0}² μ_{l1}²`.
* `shift_restrictW_sq_le` (Lemmas 1 + 2 combined): if every non-zero Walsh set `S ≠ ∅` of `f` with `P S`
  touches a time set in `𝒰`, then
  `(E_θ f^P - E₀ f^P)² ≤ Var₀(f^P) · ∑_{U∈𝒰} ∏_{l∈U} ρ_l(μ_θ)`,  `f^P = restrictW P f`.
  (VALIANT.md bounds `ρ_l ≤ r²` afterwards; here the bound stays in product form, so no hypothesis on
  `μ` is needed. One Cauchy-Schwarz over all Walsh sets replaces "Lemma 1 per component, then Lemma 2".)

Source: VALIANT.md 3.2, Lemma 1 and Lemma 2.

Proof plan.
1. `sum_tset_mem_sq`: `(∏ μ)² = ∏ μ²` (`Finset.prod_pow`); split the filter by the value of `tset`
   (`Finset.sum_fiberwise_of_maps_to` with `g = tset`, maps into `𝒰` by the filter condition; the fibre over
   `U` is `filter (tset S = U)`: `Finset.filter_filter`, and `tset S = U → (tset S ∈ 𝒰 ↔ U ∈ 𝒰)`);
   each fibre by `sum_tset_eq_prod` (ValCompSum) with `y = μ²`; unfold `timeWeight`.
2. `shift_restrictW_sq_le`: `shift_restrictW` (ValSplit) writes the shift as `∑_{S ∈ 𝒯₀} a_S b_S`,
   `𝒯₀ = filter (Nonempty ∧ P)`, `a_S = f̂(S)`, `b_S = ∏_{i∈S} μ_{θ,i}`. Restrict to
   `𝒯 = 𝒯₀.filter (f̂(S) ≠ 0)` (`Finset.sum_filter_ne_zero`). Cauchy-Schwarz
   `Finset.sum_mul_sq_le_sq_mul_sq 𝒯 a b`: `(∑ a b)² ≤ (∑_𝒯 a²)(∑_𝒯 b²)`.
   `∑_𝒯 a² ≤ ∑_{𝒯₀} a² = nullVar (restrictW P f)` (`nullVar_restrictW`, subset, `sq_nonneg`).
   `𝒯 ⊆ filter (tset S ∈ 𝒰)` by `hsupp`, so `∑_𝒯 b² ≤ ∑_{tset S ∈ 𝒰} b²` (`Finset.sum_le_sum_of_subset_of_nonneg`)
   `= ∑_{U∈𝒰} ∏ ρ_l` (step 1). Combine with `mul_le_mul` (`nullVar_nonneg` from Walsh.lean, sums `≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] [DecidableEq L] {Θ : Type*} [Fintype Θ]

theorem sum_tset_mem_sq (y : L × Fin 2 → ℝ) (𝒰 : Finset (Finset L)) :
    ∑ S ∈ (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S ∈ 𝒰), (∏ i ∈ S, y i) ^ 2 =
      ∑ U ∈ 𝒰, ∏ l ∈ U, timeWeight y l := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S ∈ 𝒰),
      tset S ∈ 𝒰 := fun S hS => (Finset.mem_filter.1 hS).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hfib : ((univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S ∈ 𝒰)).filter
      (fun S => tset S = U) = (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S = U) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hU, h⟩⟩
  rw [hfib]
  simp only [← Finset.prod_pow]
  rw [sum_tset_eq_prod (fun i => y i ^ 2) U]
  simp only [timeWeight]

theorem shift_restrictW_sq_le (μ : Θ → L × Fin 2 → ℝ) (f : (L × Fin 2 → Bool) → ℝ)
    (P : Finset (L × Fin 2) → Prop) [DecidablePred P] (𝒰 : Finset (Finset L))
    (hsupp : ∀ S : Finset (L × Fin 2), S.Nonempty → P S → walsh f S ≠ 0 → tset S ∈ 𝒰) (θ : Θ) :
    shift μ (restrictW P f) θ ^ 2 ≤
      nullVar (restrictW P f) * ∑ U ∈ 𝒰, ∏ l ∈ U, timeWeight (μ θ) l := by
  -- the nonzero components of `restrictW P f`: sets `S` with `S ≠ ∅`, `P S`, `f̂(S) ≠ 0`
  have hshift : shift μ (restrictW P f) θ =
      ∑ S ∈ ((univ : Finset (Finset (L × Fin 2))).filter (fun S => S.Nonempty ∧ P S)).filter
        (fun S => walsh f S ≠ 0), walsh f S * ∏ i ∈ S, μ θ i := by
    rw [shift_restrictW]
    exact (Finset.sum_filter_of_ne (p := fun S => walsh f S ≠ 0)
      fun S _ hne h0 => hne (by simp [h0])).symm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (((univ : Finset (Finset (L × Fin 2))).filter (fun S => S.Nonempty ∧ P S)).filter
      (fun S => walsh f S ≠ 0))
    (fun S => walsh f S) (fun S => ∏ i ∈ S, μ θ i)
  -- Lemma 2 side: the squared shifts `(∏ μ)²` of the nonzero components lie in the support `𝒰`
  have h1 : ∑ S ∈ ((univ : Finset (Finset (L × Fin 2))).filter (fun S => S.Nonempty ∧ P S)).filter
      (fun S => walsh f S ≠ 0), walsh f S ^ 2 ≤ nullVar (restrictW P f) := by
    rw [nullVar_restrictW]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => sq_nonneg _
  have h2 : ∑ S ∈ ((univ : Finset (Finset (L × Fin 2))).filter (fun S => S.Nonempty ∧ P S)).filter
      (fun S => walsh f S ≠ 0), (∏ i ∈ S, μ θ i) ^ 2 ≤
      ∑ U ∈ 𝒰, ∏ l ∈ U, timeWeight (μ θ) l := by
    rw [← sum_tset_mem_sq (μ θ) 𝒰]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact hsupp S hS.1.1 hS.1.2 hS.2
    · intro i _ _
      exact sq_nonneg _
  rw [hshift]
  exact le_trans hCS
    (mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (nullVar_nonneg _))

end GwExponent.Algebra

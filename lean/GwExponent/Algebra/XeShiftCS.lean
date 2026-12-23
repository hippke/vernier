-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.CutProdFactor

/-!
# The response of a function of few letters is small (package `XeShiftCS`)

Statements (generic: finite letters `ι`, finite labels `Θ`, any means `μ`).
* `shift_eq_sum_of_depOn`: if `f` depends only on `A` then
  `shift μ f θ = ∑_{S ⊆ A, S ≠ ∅} f̂(S) ∏_{i ∈ S} μ_θ(i)`.
* `sum_sq_prod_eq`: `∑_{S ⊆ A, S ≠ ∅} (∏_{i ∈ S} v_i)² = ∏_{i ∈ A} (1 + v_i²) - 1`.
* `shift_sq_le_of_depOn`: if `f` depends only on `A` then
  `shift μ f θ ² ≤ nullVar f · (∏_{i ∈ A} (1 + μ_θ(i)²) - 1)`.

Source: standard (Cauchy-Schwarz in the Walsh basis; the bound is attained by the likelihood ratio restricted to `A`,
checked numerically in `check_cs.py`). Item 4 of the brief.

Proof plan.
* `shift_eq_sum_of_depOn`: `unfold shift`; `rw [mlExt_eq_walsh, mlExt_eq_walsh, ← Finset.sum_sub_distrib]`; each term is
  `walsh f S * (∏_{S} μ θ i - ∏_{S} (0 : ι → ℝ) i)`. Then `Finset.sum_subset` (the filter is a subset of `univ`) with:
  outside the filter either `S = ∅` (both products are `1`, `prod_empty`, term `0`) or `¬ S ⊆ A`
  (`walsh_eq_zero_of_depOn hA`, term `0`); inside, `S` nonempty so `∏_{i ∈ S} 0 = 0` (`Finset.prod_eq_zero` with
  `Pi.zero_apply`), term `walsh f S * ∏ μ θ i`.
* `sum_sq_prod_eq`: `Finset.prod_one_add` (`∏_{i ∈ A} (1 + v_i²) = ∑_{T ⊆ A} ∏_{i ∈ T} v_i²`) and `Finset.prod_pow`
  (`(∏ v)² = ∏ v²`); the filter `A.powerset.filter Nonempty = A.powerset.erase ∅` (`ext`, `Finset.nonempty_iff_ne_empty`);
  `Finset.sum_erase_eq_sub (Finset.empty_mem_powerset A)`; the `∅` term is `1` (`prod_empty`).
* `shift_sq_le_of_depOn`: rewrite with `shift_eq_sum_of_depOn`; `Finset.sum_mul_sq_le_sq_mul_sq` gives
  `≤ (∑ f̂(S)²) (∑ (∏ μ)²)` over the filter. First factor `≤ nullVar f`: `nullVar_eq_sum_walsh` and
  `Finset.sum_le_sum_of_subset_of_nonneg` (filter of `A.powerset` ⊆ filter of `univ`; terms `sq_nonneg`). Second factor
  `= ∏ (1 + μ²) - 1` by `sum_sq_prod_eq`, and it is `≥ 0` (sum of squares). `mul_le_mul_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The Walsh expansion of a function of the letters `A` only runs over nonempty `S ⊆ A`:
the coefficients with `S ⊄ A` vanish, and the constant term cancels in `ΔF`. -/
theorem shift_eq_sum_of_depOn (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {A : Finset ι} (hA : DepOn A f) (θ : Θ) :
    shift μ f θ = ∑ S ∈ A.powerset.filter (fun S => S.Nonempty), walsh f S * ∏ i ∈ S, μ θ i := by
  unfold shift
  rw [mlExt_eq_walsh, mlExt_eq_walsh, ← Finset.sum_sub_distrib]
  have hsub : A.powerset.filter (fun S => S.Nonempty) ⊆ (univ : Finset (Finset ι)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨_, hne⟩ := Finset.mem_filter.1 hS
    obtain ⟨i, hi⟩ := hne
    have h0 : ∏ j ∈ S, (0 : ι → ℝ) j = 0 := Finset.prod_eq_zero hi (by simp)
    rw [h0, mul_zero, sub_zero]
  · intro S _ hS
    by_cases hne : S.Nonempty
    · have hnot : ¬ S ⊆ A := fun hsA => hS (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsA, hne⟩)
      rw [walsh_eq_zero_of_depOn hA hnot, zero_mul, zero_mul, sub_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp

/-- Sum of squares of all nonempty products over subsets of `A`: `∑_{S ⊆ A, S ≠ ∅} (∏_{i∈S} vᵢ)² = ∏_{i∈A}(1 + vᵢ²) - 1`. -/
theorem sum_sq_prod_eq (v : ι → ℝ) (A : Finset ι) :
    ∑ S ∈ A.powerset.filter (fun S => S.Nonempty), (∏ i ∈ S, v i) ^ 2 = ∏ i ∈ A, (1 + v i ^ 2) - 1 := by
  have hfilt : A.powerset.filter (fun S => S.Nonempty) = A.powerset.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.ne_empty_iff_nonempty.2 h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, Finset.ne_empty_iff_nonempty.1 h1⟩
  have hsq : ∀ S : Finset ι, (∏ i ∈ S, v i) ^ 2 = ∏ i ∈ S, v i ^ 2 :=
    fun S => (Finset.prod_pow S 2 v).symm
  have hexp : ∏ i ∈ A, (1 + v i ^ 2) = ∑ S ∈ A.powerset, ∏ i ∈ S, v i ^ 2 :=
    Finset.prod_one_add A
  rw [hfilt]
  simp only [hsq]
  rw [hexp, Finset.sum_erase_eq_sub (Finset.empty_mem_powerset A), Finset.prod_empty]

/-- Cauchy-Schwarz in the Walsh basis: the response of a function of the letters `A` is bounded by its
null variance times the spread `∏_{i∈A}(1 + μ_θ(i)²) - 1`. -/
theorem shift_sq_le_of_depOn (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {A : Finset ι} (hA : DepOn A f) (θ : Θ) :
    shift μ f θ ^ 2 ≤ nullVar f * (∏ i ∈ A, (1 + μ θ i ^ 2) - 1) := by
  set T := A.powerset.filter (fun S => S.Nonempty) with hT
  have hX : 0 ≤ ∏ i ∈ A, (1 + μ θ i ^ 2) - 1 := by
    rw [← sum_sq_prod_eq]
    exact Finset.sum_nonneg fun S _ => sq_nonneg _
  have hcoef : ∑ S ∈ T, walsh f S ^ 2 ≤ nullVar f := by
    rw [nullVar_eq_sum_walsh]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => sq_nonneg _)
    intro S hS
    obtain ⟨_, hne⟩ := Finset.mem_filter.1 hS
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
  rw [shift_eq_sum_of_depOn μ f hA θ]
  calc (∑ S ∈ T, walsh f S * ∏ i ∈ S, μ θ i) ^ 2
      ≤ (∑ S ∈ T, walsh f S ^ 2) * ∑ S ∈ T, (∏ i ∈ S, μ θ i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq T _ _
    _ = (∑ S ∈ T, walsh f S ^ 2) * (∏ i ∈ A, (1 + μ θ i ^ 2) - 1) := by
        rw [hT, sum_sq_prod_eq]
    _ ≤ nullVar f * (∏ i ∈ A, (1 + μ θ i ^ 2) - 1) :=
        mul_le_mul_of_nonneg_right hcoef hX

end GwExponent.Algebra

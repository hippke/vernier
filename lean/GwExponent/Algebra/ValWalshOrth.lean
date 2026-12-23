-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValDefs

/-!
# Orthogonality of characters, linearity of `walsh` (package `ValWalshOrth`)

Statements. For a finite index type `ι`:
* `nullLaw x = (1/2)^|ι|`;
* `∑ₓ χ_S(x) = 0` for `S ≠ ∅`;
* `walsh (χ_T) S = [S = T]`, hence `walsh (ofCoef a) S = a S` (Walsh inversion);
* `walsh` is linear: sums, scalar multiples, constants (`walsh (const κ) S = κ [S = ∅]`).

Source: VALIANT.md sect. 3.2 (Hoeffding decomposition = grouping of Walsh coefficients); standard Fourier
analysis on the cube. (Part A's `Walsh.lean` proves the same facts privately; they are re-stated here
because part B needs them by name.)

Proof plan.
1. `nullLaw_eq`: unfold `nullLaw`, `prodLaw`; each factor is `(1 + 0 * sgn _)/2 = 1/2`
   (`zero_mul`, `add_zero`), `Finset.prod_const`, `Finset.card_univ`.
2. `chi_eq_prod_ite`: `chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1)` (`Finset.prod_ite_mem`,
   `Finset.univ_inter`, or `Finset.prod_filter` with `Finset.filter_mem_eq_inter`). (Private helper.)
3. `sum_chi_eq_zero`: by step 2 and `Fintype.prod_sum` (`∑_{x : ι → Bool} ∏ᵢ gᵢ (x i) = ∏ᵢ ∑_b gᵢ b`,
   read right to left); for `i ∈ S` the factor is `sgn true + sgn false = 1 + (-1) = 0`
   (`Finset.prod_eq_zero` with `hS.choose_spec`).
4. `walsh_chi`: `walsh (chi T) S = ∑ₓ 2^{-|ι|} χ_T(x) χ_S(x)`. Write the product as
   `∏ᵢ gᵢ(xᵢ)` with `gᵢ b = (if i ∈ T then sgn b else 1) * (if i ∈ S then sgn b else 1)`
   (`Finset.prod_mul_distrib`), swap with `Fintype.prod_sum`; `∑_b gᵢ b = 2` if `(i ∈ T ↔ i ∈ S)`
   (`sgn b * sgn b = 1`, check by `cases b <;> simp [sgn]`), else `0`. If `S = T` all factors are `2`
   and `2^{-|ι|} 2^{|ι|} = 1`; else some `i ∈ S ∆ T` gives `0` (`Finset.ext_iff`, `not_forall`).
5. `walsh_add`, `walsh_smul`, `walsh_sum`: unfold `walsh`, `expect`; `Finset.sum_add_distrib`,
   `Finset.mul_sum`, `Finset.sum_comm`, `ring`.
6. `walsh_const`: `walsh (fun _ => κ) S = κ · walsh (chi ∅) S` since `chi ∅ = 1` (`Finset.prod_empty`);
   then step 4 with `T = ∅`.
7. `walsh_ofCoef`: `ofCoef a = ∑_T a T • chi T` pointwise; `walsh_sum`, `walsh_smul`, `walsh_chi`,
   `Finset.sum_ite_eq'`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `sgn b * sgn b = 1`. -/
private lemma vwo_sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- The fair law is the constant `(1/2)^{|ι|}`. -/
private lemma vwo_nullLaw_const (x : ι → Bool) : nullLaw x = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp [nullLaw, prodLaw, Finset.prod_const, Finset.card_univ]

/-- Character as a product over all coordinates: `χ_S(x) = ∏ᵢ (if i ∈ S then sgn xᵢ else 1)`. -/
private lemma vwo_chi_eq_prod_ite (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  unfold chi
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Orthogonality sum: `∑ₓ χ_T(x) χ_S(x) = 2^{|ι|}` if `S = T`, else `0`. -/
private lemma vwo_sum_chi_mul (S T : Finset ι) :
    ∑ x : ι → Bool, chi T x * chi S x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  -- the summand is a product over coordinates of a function of one bit
  have h1 : ∀ x : ι → Bool, chi T x * chi S x
      = ∏ i, ((if i ∈ T then sgn (x i) else 1) * (if i ∈ S then sgn (x i) else 1)) := by
    intro x
    rw [vwo_chi_eq_prod_ite T x, vwo_chi_eq_prod_ite S x, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  -- swap product and sum (`Fintype.prod_sum`), one-bit sums are 2 or 0
  let g : ι → Bool → ℝ := fun i b => (if i ∈ T then sgn b else 1) * (if i ∈ S then sgn b else 1)
  have h2 : ∑ x : ι → Bool, ∏ i, g i (x i) = ∏ i, ∑ b : Bool, g i b :=
    (Fintype.prod_sum g).symm
  rw [show (∑ x : ι → Bool, ∏ i, ((if i ∈ T then sgn (x i) else 1) *
      (if i ∈ S then sgn (x i) else 1))) = ∑ x : ι → Bool, ∏ i, g i (x i) from rfl, h2]
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have hfac : ∀ i, ∑ b : Bool, g i b = 2 := by
      intro i
      by_cases hi : i ∈ S <;> simp [g, Fintype.sum_bool, hi, sgn]
      norm_num
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ]
  · rw [if_neg hST]
    -- some coordinate lies in exactly one of S, T
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ S) := by
      by_contra hc
      push_neg at hc
      exact hST (Finset.ext fun i => by
        have := hc i
        tauto)
    have hzero : ∑ b : Bool, g i b = 0 := by
      by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S
      · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hi
      · simp [g, Fintype.sum_bool, h1, h2, sgn]
      · simp [g, Fintype.sum_bool, h1, h2, sgn]
      · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

/-- Walsh coefficient of a character: `walsh (χ_T) S = ∑ₓ 2^{-|ι|} χ_T(x) χ_S(x)`. -/
private lemma vwo_walsh_eq_sum (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh f S = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, f x * chi S x := by
  unfold walsh GwExponent.Streaming.expect
  simp only [vwo_nullLaw_const, Finset.mul_sum]

/-- Constant function: `chi ∅ = 1`. -/
private lemma vwo_chi_empty (x : ι → Bool) : chi (∅ : Finset ι) x = 1 := by
  simp [chi]

theorem nullLaw_eq (x : ι → Bool) : nullLaw x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [vwo_nullLaw_const, one_div, inv_pow]

theorem sum_chi_eq_zero {S : Finset ι} (hS : S.Nonempty) : ∑ x : ι → Bool, chi S x = 0 := by
  have h := vwo_sum_chi_mul (ι := ι) S ∅
  rw [if_neg hS.ne_empty] at h
  simpa [vwo_chi_empty] using h

theorem walsh_chi (S T : Finset ι) : walsh (chi T) S = if S = T then 1 else 0 := by
  rw [vwo_walsh_eq_sum, vwo_sum_chi_mul]
  split_ifs
  · field_simp
  · simp

theorem walsh_add (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => f x + g x) S = walsh f S + walsh g S := by
  unfold walsh GwExponent.Streaming.expect
  simp only [add_mul, mul_add, Finset.sum_add_distrib]

theorem walsh_smul (r : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => r * f x) S = r * walsh f S := by
  unfold walsh GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem walsh_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => ∑ a ∈ s, F a x) S = ∑ a ∈ s, walsh (F a) S := by
  unfold walsh GwExponent.Streaming.expect
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem walsh_const (κ : ℝ) (S : Finset ι) :
    walsh (fun _ => κ) S = if S = ∅ then κ else 0 := by
  have h : walsh (fun _ => κ) S = κ * walsh (chi ∅) S := by
    unfold walsh GwExponent.Streaming.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [vwo_chi_empty]
    ring
  rw [h, walsh_chi]
  split_ifs <;> simp

theorem walsh_ofCoef (a : Finset ι → ℝ) (S : Finset ι) : walsh (ofCoef a) S = a S := by
  have h := walsh_sum (ι := ι) (Finset.univ : Finset (Finset ι)) (fun T x => a T * chi T x) S
  have hs : ofCoef a = fun x => ∑ T ∈ (Finset.univ : Finset (Finset ι)), a T * chi T x := rfl
  rw [hs, h]
  simp only [walsh_smul, walsh_chi, mul_ite, mul_one, mul_zero]
  simp

end GwExponent.Algebra

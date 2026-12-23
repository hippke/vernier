-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.ValWalshOrth

/-!
# Walsh expansion of a pointwise product (package `CutWalshMul`)

`f x = ∑_S f̂(S) χ_S(x)`, `χ_S χ_{S'} = χ_{S Δ S'}`, hence
`E_y[ab] = ∑_{S,S'} â(S) b̂(S') y^{S Δ S'}` and the degree-`j` part keeps the pairs with `|S Δ S'| = j`.
Source: CANCEL.md sect. 3 (proof of the graded form: "Expand E_μ[ab] = ∑_{S,S'} â_S b̂_{S'} μ_{S Δ S'}").

Proof plan.
1. `walsh_inversion`: `mlExt f (fun i => sgn (x i)) = f x` (at a vertex `prodLaw` is the point mass:
   `(1 + sgn (x i) sgn (x' i))/2 = if x i = x' i then 1 else 0`, `Finset.prod_eq_zero`, `Fintype.sum_eq_single`),
   then `mlExt_eq_walsh`; `chi S x = ∏ i ∈ S, sgn (x i)` by definition.
2. `chi_mul`: `∏_{S} s · ∏_{S'} s = ∏_{S Δ S'} s · ∏_{S ∩ S'} s²` and `sgn b ^ 2 = 1`
   (`Finset.prod_union`, `symmDiff_eq`, `Finset.sdiff_union_inter`).
3. `walsh_mul`: expand `a`, `b` by step 1, `walsh_sum`/`walsh_smul` (ValWalshOrth), step 2 and `walsh_chi`.
4. `mlExt_mul_walsh`: `mlExt_eq_walsh` + step 3, swap sums (`Finset.sum_comm`), `Finset.sum_ite_eq`.
5. `degPart_mul_walsh`: unfold `degPart` (sum over `powersetCard j`), step 3, swap sums,
   `Finset.sum_ite_eq'` with `Finset.mem_powersetCard`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private helpers -/

/-- `sgn b * sgn b = 1`. -/
private lemma cwm_sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- `sgn b * sgn c = -1` when `b ≠ c`. -/
private lemma cwm_sgn_mul_of_ne {b c : Bool} (h : b ≠ c) : sgn b * sgn c = -1 := by
  cases b <;> cases c <;> simp_all [sgn]

/-- The product law at the sign vector of `x` is the point mass at `x`:
`prodLaw (sgn ∘ x) x' = [x' = x]`. -/
private lemma cwm_prodLaw_sgn (x x' : ι → Bool) :
    prodLaw (fun i => sgn (x i)) x' = if x' = x then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [prodLaw, cwm_sgn_mul_self]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x' i ≠ x i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [prodLaw]
    rw [mul_comm, cwm_sgn_mul_of_ne hi]
    norm_num

/-- Product of sign characters over `S ∪ S'` times the one over `S ∩ S'` is the product over `S`
times the product over `S'`; restated for the symmetric difference. -/
private lemma cwm_prod_union_inter (S S' : Finset ι) (g : ι → ℝ) :
    (∏ i ∈ S ∪ S', g i) * (∏ i ∈ S ∩ S', g i) = (∏ i ∈ S, g i) * ∏ i ∈ S', g i := by
  exact Finset.prod_union_inter

/-- Sum over a finset of a single point-indicator times a function: picks out `sd`. -/
private lemma cwm_ite_point (sd : Finset ι) (c : ℝ) (g : Finset ι → ℝ) (T : Finset (Finset ι)) :
    ∑ U ∈ T, (if sd = U then c else 0) * g U = if sd ∈ T then c * g sd else 0 := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq]

/-! ### Main statements -/

/-- Fourier inversion on the cube: `f x = ∑_S f̂(S) χ_S(x)`. -/
theorem walsh_inversion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, walsh f S * chi S x := by
  have h1 : mlExt f (fun i => sgn (x i)) = f x := by
    unfold mlExt GwExponent.Streaming.expect
    simp [cwm_prodLaw_sgn]
  rw [← h1, mlExt_eq_walsh]
  rfl

/-- Characters multiply by symmetric difference: `χ_S χ_{S'} = χ_{S Δ S'}`. -/
theorem chi_mul (S S' : Finset ι) (x : ι → Bool) : chi S x * chi S' x = chi (symmDiff S S') x := by
  unfold chi
  have hU : symmDiff S S' ∪ (S ∩ S') = S ∪ S' := by
    ext i
    simp only [mem_union, mem_inter, mem_symmDiff]
    tauto
  have hI : symmDiff S S' ∩ (S ∩ S') = ∅ := by
    ext i
    simp only [mem_inter, mem_symmDiff, Finset.notMem_empty, iff_false]
    tauto
  have key : (∏ i ∈ symmDiff S S' ∪ (S ∩ S'), sgn (x i))
      * (∏ i ∈ symmDiff S S' ∩ (S ∩ S'), sgn (x i))
      = (∏ i ∈ symmDiff S S', sgn (x i)) * (∏ i ∈ S ∩ S', sgn (x i)) :=
    Finset.prod_union_inter
  rw [hU, hI, Finset.prod_empty, mul_one] at key
  have key2 := cwm_prod_union_inter S S' (fun i => sgn (x i))
  have sq : (∏ i ∈ S ∩ S', sgn (x i)) * (∏ i ∈ S ∩ S', sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [cwm_sgn_mul_self]
  calc (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S', sgn (x i))
      = (∏ i ∈ S ∪ S', sgn (x i)) * (∏ i ∈ S ∩ S', sgn (x i)) := key2.symm
    _ = ((∏ i ∈ symmDiff S S', sgn (x i)) * (∏ i ∈ S ∩ S', sgn (x i))) * (∏ i ∈ S ∩ S', sgn (x i)) := by
        rw [key]
    _ = (∏ i ∈ symmDiff S S', sgn (x i)) * ((∏ i ∈ S ∩ S', sgn (x i)) * (∏ i ∈ S ∩ S', sgn (x i))) := by
        ring
    _ = ∏ i ∈ symmDiff S S', sgn (x i) := by
        rw [sq, mul_one]

/-- Walsh coefficients of a pointwise product: a convolution over symmetric differences. -/
theorem walsh_mul (a b : (ι → Bool) → ℝ) (U : Finset ι) :
    walsh (fun x => a x * b x) U =
      ∑ S : Finset ι, ∑ S' : Finset ι, if symmDiff S S' = U then walsh a S * walsh b S' else 0 := by
  have hexp : (fun x => a x * b x) = fun x => ∑ S : Finset ι, ∑ S' : Finset ι,
      (walsh a S * walsh b S') * chi (symmDiff S S') x := by
    funext x
    rw [walsh_inversion a x, walsh_inversion b x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
    rw [← chi_mul]
    ring
  rw [hexp, walsh_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walsh_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [walsh_smul, walsh_chi]
  by_cases h : symmDiff S S' = U
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The multilinear extension of a product: `E_y[ab] = ∑_{S,S'} â(S) b̂(S') y^{S Δ S'}`. -/
theorem mlExt_mul_walsh (a b : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => a x * b x) y =
      ∑ S : Finset ι, ∑ S' : Finset ι, walsh a S * walsh b S' * ∏ i ∈ symmDiff S S', y i := by
  rw [mlExt_eq_walsh]
  simp only [walsh_mul, Finset.sum_mul]
  calc ∑ U : Finset ι, ∑ S : Finset ι, ∑ S' : Finset ι,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i
      = ∑ S : Finset ι, ∑ U : Finset ι, ∑ S' : Finset ι,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i :=
        Finset.sum_comm
    _ = ∑ S : Finset ι, ∑ S' : Finset ι, ∑ U : Finset ι,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i :=
        Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S : Finset ι, ∑ S' : Finset ι, walsh a S * walsh b S' * ∏ i ∈ symmDiff S S', y i := by
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
        rw [cwm_ite_point (T := univ) (sd := symmDiff S S') (c := walsh a S * walsh b S')
          (g := fun U => ∏ i ∈ U, y i)]
        simp

/-- Degree-`j` part of a product: keeps the pairs with `|S Δ S'| = j`. -/
theorem degPart_mul_walsh (a b : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    degPart (fun x => a x * b x) j y =
      ∑ S : Finset ι, ∑ S' : Finset ι,
        if (symmDiff S S').card = j then walsh a S * walsh b S' * ∏ i ∈ symmDiff S S', y i else 0 := by
  unfold degPart
  simp only [walsh_mul, Finset.sum_mul]
  calc ∑ U ∈ (univ : Finset ι).powersetCard j, ∑ S : Finset ι, ∑ S' : Finset ι,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i
      = ∑ S : Finset ι, ∑ U ∈ (univ : Finset ι).powersetCard j, ∑ S' : Finset ι,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i :=
        Finset.sum_comm
    _ = ∑ S : Finset ι, ∑ S' : Finset ι, ∑ U ∈ (univ : Finset ι).powersetCard j,
          (if symmDiff S S' = U then walsh a S * walsh b S' else 0) * ∏ i ∈ U, y i :=
        Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
        rw [cwm_ite_point]
        simp [Finset.mem_powersetCard]

end GwExponent.Algebra

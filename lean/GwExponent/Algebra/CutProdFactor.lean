-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutWalshMul

/-!
# Products of functions of disjoint coordinate sets (package `CutProdFactor`)

If `q_A` depends only on the coordinates in `A`, `q_B` only on those in `B`, and `A ∩ B = ∅`, then
`E_y[q_A q_B] = E_y q_A · E_y q_B` for every `y` (multilinear extensions), centring preserves dependence,
and `E_y (q - E₀ q) = E_y q - E₀ q`.
Source: DEGREE.md Lemma 2.1, proof ("under P_θ and P_0 the blocks X_A, X_B are independent").

Proof plan.
1. `walsh_eq_zero_of_depOn`: for `i ∈ S \ A` the bit flip at `i` is an involution of the cube that fixes
   `q` (`hA`), fixes `nullLaw` (constant, `Walsh`/`ValWalshOrth.nullLaw_eq`) and negates `chi S`; so
   `walsh q S = - walsh q S` (`Equiv.sum_comp` with the flip as an `Equiv`, `Function.update`).
2. `mlExt_mul_of_depOn`: `mlExt_mul_walsh`; only `S ⊆ A`, `S' ⊆ B` survive (step 1), they are disjoint, so
   `S Δ S' = S ∪ S'` and `∏_{S ∪ S'} y = ∏_S y · ∏_{S'} y` (`Finset.prod_union`); factor the double sum
   (`Finset.sum_mul_sum`) and compare with `mlExt_eq_walsh` for `q_A`, `q_B` (zero terms re-added).
3. `depOn_centre`: unfold `centre`, the constant does not depend on `x`.
4. `mlExt_centre`: `mlExt` is linear in `f` and `mlExt (fun _ => c) y = c` (`∑_x prodLaw y x = 1`:
   `Finset.prod_univ_sum`/`Fintype.prod_sum` with `(1 + y_i)/2 + (1 - y_i)/2 = 1`; or `mlExt_eq_walsh` with
   `walsh_const`).
5. `depOn_mul`, `depOn_sq`: immediate from the definition.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `sgn (!b) = - sgn b`. -/
private lemma cpf_sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

/-- A function of `A` whose coefficient `S` is not contained in `A` has zero Walsh coefficient:
the flip at a coordinate `i ∈ S \ A` fixes `q` and the fair law and negates `χ_S`, so the
Walsh sum is its own negative. -/
theorem walsh_eq_zero_of_depOn {A : Finset ι} {q : (ι → Bool) → ℝ} (hA : DepOn A q) {S : Finset ι}
    (hS : ¬ S ⊆ A) : walsh q S = 0 := by
  obtain ⟨i, hiS, hiA⟩ : ∃ i ∈ S, i ∉ A := by
    simpa [Finset.subset_iff] using hS
  -- flip of the coordinate `i`
  let σ : (ι → Bool) → (ι → Bool) := fun x => Function.update x i (!x i)
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    funext j
    by_cases hj : j = i
    · subst hj
      simp [σ]
    · simp [σ, Function.update_of_ne hj]
  have hσne : ∀ x, σ x ≠ x := by
    intro x h
    have := congrFun h i
    simp [σ] at this
  have hq : ∀ x, q (σ x) = q x := by
    intro x
    apply hA
    intro j hj
    have hji : j ≠ i := fun h => hiA (h ▸ hj)
    simp [σ, Function.update_of_ne hji]
  have hnull : ∀ x, nullLaw (σ x) = nullLaw x := fun x => by
    rw [nullLaw_eq, nullLaw_eq]
  have hchi : ∀ x, chi S (σ x) = - chi S x := by
    intro x
    have e1 := Finset.mul_prod_erase S (fun j => sgn ((σ x) j)) hiS
    have e2 := Finset.mul_prod_erase S (fun j => sgn (x j)) hiS
    have hrest : ∏ j ∈ S.erase i, sgn ((σ x) j) = ∏ j ∈ S.erase i, sgn (x j) :=
      Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [σ, Function.update_of_ne hji]
    have hi' : sgn ((σ x) i) = - sgn (x i) := by
      simp only [σ, Function.update_self]
      exact cpf_sgn_not (x i)
    unfold chi
    rw [← e1, ← e2, hrest, hi']
    ring
  have hsum : ∑ x : ι → Bool, nullLaw x * (q x * chi S x) = 0 := by
    refine Finset.sum_ninvolution σ (fun x => ?_) (fun x _ => hσne x) (fun _ => Finset.mem_univ _) hσσ
    rw [hnull, hq, hchi]
    ring
  unfold walsh GwExponent.Streaming.expect
  exact hsum

/-- Summing over a nonempty-or-empty set `S` of the pointwise product: the Walsh expansion of
`qA qB` factors, the cross terms with `S ⊄ A` or `S' ⊄ B` vanish, and for `S ⊆ A`, `S' ⊆ B`
the symmetric difference is the disjoint union. -/
theorem mlExt_mul_of_depOn {A B : Finset ι} (hAB : Disjoint A B) {qA qB : (ι → Bool) → ℝ}
    (hA : DepOn A qA) (hB : DepOn B qB) (y : ι → ℝ) :
    mlExt (fun x => qA x * qB x) y = mlExt qA y * mlExt qB y := by
  rw [mlExt_mul_walsh, mlExt_eq_walsh qA, mlExt_eq_walsh qB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
  by_cases hS : S ⊆ A
  · by_cases hS' : S' ⊆ B
    · have hd : Disjoint S S' :=
        Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hS' hAB)
      have hdisj : ∀ j, j ∈ S → j ∉ S' := fun j hj => Finset.disjoint_left.1 hd hj
      have hsd : symmDiff S S' = S ∪ S' := by
        ext j
        simp only [mem_symmDiff, mem_union]
        have h := hdisj j
        tauto
      rw [hsd, Finset.prod_union hd]
      ring
    · rw [walsh_eq_zero_of_depOn hB hS']
      simp
  · rw [walsh_eq_zero_of_depOn hA hS]
    simp

theorem depOn_centre {A : Finset ι} {q : (ι → Bool) → ℝ} (hA : DepOn A q) : DepOn A (centre q) := by
  intro x x' h
  unfold centre
  rw [hA x x' h]

/-- `∑ₓ prodLaw y x = 1`: the product of the one-coordinate sums `(1 + yⱼ)/2 + (1 - yⱼ)/2`. -/
private lemma cpf_sum_prodLaw (y : ι → ℝ) : ∑ x : ι → Bool, prodLaw y x = 1 := by
  have h : ∀ j : ι, ∑ b : Bool, (1 + y j * sgn b) / 2 = 1 := by
    intro j
    rw [Fintype.sum_bool]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    ring
  have key := (Fintype.prod_sum (fun (j : ι) (b : Bool) => (1 + y j * sgn b) / 2)).symm
  simp only [h, Finset.prod_const_one] at key
  unfold prodLaw
  exact key

/-- Shifting by a constant: `E_y (f - c) = E_y f - c`. -/
private lemma cpf_mlExt_sub_const (f : (ι → Bool) → ℝ) (c : ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x - c) y = mlExt f y - c := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, cpf_sum_prodLaw, one_mul]

theorem mlExt_centre (q : (ι → Bool) → ℝ) (y : ι → ℝ) : mlExt (centre q) y = mlExt q y - mlExt q 0 := by
  exact cpf_mlExt_sub_const q (mlExt q 0) y

theorem depOn_sq {A : Finset ι} {q : (ι → Bool) → ℝ} (hA : DepOn A q) : DepOn A (fun x => q x ^ 2) := by
  intro x x' h
  simp only
  rw [hA x x' h]

end GwExponent.Algebra

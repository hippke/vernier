-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Conditioning on the bits outside a row block (package `CellSplit`)

Source: CELL.md Thm 5.1 proof ("integrate out Y") and Thm 6.1 proof ("condition on x_{-b}"): under a product law the
bits inside and outside `B` are independent.

* `cell_expect_split`: `E_μ F = Σ_z P_{μ|Bᶜ}(z) · E_{μ|B}[F(condIn B z ·)]` (`condIn B z x` = `z` outside `B`, `x` on `B`).
* `cell_condIn_dep`: `x ↦ f (condIn B z x)` reads only `B`.
* `cell_condIn_of_dep`: if `f` reads only `B`, `f (condIn B z x) = f x`.
* `cell_condIn_of_out`: if `f` reads only coordinates outside `B`, `f (condIn B z x) = f z`.
* `cell_expect_restrict`: if `F` reads only `B`, `E_{μ|B} F = E_μ F`.
* `cell_sum_prodLaw`, `cell_prodLaw_nonneg`: `prodLaw μ` sums to one, and is nonnegative for `|μ| ≤ 1`.

Proof plan. `cell_expect_split`: as `RereadCond.expect_merge` (involution `(z, x) ↦ (merge C z x, merge C x z)` with
`C = univ \ B`, `Function.Involutive.bijective`, `Fintype.sum_bijective` on pairs, `Fintype.sum_prod_type'`), with the
pointwise identity `prodLaw (restrictMean μ C) z * prodLaw (restrictMean μ B) x = prodLaw μ (merge C z x) *
nullLaw (merge C x z)`: unfold `prodLaw`, `← Finset.prod_mul_distrib`, `Finset.prod_congr` and split on `j ∈ B`
(`restrictMean`, `merge`, `Finset.mem_sdiff`); then `Σ_{y'} nullLaw y' = 1` (`cell_sum_prodLaw 0`).
`cell_sum_prodLaw`: copy `pipeTV_prodLaw_sum` (PipeTV) / `sum_prod_bool` (WeakBlock): `Finset.prod_univ_sum` over `Bool`.
`cell_condIn_*`: unfold `condIn`, `OMachine.merge`, `Finset.mem_sdiff`. `cell_expect_restrict`: `cell_expect_split` for
`restrictMean μ B` with the roles exchanged, or directly by `Fintype.sum_equiv` grouping; simplest route: apply
`cell_expect_split B` to both sides: the outer weights are `prodLaw (restrictMean _ Bᶜ)` = `nullLaw` resp. `prodLaw
(restrictMean μ Bᶜ)`, the inner terms are equal (`cell_condIn_of_dep`), both outer weights sum to one.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signs of one coordinate with means `m` sum to one: `(1 + m)/2 + (1 - m)/2 = 1`. -/
private lemma cell_sign_sum (m : ℝ) : ∑ s : Bool, (1 + m * sgn s) / 2 = 1 := by
  rw [Fintype.sum_bool]
  simp only [sgn, ite_true, ite_false, Bool.false_eq_true]
  ring

/-- Swapping the bits on `C` is an involution on pairs `(c, x)`. -/
private lemma cell_merge_swap (C : Finset ι) (p : (ι → Bool) × (ι → Bool)) :
    (OMachine.merge C (OMachine.merge C p.1 p.2) (OMachine.merge C p.2 p.1),
      OMachine.merge C (OMachine.merge C p.2 p.1) (OMachine.merge C p.1 p.2)) = p := by
  obtain ⟨c, x⟩ := p
  refine Prod.ext ?_ ?_ <;> funext j <;> by_cases hj : j ∈ C <;>
    simp [OMachine.merge, hj]

/-- Pointwise factorisation: the two product laws on the two sides of the split, with the complementary bits
exchanged, give `prodLaw μ` times the fair law. Both sides carry the factor `1/2` on every coordinate that is
not in `C` and in `B`, so the identity is coordinatewise. -/
private lemma cell_pair_identity (B : Finset ι) (μ : ι → ℝ) (z y : ι → Bool) :
    prodLaw (restrictMean μ (univ \ B)) z * prodLaw (restrictMean μ B) y =
      prodLaw μ (OMachine.merge (univ \ B) z y) * nullLaw (OMachine.merge (univ \ B) y z) := by
  simp only [prodLaw, nullLaw]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ B
  · have hj' : j ∉ univ \ B := by simp [hj]
    simp [restrictMean, OMachine.merge, hj, hj']
    ring
  · have hj' : j ∈ univ \ B := by simp [hj]
    simp [restrictMean, OMachine.merge, hj, hj']

theorem cell_sum_prodLaw (μ : ι → ℝ) : ∑ x, prodLaw μ x = 1 := by
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  exact Finset.prod_eq_one (fun j _ => cell_sign_sum (μ j))

theorem cell_prodLaw_nonneg (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) (x : ι → Bool) : 0 ≤ prodLaw μ x := by
  unfold prodLaw
  refine Finset.prod_nonneg (fun j _ => div_nonneg ?_ (by norm_num))
  obtain ⟨h1, h2⟩ := abs_le.mp (hμ j)
  cases x j <;> simp [sgn] <;> linarith

theorem cell_condIn_dep (B : Finset ι) {β : Type*} (f : (ι → Bool) → β) (z : ι → Bool) :
    CellDep B (fun x => f (condIn B z x)) := by
  intro x y h
  refine congrArg f (funext (fun j => ?_))
  by_cases hj : j ∈ B
  · simp [condIn, OMachine.merge, hj, h j hj]
  · simp [condIn, OMachine.merge, hj]

theorem cell_condIn_of_dep (B : Finset ι) {β : Type*} (f : (ι → Bool) → β) (hf : CellDep B f) (z x : ι → Bool) :
    f (condIn B z x) = f x := by
  exact hf _ _ (fun j hj => by simp [condIn, OMachine.merge, hj])

theorem cell_condIn_of_out (B S : Finset ι) (hS : Disjoint S B) {β : Type*} (f : (ι → Bool) → β)
    (hf : CellDep S f) (z x : ι → Bool) : f (condIn B z x) = f z := by
  refine hf _ _ (fun j hj => ?_)
  have hjB : j ∉ B := Finset.disjoint_left.mp hS hj
  simp [condIn, OMachine.merge, hjB]

theorem cell_expect_split (B : Finset ι) (μ : ι → ℝ) (F : (ι → Bool) → ℝ) :
    expect (prodLaw μ) F = ∑ z, prodLaw (restrictMean μ (univ \ B)) z *
      expect (prodLaw (restrictMean μ B)) (fun x => F (condIn B z x)) := by
  -- The fair-law weights: `∑ w, nullLaw w = 1`.
  have nullsum : ∑ w : ι → Bool, nullLaw w = 1 := cell_sum_prodLaw (fun _ : ι => (0 : ℝ))
  -- The swap `(x, w) ↦ (merge x w, merge w x)` is a bijection of pairs.
  have hswap : Function.Bijective
      (fun p : (ι → Bool) × (ι → Bool) =>
        (OMachine.merge (univ \ B) p.1 p.2, OMachine.merge (univ \ B) p.2 p.1)) :=
    Function.Involutive.bijective (f := fun p : (ι → Bool) × (ι → Bool) =>
      (OMachine.merge (univ \ B) p.1 p.2, OMachine.merge (univ \ B) p.2 p.1))
      (fun p => cell_merge_swap (univ \ B) p)
  -- Expectation as a sum over pairs `(x, w)`, with weight `prodLaw μ x * nullLaw w` (`∑ w` is one).
  have h1 : GwExponent.Streaming.expect (prodLaw μ) F =
      ∑ p : (ι → Bool) × (ι → Bool), (prodLaw μ p.1 * nullLaw p.2) * F p.1 := by
    rw [Fintype.sum_prod_type]
    unfold GwExponent.Streaming.expect
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hb : ∑ b : ι → Bool, (prodLaw μ x * nullLaw b) * F x = (prodLaw μ x * F x) * ∑ b : ι → Bool, nullLaw b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      ring
    rw [hb, nullsum, mul_one]
  have key : ∑ p : (ι → Bool) × (ι → Bool),
      (prodLaw μ (OMachine.merge (univ \ B) p.1 p.2) * nullLaw (OMachine.merge (univ \ B) p.2 p.1)) *
        F (OMachine.merge (univ \ B) p.1 p.2)
      = ∑ p : (ι → Bool) × (ι → Bool), (prodLaw μ p.1 * nullLaw p.2) * F p.1 :=
    Fintype.sum_bijective _ hswap _ _ (fun p => rfl)
  rw [h1, ← key, Fintype.sum_prod_type]
  unfold condIn GwExponent.Streaming.expect
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← cell_pair_identity B μ z y]
  ring

theorem cell_expect_restrict (B : Finset ι) (μ : ι → ℝ) (F : (ι → Bool) → ℝ) (hF : CellDep B F) :
    expect (prodLaw (restrictMean μ B)) F = expect (prodLaw μ) F := by
  rw [cell_expect_split B μ F]
  have hinner : ∀ z : ι → Bool,
      GwExponent.Streaming.expect (prodLaw (restrictMean μ B)) (fun x => F (condIn B z x)) =
        GwExponent.Streaming.expect (prodLaw (restrictMean μ B)) F :=
    fun z => by
      unfold GwExponent.Streaming.expect
      exact Finset.sum_congr rfl (fun x _ => by simp only [cell_condIn_of_dep B F hF z x])
  simp only [hinner]
  rw [← Finset.sum_mul, cell_sum_prodLaw (restrictMean μ (univ \ B)), one_mul]

end GwExponent.Algebra

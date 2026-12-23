-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs
import GwExponent.Algebra.CutProdFactor
import GwExponent.Algebra.SpreadCriteria

/-!
# Products over pairwise disjoint blocks: multilinear extension factorises (package `ProdKProd`)

If `g_t` depends only on the bits in `B t` (`t ∈ s`) and the blocks are pairwise disjoint on `s`, then
`E_y ∏_t g_t = ∏_t E_y g_t` for every `y` (`mlExt`), and the product depends only on `⋃_t B t`.
This is the `k`-fold version of `mlExt_mul_of_depOn` (CutProdFactor; DEGREE Lemma 2.1 by induction on `k`).

Proof plan.
1. `depOn_mono`: `A ⊆ A'` and `DepOn A q` give `DepOn A' q` (restrict the agreement hypothesis).
2. `depOn_prod`: induction on `s` (`Finset.induction_on`); each factor is `DepOn (s.biUnion B)` by step 1
   (`Finset.subset_biUnion_of_mem`), products of `DepOn A` functions are `DepOn A` (unfold).
3. `mlExt_prod_of_depOn`: induction on `s` (`Finset.induction_on`, carrying the pairwise-disjointness via
   `Set.PairwiseDisjoint.subset`). Empty: `mlExt (fun _ => 1) y = 1` (`mlExt_centre`-style:
   `∑ₓ prodLaw y x = 1`, e.g. `prodLaw_sum_one` of SpreadCriteria, or `mlExt_eq_walsh` with `walsh_const`).
   Step `insert a s`: `∏_{insert a s} = g_a · ∏_s` (`Finset.prod_insert`); `g_a` is `DepOn (B a)`, the rest is
   `DepOn (s.biUnion B)` (step 2), and `Disjoint (B a) (s.biUnion B)` (`Finset.disjoint_biUnion_right`, pairwise
   disjointness with `a ∉ s`); apply `mlExt_mul_of_depOn`, then the induction hypothesis.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- Enlarging the block keeps the dependence: `DepOn A q` gives `DepOn A' q` for `A ⊆ A'`. -/
theorem depOn_mono {A A' : Finset ι} (hAA' : A ⊆ A') {q : (ι → Bool) → ℝ} (hA : DepOn A q) :
    DepOn A' q := by
  intro x x' h
  exact hA x x' fun i hi => h i (hAA' hi)

/-- A pointwise product of two functions that depend only on `A` depends only on `A`. -/
private theorem depOn_mul_aux {A : Finset ι} {f g : (ι → Bool) → ℝ} (hf : DepOn A f) (hg : DepOn A g) :
    DepOn A (fun x => f x * g x) := by
  intro x x' h
  simp only [hf x x' h, hg x x' h]

/-- A product over `s` of factors, the factor `t` depending only on the block `B t`, depends only on
the union of the blocks. -/
theorem depOn_prod (s : Finset κ) (B : κ → Finset ι) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ t ∈ s, DepOn (B t) (g t)) : DepOn (s.biUnion B) (fun x => ∏ t ∈ s, g t x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x x' _
    simp
  | insert a s ha ih =>
    have ih' := ih (fun t ht => hg t (mem_insert_of_mem ht))
    rw [biUnion_insert]
    simp only [prod_insert ha]
    exact depOn_mul_aux (depOn_mono subset_union_left (hg a (mem_insert_self a s)))
      (depOn_mono subset_union_right ih')

/-- Multilinear extension of a product over pairwise disjoint blocks factorises into the extensions of the
factors. -/
theorem mlExt_prod_of_depOn (s : Finset κ) (B : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint B)
    (g : κ → (ι → Bool) → ℝ) (hg : ∀ t ∈ s, DepOn (B t) (g t)) (y : ι → ℝ) :
    mlExt (fun x => ∏ t ∈ s, g t x) y = ∏ t ∈ s, mlExt (g t) y := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    unfold mlExt GwExponent.Streaming.expect
    simp only [mul_one]
    exact prodLaw_sum_one y
  | insert a s ha ih =>
    have hdisj' : (s : Set κ).PairwiseDisjoint B :=
      Set.PairwiseDisjoint.subset hdisj (Finset.coe_subset.2 (subset_insert a s))
    have hg' : ∀ t ∈ s, DepOn (B t) (g t) := fun t ht => hg t (mem_insert_of_mem ht)
    have hdisjB : Disjoint (B a) (s.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro j hj
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact hdisj (Finset.mem_coe.2 (mem_insert_self a s))
        (Finset.mem_coe.2 (mem_insert_of_mem hj)) hne
    simp only [prod_insert ha]
    rw [mlExt_mul_of_depOn hdisjB (hg a (mem_insert_self a s)) (depOn_prod s B g hg') y, ih hdisj' hg']

end GwExponent.Algebra

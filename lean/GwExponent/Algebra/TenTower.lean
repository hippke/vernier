-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDefs

/-!
# Tower property of partial expectations (package `TenTower`)

For every block `B`, every real `y` and every cube function `f`:
  `mlExt (pE B y f) y = mlExt f y`,
i.e. `∑ₓ P(x) ∑_z P(z) f(patch B z x) = ∑ₓ P(x) f(x)` for the product weights `P = prodLaw y`.
This is an algebraic identity: it holds for every real `y` (also when some `|yᵢ| > 1`). Also: the weights sum to one.
Source: DETQ.md sect. 1, proof of Thm T (b): "letters outside ∪C_r are independent of Φ"; here used for the
row-by-row induction of `TenTensor`.

Proof plan.
1. `ten_prodLaw_sum_one`: `∑ₓ prodLaw y x = 1` (copy `prodLaw_sum_one_aux` of `SpreadCriteria`, which is private:
   `Finset.prod_univ_sum` over `ι → Bool`, each factor `((1 + y) + (1 - y))/2 = 1`, `Fintype.sum_bool`, `sgn`).
2. `ten_prodLaw_patch`: `prodLaw y x * prodLaw y z = prodLaw y (patch B z x) * prodLaw y (patch B x z)`:
   unfold `prodLaw`, `← Finset.prod_mul_distrib` on both sides, `Finset.prod_congr rfl`, then per coordinate
   `by_cases hi : i ∈ B <;> simp [patch, hi]; ring`.
3. `mlExt_pE`: unfold `mlExt`, `expect`, `pE`, `tSlice`; the left side is `∑ₓ ∑_z P x * (P z * f (patch B z x))`
   (`Finset.mul_sum`). Rewrite as a sum over pairs (`Fintype.sum_prod_type'`), reindex with the involution
   `(x, z) ↦ (patch B z x, patch B x z)` (build the `Equiv` as `fi_swap` in `ProdFI`, which is private; the inverse is
   itself by `patch B (patch B z x) (patch B x z) = z`-type identities, `funext; by_cases; simp [patch]`), use step 2 to
   rewrite the weight as `P a * P b` at the image point `(a, b)`, then `∑_{(a,b)} P a P b f a = (∑_a P a f a)(∑_b P b)`
   (`Fintype.sum_prod_type'`, `Finset.sum_mul_sum`) and step 1. (`Equiv.sum_comp`.)
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Copy of `prodLaw_sum_one_aux` (SpreadCriteria): `∑ₓ prodLaw y x = 1`. -/
theorem ten_prodLaw_sum_one (y : ι → ℝ) : ∑ x, prodLaw y x = 1 := by
  have h1 : ∀ j : ι, ∑ b : Bool, (1 + y j * sgn b) / 2 = 1 := by
    intro j
    rw [Fintype.sum_bool]
    norm_num [sgn]
    ring
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => (1 + y j * sgn b) / 2)
  simp only [h1, Finset.prod_const_one, Fintype.piFinset_univ] at h2
  unfold prodLaw
  exact h2.symm

/-- Swapping the `B`-bits of two points: `(x, z) ↦ (patch B z x, patch B x z)`. -/
private def tenSwap (B : Finset ι) (p : (ι → Bool) × (ι → Bool)) : (ι → Bool) × (ι → Bool) :=
  (patch B p.2 p.1, patch B p.1 p.2)

omit [Fintype ι] in
/-- Patching twice with the crossed pair gives back the first argument. -/
private lemma ten_patch_patch (B : Finset ι) (a b : ι → Bool) :
    patch B (patch B a b) (patch B b a) = a := by
  funext i
  by_cases hi : i ∈ B <;> simp [patch, hi]

omit [Fintype ι] in
/-- `tenSwap B` is an involution (so it permutes the cube squared). -/
private lemma ten_swap_invol (B : Finset ι) : Function.Involutive (tenSwap B) := by
  intro p
  unfold tenSwap
  exact Prod.ext (ten_patch_patch B _ _) (ten_patch_patch B _ _)

theorem ten_prodLaw_patch (B : Finset ι) (y : ι → ℝ) (x z : ι → Bool) :
    prodLaw y x * prodLaw y z = prodLaw y (patch B z x) * prodLaw y (patch B x z) := by
  unfold prodLaw
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ B
  · simp [patch, hi]; ring
  · simp [patch, hi]

theorem mlExt_pE (B : Finset ι) (y : ι → ℝ) (f : (ι → Bool) → ℝ) :
    mlExt (pE B y f) y = mlExt f y := by
  show ∑ x, prodLaw y x * (∑ z, prodLaw y z * f (patch B z x)) = ∑ x, prodLaw y x * f x
  simp only [Finset.mul_sum]
  -- the double sum over (x, z) equals the sum over the pairs p = (x, z) of the swapped weight
  have hterm : ∀ p : (ι → Bool) × (ι → Bool),
      prodLaw y (tenSwap B p).1 * prodLaw y (tenSwap B p).2 * f (tenSwap B p).1
        = prodLaw y p.1 * (prodLaw y p.2 * f (patch B p.2 p.1)) := by
    intro p
    have hp := ten_prodLaw_patch B y p.1 p.2
    simp only [tenSwap]
    linear_combination (-f (patch B p.2 p.1)) * hp
  have hswap : ∑ p : (ι → Bool) × (ι → Bool),
      prodLaw y (tenSwap B p).1 * prodLaw y (tenSwap B p).2 * f (tenSwap B p).1
        = ∑ p : (ι → Bool) × (ι → Bool), prodLaw y p.1 * prodLaw y p.2 * f p.1 :=
    Equiv.sum_comp (Function.Involutive.toPerm (tenSwap B) (ten_swap_invol B))
      (fun p => prodLaw y p.1 * prodLaw y p.2 * f p.1)
  calc ∑ x, ∑ z, prodLaw y x * (prodLaw y z * f (patch B z x))
      = ∑ p : (ι → Bool) × (ι → Bool), prodLaw y p.1 * (prodLaw y p.2 * f (patch B p.2 p.1)) := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (ι → Bool) × (ι → Bool), prodLaw y (tenSwap B p).1 * prodLaw y (tenSwap B p).2
          * f (tenSwap B p).1 :=
        Finset.sum_congr rfl (fun p _ => (hterm p).symm)
    _ = ∑ p : (ι → Bool) × (ι → Bool), prodLaw y p.1 * prodLaw y p.2 * f p.1 := hswap
    _ = ∑ a, ∑ b, prodLaw y a * prodLaw y b * f a := by rw [Fintype.sum_prod_type]
    _ = ∑ a, prodLaw y a * f a * ∑ b, prodLaw y b :=
        Finset.sum_congr rfl (fun a _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by ring))
    _ = ∑ a, prodLaw y a * f a := by simp only [ten_prodLaw_sum_one, mul_one]

end GwExponent.Algebra

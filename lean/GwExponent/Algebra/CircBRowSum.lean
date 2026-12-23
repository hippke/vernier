-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs

/-!
# Weighted word sums factor over disjoint row sets (package `CircBRowSum`)

Words `w : κ → ι'`, an "inside" weight `u` and a probability weight `ε` (`∑ ε = 1`); for a row set `S` put
`wt S w = ∏_c (u (w c) if c ∈ S else ε (w c))`. If `F` depends only on the rows in `A`, `G` only on the rows in
`B`, and `A ∩ B = ∅`, then `∑_w F G wt_{A ∪ B} = (∑_w F wt_A) (∑_w G wt_B)`: the rows outside a factor's row set
contribute `∑ ε = 1`. This is the product rule behind the row evaluation (CircBRowHom).
Source: CANCEL.md sect. 3, Thm B (the one-variable-per-copy part of a product is the product of the parts on
complementary copy sets); elementary.

Proof plan.
1. Split words along `A` with `splitW A` (CutDefs; reprove the private `prod_splitW_symm` of CutSplit:
   `∏_c g c (w c) = (∏_{c : SideA A} g c (a c)) (∏_{c : SideB A} g c (b c))` for `w = (splitW A).symm (a, b)`,
   via `Fintype.prod_subtype_mul_prod_subtype`). `Equiv.sum_comp`, `Fintype.sum_prod_type`.
2. `F w` depends only on `a` and `G w` only on `b` (since `B ⊆ Aᶜ`): rewrite with `RowsDep` using the explicit
   words `(splitW A).symm (a, b₀)` / `(a₀, b)`, or directly `F ((splitW A).symm (a, b)) = F ((splitW A).symm (a, b'))`.
   Handle empty `ι'` (all sums over nonempty word types or trivially `0 = 0`) by `isEmpty_or_nonempty`.
3. For `c ∈ A` the weight of `A ∪ B` and of `A` is `u`; of `B` it is `ε`. For `c ∉ A` the weight of `A ∪ B` and
   of `B` agree; of `A` it is `ε`. So the left side is `(∑_a F' a ∏_{A} u) (∑_b G' b ∏_{Aᶜ} wt_B)`
   (`Finset.sum_mul_sum`), and the two right factors reduce by `∑_b ∏_{c : SideB A} ε (b c) = (∑ ε)^{|Aᶜ|} = 1`
   (`Finset.prod_univ_sum` / `Fintype.prod_sum`, `hε`, `one_pow`) and likewise on `SideA A`.
-/

open Finset

namespace GwExponent.Algebra

variable {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']

/-- Splitting a sum over words along the cut `A`. -/
private theorem sum_glue (A : Finset κ) (H : (κ → ι') → ℝ) :
    ∑ w, H w = ∑ a : SideA A → ι', ∑ b : SideB A → ι', H ((splitW A).symm (a, b)) := by
  rw [← Equiv.sum_comp (splitW A).symm H, Fintype.sum_prod_type]

/-- The weighted product of a glued word splits into the two sides of the cut. -/
private theorem glue_prod_ite (A S : Finset κ) (u ε : ι' → ℝ) (a : SideA A → ι') (b : SideB A → ι') :
    ∏ c, (if c ∈ S then u ((splitW A).symm (a, b) c) else ε ((splitW A).symm (a, b) c)) =
      (∏ c : SideA A, (if (c : κ) ∈ S then u (a c) else ε (a c))) *
        ∏ c : SideB A, (if (c : κ) ∈ S then u (b c) else ε (b c)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => c ∈ A)]
  congr 1
  · exact Finset.prod_congr (by congr 1; exact Subsingleton.elim _ _) fun c _ => by
      simp [splitW, c.2]
  · exact Finset.prod_congr (by congr 1) fun c _ => by
      simp [splitW, c.2]

/-- The product of `ε` over the words of a type sums to `1`. -/
private theorem sum_prod_eps (S : Type*) [Fintype S] [DecidableEq S] (ε : ι' → ℝ) (hε : ∑ z, ε z = 1) :
    ∑ x : S → ι', ∏ c : S, ε (x c) = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : S => ι') (fun (_ : S) (z : ι') => ε z)
  simp only [hε, Finset.prod_const_one] at h
  exact h.symm

/-- One-sided factorisation: the weight on the rows of `A` is `u`, elsewhere `ε`. -/
private theorem one_side (A : Finset κ) (u ε : ι' → ℝ) (hε : ∑ z, ε z = 1) (z : ι')
    {F : (κ → ι') → ℝ} (hF : RowsDep A F) :
    ∑ w, F w * ∏ c, (if c ∈ A then u (w c) else ε (w c)) =
      ∑ a : SideA A → ι', F ((splitW A).symm (a, fun _ : SideB A => z)) * ∏ c : SideA A, u (a c) := by
  rw [sum_glue A]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hFc : ∀ b : SideB A → ι', F ((splitW A).symm (a, b)) = F ((splitW A).symm (a, fun _ : SideB A => z)) :=
    fun b => hF _ _ (fun c hc => by simp [splitW, hc])
  have hterm : ∀ b : SideB A → ι', F ((splitW A).symm (a, b)) * ∏ c, (if c ∈ A then u ((splitW A).symm (a, b) c) else ε ((splitW A).symm (a, b) c)) =
      (F ((splitW A).symm (a, fun _ : SideB A => z)) * ∏ c : SideA A, u (a c)) * ∏ c : SideB A, ε (b c) := by
    intro b
    rw [hFc b, glue_prod_ite A A u ε a b]
    have h1 : ∏ c : SideA A, (if (c : κ) ∈ A then u (a c) else ε (a c)) = ∏ c : SideA A, u (a c) :=
      Finset.prod_congr rfl fun c _ => if_pos c.2
    have h2 : ∏ c : SideB A, (if (c : κ) ∈ A then u (b c) else ε (b c)) = ∏ c : SideB A, ε (b c) :=
      Finset.prod_congr rfl fun c _ => if_neg c.2
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum, sum_prod_eps (SideB A) ε hε, mul_one]

/-- Collapsing the cut: on the rows of `A` (disjoint from `B`) the weight of `B` is `ε`. -/
private theorem collapse_side (A B : Finset κ) (u ε : ι' → ℝ) (hε : ∑ z, ε z = 1) (z : ι')
    (hAB : Disjoint A B) {G : (κ → ι') → ℝ} (hG : RowsDep B G) :
    ∑ w, G w * ∏ c, (if c ∈ B then u (w c) else ε (w c)) =
      ∑ b : SideB A → ι', G ((splitW A).symm (fun _ : SideA A => z, b)) *
        ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c)) := by
  rw [sum_glue A]
  have hG' : ∀ a : SideA A → ι', ∀ b : SideB A → ι',
      G ((splitW A).symm (a, b)) = G ((splitW A).symm (fun _ : SideA A => z, b)) := by
    intro a b
    refine hG _ _ (fun c hc => ?_)
    have hcA : c ∉ A := fun h => Finset.disjoint_left.mp hAB h hc
    simp [splitW, hcA]
  have hterm : ∀ a : SideA A → ι', ∀ b : SideB A → ι',
      G ((splitW A).symm (a, b)) * ∏ c, (if c ∈ B then u ((splitW A).symm (a, b) c) else ε ((splitW A).symm (a, b) c)) =
        (∏ c : SideA A, ε (a c)) *
          (G ((splitW A).symm (fun _ : SideA A => z, b)) * ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c))) := by
    intro a b
    rw [hG' a b, glue_prod_ite A B u ε a b]
    have h1 : ∏ c : SideA A, (if (c : κ) ∈ B then u (a c) else ε (a c)) = ∏ c : SideA A, ε (a c) :=
      Finset.prod_congr rfl fun c _ => if_neg (Finset.disjoint_left.mp hAB c.2)
    rw [h1]
    ring
  calc ∑ a : SideA A → ι', ∑ b : SideB A → ι', G ((splitW A).symm (a, b)) *
          ∏ c, (if c ∈ B then u ((splitW A).symm (a, b) c) else ε ((splitW A).symm (a, b) c))
      = ∑ a : SideA A → ι', ∑ b : SideB A → ι', (∏ c : SideA A, ε (a c)) *
          (G ((splitW A).symm (fun _ : SideA A => z, b)) * ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    _ = ∑ a : SideA A → ι', (∏ c : SideA A, ε (a c)) * ∑ b : SideB A → ι', (G ((splitW A).symm (fun _ : SideA A => z, b)) *
          ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c))) := by
        simp only [Finset.mul_sum]
    _ = (∑ a : SideA A → ι', ∏ c : SideA A, ε (a c)) * ∑ b : SideB A → ι', (G ((splitW A).symm (fun _ : SideA A => z, b)) *
          ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c))) := by
        rw [Finset.sum_mul]
    _ = ∑ b : SideB A → ι', G ((splitW A).symm (fun _ : SideA A => z, b)) *
          ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c)) := by
        rw [sum_prod_eps (SideA A) ε hε, one_mul]

theorem sum_rowsDep_mul (u ε : ι' → ℝ) (hε : ∑ z, ε z = 1) {A B : Finset κ} (hAB : Disjoint A B)
    {F G : (κ → ι') → ℝ} (hF : RowsDep A F) (hG : RowsDep B G) :
    ∑ w : κ → ι', F w * G w * ∏ c, (if c ∈ A ∪ B then u (w c) else ε (w c)) =
      (∑ w : κ → ι', F w * ∏ c, (if c ∈ A then u (w c) else ε (w c))) *
        (∑ w : κ → ι', G w * ∏ c, (if c ∈ B then u (w c) else ε (w c))) := by
  have hne : Nonempty ι' := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hε
  obtain ⟨z⟩ := hne
  have hF' : ∀ a : SideA A → ι', ∀ b : SideB A → ι',
      F ((splitW A).symm (a, b)) = F ((splitW A).symm (a, fun _ : SideB A => z)) :=
    fun a b => hF _ _ (fun c hc => by simp [splitW, hc])
  have hG' : ∀ a : SideA A → ι', ∀ b : SideB A → ι',
      G ((splitW A).symm (a, b)) = G ((splitW A).symm (fun _ : SideA A => z, b)) := by
    intro a b
    refine hG _ _ (fun c hc => ?_)
    have hcA : c ∉ A := fun h => Finset.disjoint_left.mp hAB h hc
    simp [splitW, hcA]
  have hPa : ∀ a : SideA A → ι', ∏ c : SideA A, (if (c : κ) ∈ A ∪ B then u (a c) else ε (a c)) =
      ∏ c : SideA A, u (a c) :=
    fun a => Finset.prod_congr rfl fun c _ => if_pos (by simp [c.2])
  have hPb : ∀ b : SideB A → ι', ∏ c : SideB A, (if (c : κ) ∈ A ∪ B then u (b c) else ε (b c)) =
      ∏ c : SideB A, (if (c : κ) ∈ B then u (b c) else ε (b c)) := by
    intro b
    refine Finset.prod_congr rfl fun c _ => ?_
    have hc : (c : κ) ∉ A := c.2
    simp [Finset.mem_union, hc]
  rw [one_side A u ε hε z hF, collapse_side A B u ε hε z hAB hG]
  rw [sum_glue A]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hF' a b, hG' a b, glue_prod_ite A (A ∪ B) u ε a b, hPa a, hPb b]
  ring

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdKProd

/-!
# The condition "centred in each block" (ATTACK2 (FI)) and its consequences (package `ProdFI`)

* `null_mul_eq_zero`: if `Z` is centred in `B` and `G` depends only on the bits outside `B`, then `E₀[Z G] = 0`.
* `centredIn_mean`: in particular (`G = 1`) `E₀ Z = 0`.
* Closure: sums, scalar multiples, and centred products of block factors are centred in every block
  (ATTACK2 sect. 1.1 "Which statistics satisfy (FI)" (a)).
Source: ATTACK2.md sect. 1.1, proof of Prop 1.1 (the step `E₀[Z ∏_{s ∈ S}(L_s - 1)] = 0`) and item (a).

Proof plan.
1. `null_mul_eq_zero`: `nullLaw` is the constant `2^{-|ι|}` (`ValWalshOrth.nullLaw_eq`). Consider the involution
   `σ (x, y) = (patch B y x, patch B x y)` of `(ι → Bool) × (ι → Bool)` (swap the bits in `B`); it is an `Equiv`
   (`σ ∘ σ = id`, `funext`, `split_ifs`). `∑_{x,y} Z(patch B y x) G(x) = ∑_x G(x) · (2^{|ι|} E₀[Z(patch B · x)]) = 0`
   by `CentredIn`. Reindex with `σ` (`Equiv.sum_comp`): `Z(patch B y' x') = Z(x)` for `(x', y') = σ(x, y)` since
   `patch B (patch B x y) (patch B y x) = x`, and `G(patch B y x) = G(x)` (`DepOn Bᶜ`, the two agree off `B`).
   So `2^{|ι|} ∑_x Z(x) G(x) = 0` (`Fintype.sum_prod_type`).
2. `centredIn_mean`: step 1 with `G = fun _ => 1` (`DepOn` of a constant is trivial).
3. `centredIn_add`, `centredIn_smul`, `centredIn_sum`: `mlExt` is linear in `f` (unfold, `Finset.sum_add_distrib`,
   `Finset.mul_sum`, `Finset.sum_comm`).
4. `centredIn_prod_centre`: for `t₀ ∈ s`, write `∏_s = centre(q t₀) · ∏_{s.erase t₀}` (`Finset.mul_prod_erase`).
   For fixed `x`, the second factor at `patch (B t₀) y x` equals its value at `x` (it is `DepOn` the union of the
   other blocks (`depOn_prod`), disjoint from `B t₀`), so it comes out of the `y`-average; the first factor's
   `y`-average is `E₀[centre(q t₀)] = 0` because `centre (q t₀) (patch (B t₀) y x) = centre (q t₀) y`
   (`DepOn (B t₀)`, `patch` agrees with `y` on `B t₀`) and `mlExt_centre q 0 = 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {α : Type*}

/-- `prodLaw 0` is the uniform law: each bit has probability `1/2`. -/
private lemma fi_prodLaw_zero (x : ι → Bool) : prodLaw (0 : ι → ℝ) x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  simp [prodLaw, Finset.prod_const, Finset.card_univ]

/-- `E₀ f = 2^{-|ι|} ∑ₓ f x`: the multilinear extension at `0` is the uniform average (times `2^{|ι|}`). -/
private lemma fi_mlExt_zero (f : (ι → Bool) → ℝ) :
    mlExt f 0 = (1 / 2 : ℝ) ^ Fintype.card ι * ∑ x, f x := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [fi_prodLaw_zero, Finset.mul_sum]

/-- A centred function has zero sum over the bits in its block, for every fixed outside assignment. -/
private lemma fi_sum_eq_zero_of_centredIn {B : Finset ι} {Z : (ι → Bool) → ℝ} (hZ : CentredIn B Z)
    (x : ι → Bool) : ∑ y, Z (patch B y x) = 0 := by
  have h := hZ x
  rw [fi_mlExt_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num))
  · exact h

/-- Patching is idempotent on the two sides: `patch B (patch B x y) (patch B y x) = x`. -/
private lemma fi_patch_patch (B : Finset ι) (x y : ι → Bool) :
    patch B (patch B x y) (patch B y x) = x := by
  funext i
  by_cases h : i ∈ B <;> simp [patch, h]

/-- The swap `(x, y) ↦ (patch B y x, patch B x y)` of pairs of bit vectors is an involution. -/
private def fi_swap (B : Finset ι) : (ι → Bool) × (ι → Bool) ≃ (ι → Bool) × (ι → Bool) where
  toFun p := (patch B p.2 p.1, patch B p.1 p.2)
  invFun p := (patch B p.2 p.1, patch B p.1 p.2)
  left_inv p := by
    simp only [fi_patch_patch]
  right_inv p := by
    simp only [fi_patch_patch]

/-- Affine behaviour of `mlExt` under pointwise sums, scalars and sums of functions. -/
private lemma fi_mlExt_add (f g : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x + g x) y = mlExt f y + mlExt g y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

private lemma fi_mlExt_mul_const (f : (ι → Bool) → ℝ) (c : ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x * c) y = mlExt f y * c := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma fi_mlExt_smul (r : ℝ) (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => r * f x) y = r * mlExt f y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma fi_mlExt_sum (s : Finset α) (Z : α → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r ∈ s, Z r x) y = ∑ r ∈ s, mlExt (Z r) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `(ι → Bool)`-counting: the cardinality is positive. -/
private lemma fi_card_ne_zero : (Fintype.card (ι → Bool) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem null_mul_eq_zero {B : Finset ι} {Z G : (ι → Bool) → ℝ} (hZ : CentredIn B Z) (hG : DepOn Bᶜ G) :
    mlExt (fun x => Z x * G x) 0 = 0 := by
  rw [fi_mlExt_zero]
  suffices hsum : ∑ x, Z x * G x = 0 by rw [hsum, mul_zero]
  -- `F(x, y) = Z(patch B y x) G(x)`: its sum vanishes by centredness; the swap turns it into `2^|ι| ∑ Z G`.
  have hsum1 : ∑ p : (ι → Bool) × (ι → Bool), Z (patch B p.2 p.1) * G p.1 = 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_mul, fi_sum_eq_zero_of_centredIn hZ x, zero_mul]
  have hF : ∀ p : (ι → Bool) × (ι → Bool), Z (patch B (fi_swap B p).2 (fi_swap B p).1) * G (fi_swap B p).1
      = Z p.1 * G p.1 := by
    intro p
    have hGp : G (patch B p.2 p.1) = G p.1 := by
      refine hG _ _ fun i hi => ?_
      have hi' : i ∉ B := by simpa using hi
      simp [patch, hi']
    change Z (patch B (patch B p.1 p.2) (patch B p.2 p.1)) * G (patch B p.2 p.1) = Z p.1 * G p.1
    rw [fi_patch_patch, hGp]
  have hsum2 : ∑ p : (ι → Bool) × (ι → Bool), Z (patch B p.2 p.1) * G p.1
      = ∑ p : (ι → Bool) × (ι → Bool), Z p.1 * G p.1 := by
    rw [← Equiv.sum_comp (fi_swap B) (fun p : (ι → Bool) × (ι → Bool) => Z (patch B p.2 p.1) * G p.1)]
    exact Finset.sum_congr rfl fun p _ => hF p
  have h4 : ∑ p : (ι → Bool) × (ι → Bool), Z p.1 * G p.1
      = (Fintype.card (ι → Bool) : ℝ) * ∑ x, Z x * G x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h5 : (Fintype.card (ι → Bool) : ℝ) * ∑ x, Z x * G x = 0 := by
    rw [← h4, ← hsum2, hsum1]
  exact (mul_eq_zero.1 h5).resolve_left fi_card_ne_zero

theorem centredIn_mean {B : Finset ι} {Z : (ι → Bool) → ℝ} (hZ : CentredIn B Z) : mlExt Z 0 = 0 := by
  have h := null_mul_eq_zero (G := fun _ => (1 : ℝ)) hZ (fun _ _ _ => rfl)
  simp only [mul_one] at h
  exact h

theorem centredIn_add {B : Finset ι} {Z Z' : (ι → Bool) → ℝ} (hZ : CentredIn B Z) (hZ' : CentredIn B Z') :
    CentredIn B (fun x => Z x + Z' x) := by
  intro x
  show mlExt (fun y => Z (patch B y x) + Z' (patch B y x)) 0 = 0
  rw [fi_mlExt_add, hZ x, hZ' x, add_zero]

theorem centredIn_smul {B : Finset ι} {Z : (ι → Bool) → ℝ} (r : ℝ) (hZ : CentredIn B Z) :
    CentredIn B (fun x => r * Z x) := by
  intro x
  show mlExt (fun y => r * Z (patch B y x)) 0 = 0
  rw [fi_mlExt_smul, hZ x, mul_zero]

theorem centredIn_sum {B : Finset ι} (s : Finset α) (Z : α → (ι → Bool) → ℝ)
    (hZ : ∀ r ∈ s, CentredIn B (Z r)) : CentredIn B (fun x => ∑ r ∈ s, Z r x) := by
  intro x
  show mlExt (fun y => ∑ r ∈ s, Z r (patch B y x)) 0 = 0
  rw [fi_mlExt_sum]
  exact Finset.sum_eq_zero fun r hr => hZ r hr x

theorem centredIn_prod_centre (s : Finset κ) (B : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint B)
    (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t)) {t0 : κ} (ht0 : t0 ∈ s) :
    CentredIn (B t0) (fun x => ∏ t ∈ s, centre (q t) x) := by
  intro x
  show mlExt (fun y => ∏ t ∈ s, centre (q t) (patch (B t0) y x)) 0 = 0
  -- the factors over the other blocks do not see the bits of `B t0`
  set P : (ι → Bool) → ℝ := fun z => ∏ t ∈ s.erase t0, centre (q t) z with hPdef
  have hsplit : ∀ z, ∏ t ∈ s, centre (q t) z = centre (q t0) z * P z := fun z =>
    (Finset.mul_prod_erase s (fun t => centre (q t) z) ht0).symm
  have hPdep : DepOn ((s.erase t0).biUnion B) P :=
    depOn_prod _ B (fun t => centre (q t)) fun t ht => depOn_centre (hq t (Finset.mem_of_mem_erase ht))
  have hPx : ∀ y, P (patch (B t0) y x) = P x := by
    intro y
    refine hPdep _ _ fun i hi => ?_
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
    have hd : Disjoint (B t0) (B t) :=
      hdisj (Finset.mem_coe.2 ht0) (Finset.mem_coe.2 (Finset.mem_of_mem_erase ht))
        (Ne.symm (Finset.ne_of_mem_erase ht))
    have hi0 : i ∉ B t0 := Finset.disjoint_right.1 hd hit
    simp [patch, hi0]
  -- the factor of block `t0` is a function of `y` alone, up to the bits of `B t0`
  have hcen : ∀ y, centre (q t0) (patch (B t0) y x) = centre (q t0) y := by
    intro y
    unfold centre
    rw [hq t0 ht0 (patch (B t0) y x) y (fun i hi => by simp [patch, hi])]
  have hmain : (fun y => ∏ t ∈ s, centre (q t) (patch (B t0) y x))
      = fun y => centre (q t0) y * P x := by
    funext y
    rw [hsplit, hcen, hPx]
  rw [hmain, fi_mlExt_mul_const, mlExt_centre, sub_self, zero_mul]

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdRankOne

/-!
# Lemma R1: determinants with rank-one letters are affine in each letter

Statements.
* `linLift_update`: `linLift A (update y a t) = linLift A (update y a 0) + t • A a`.
* `affineEach_r1det`: `y ↦ det (M0 + ∑_l y_l u_l v_lᵀ)` is `AffineEach` (any `M0`, letters may touch every row and column).
* `affineEach_cbdet`: `y ↦ det (M1(y) M2(y))` is `AffineEach` for the Cauchy-Binet factors `cbM1`, `cbM2` (rank-one
  letters on the disjoint letter classes `κ₁`, `κ₂`).

Source: SHARED.md Lemma R1 and Thm CB ("every j x j minor ... multilinear"); for the product the proof here uses that
a rank-one update of one factor is a rank-one update of the product (no Cauchy-Binet formula needed).

Proof plan (about 150 lines).
* `linLift_update`: unfold `linLift`; split `∑_l` at `a` on both sides (`Finset.sum_eq_add_sum_diff_singleton`),
  `Function.update_self`, `Function.update_of_ne`, `zero_smul`.
* `affineEach_r1det`: given `y, a`, take `B := M0 + linLift (r1Mat U V) (update y a 0)`; then
  `M0 + linLift … (update y a t) = B + t • vecMulVec (U a) (V a)` (`linLift_update`, `add_assoc`, `r1Mat`), and
  `det_add_rankOne` gives `α = det B`, `β = ∑_i U a i * det (B.updateRow i (V a))`.
* `affineEach_cbdet`: case `a = Sum.inl l`. `cbM2 c e (update y (inl l) t) = cbM2 c e y` (only `inr` values enter;
  `Function.update_of_ne Sum.inl_ne_inr`… i.e. `Sum.inr l' ≠ Sum.inl l`), and as above
  `cbM1 a b (update y (inl l) t) = B₁ + t • vecMulVec (a l) (b l)`. So the product is
  `B₁ * M2 + t • vecMulVec (a l) (vecMul (b l) M2)` (`add_mul`, `smul_mul_assoc`, `Matrix.vecMulVec_mul`); apply
  `det_add_rankOne`. Case `a = Sum.inr l`: symmetric, `M1 * (B₂ + t • vecMulVec (c l) (e l)) =
  M1 * B₂ + t • vecMulVec (M1 *ᵥ c l) (e l)` (`mul_add`, `mul_smul_comm`, `Matrix.mul_vecMulVec`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Splitting off one index of a weighted sum: replacing the coordinate `a` by `t` adds `t • A a`
on top of the value at `t = 0`. -/
private lemma sum_update_split {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    (f : ι → ℝ) (A : ι → M) (a : ι) (t : ℝ) :
    ∑ l, Function.update f a t l • A l = ∑ l, Function.update f a 0 l • A l + t • A a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h : ∀ l ∈ Finset.univ.erase a, Function.update f a t l • A l = Function.update f a 0 l • A l := by
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl h, Function.update_self, Function.update_self, zero_smul]
  abel

theorem linLift_update {n : Type*} (A : κ → Matrix n n ℝ) (y : κ → ℝ) (a : κ) (t : ℝ) :
    linLift A (Function.update y a t) = linLift A (Function.update y a 0) + t • A a := by
  unfold linLift
  exact sum_update_split y A a t

/-- Updating a `inl` coordinate of `y` changes only the first Cauchy-Binet factor, by a rank-one term. -/
private lemma cbM1_update_inl {κ₁ κ₂ m R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) (p : κ₁) (t : ℝ) :
    cbM1 a b (Function.update y (Sum.inl p) t) = cbM1 a b (Function.update y (Sum.inl p) 0) + t • vecMulVec (a p) (b p) := by
  unfold cbM1
  have h1 : ∀ l, Function.update y (Sum.inl p) t (Sum.inl l) = Function.update (fun l => y (Sum.inl l)) p t l := by
    intro l
    by_cases hl : l = p
    · subst hl; simp
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (Sum.inl_injective h))]
  have h0 : ∀ l, Function.update y (Sum.inl p) 0 (Sum.inl l) = Function.update (fun l => y (Sum.inl l)) p 0 l := by
    intro l
    by_cases hl : l = p
    · subst hl; simp
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (Sum.inl_injective h))]
  simp only [h1, h0]
  exact sum_update_split _ (fun l => vecMulVec (a l) (b l)) p t

/-- Updating an `inl` coordinate leaves the second Cauchy-Binet factor unchanged. -/
private lemma cbM2_update_inl {κ₁ κ₂ m R : Type*} [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) (p : κ₁) (t : ℝ) :
    cbM2 (κ₁ := κ₁) c e (Function.update y (Sum.inl p) t) = cbM2 (κ₁ := κ₁) c e y := by
  unfold cbM2
  apply Finset.sum_congr rfl
  intro l _
  rw [Function.update_of_ne Sum.inr_ne_inl]

/-- Updating an `inr` coordinate leaves the first Cauchy-Binet factor unchanged. -/
private lemma cbM1_update_inr {κ₁ κ₂ m R : Type*} [Fintype κ₁] [DecidableEq κ₁] [DecidableEq κ₂] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) (p : κ₂) (t : ℝ) :
    cbM1 (κ₂ := κ₂) a b (Function.update y (Sum.inr p) t) = cbM1 (κ₂ := κ₂) a b y := by
  unfold cbM1
  apply Finset.sum_congr rfl
  intro l _
  rw [Function.update_of_ne Sum.inl_ne_inr]

/-- Updating an `inr` coordinate changes only the second Cauchy-Binet factor, by a rank-one term. -/
private lemma cbM2_update_inr {κ₁ κ₂ m R : Type*} [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) (p : κ₂) (t : ℝ) :
    cbM2 (κ₁ := κ₁) c e (Function.update y (Sum.inr p) t) =
      cbM2 (κ₁ := κ₁) c e (Function.update y (Sum.inr p) 0) + t • vecMulVec (c p) (e p) := by
  unfold cbM2
  have h1 : ∀ l, Function.update y (Sum.inr p) t (Sum.inr l) = Function.update (fun l => y (Sum.inr l)) p t l := by
    intro l
    by_cases hl : l = p
    · subst hl; simp
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (Sum.inr_injective h))]
  have h0 : ∀ l, Function.update y (Sum.inr p) 0 (Sum.inr l) = Function.update (fun l => y (Sum.inr l)) p 0 l := by
    intro l
    by_cases hl : l = p
    · subst hl; simp
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (Sum.inr_injective h))]
  simp only [h1, h0]
  exact sum_update_split _ (fun l => vecMulVec (c l) (e l)) p t

theorem affineEach_r1det {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ) (U V : κ → n → ℝ) :
    AffineEach (fun y => (M0 + linLift (r1Mat U V) y).det) := by
  intro y a
  refine ⟨(M0 + linLift (r1Mat U V) (Function.update y a 0)).det,
    ∑ i, U a i * ((M0 + linLift (r1Mat U V) (Function.update y a 0)).updateRow i (V a)).det, fun t => ?_⟩
  dsimp only
  rw [linLift_update (r1Mat U V) y a t, ← add_assoc]
  have hr : r1Mat U V a = vecMulVec (U a) (V a) := rfl
  rw [hr, det_add_rankOne]
  ring

theorem affineEach_cbdet {κ₁ κ₂ m R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    [Fintype m] [DecidableEq m] [Fintype R] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ)
    (e : κ₂ → m → ℝ) :
    AffineEach (fun y : κ₁ ⊕ κ₂ → ℝ => (cbM1 a b y * cbM2 c e y).det) := by
  intro y p
  dsimp only
  rcases p with q | q
  · refine ⟨(cbM1 a b (Function.update y (Sum.inl q) 0) * cbM2 (κ₁ := κ₁) c e y).det,
      ∑ i, a q i * ((cbM1 a b (Function.update y (Sum.inl q) 0) * cbM2 (κ₁ := κ₁) c e y).updateRow i
        (b q ᵥ* cbM2 (κ₁ := κ₁) c e y)).det, fun t => ?_⟩
    rw [cbM2_update_inl c e y q t, cbM1_update_inl a b y q t, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, det_add_rankOne]
    ring
  · refine ⟨(cbM1 a b y * cbM2 (κ₁ := κ₁) c e (Function.update y (Sum.inr q) 0)).det,
      ∑ i, (cbM1 a b y *ᵥ c q) i * ((cbM1 a b y * cbM2 (κ₁ := κ₁) c e (Function.update y (Sum.inr q) 0)).updateRow i
        (e q)).det, fun t => ?_⟩
    rw [cbM1_update_inr a b y q t, cbM2_update_inr c e y q t, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec, det_add_rankOne]
    ring

end GwExponent.Algebra

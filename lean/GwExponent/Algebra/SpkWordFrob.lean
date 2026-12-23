-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkWords
import GwExponent.Algebra.SpkFrob

/-!
# Counting the words: summed Frobenius norms of word products (package `SpkWordFrob`)

If `∑_k |R_k v|² ≤ c |v|²` for all `v` (i.e. `∑ R_kᴴ R_k ≤ c I`), then for every matrix `X`
  `∑_{|w| = j} ‖R_w X‖_F² ≤ c^j ‖X‖_F²`, and hence `∑_{|w| = j+1} ‖R_w‖_F² ≤ c^j ∑_k ‖R_k‖_F²`.

Source: SPIKE.md Thm 1 step 5 (row contraction `Φ(X) = ∑ D_rᴴ X D_r`, `tr Φ⁸(I) ≤ tr Φ(I)`); here unnormalised
(`c = 2σ²`), proved by peeling letters instead of the operator `Φ`. Same count: `j = 7` gives
`∑_{|w|=8} ‖R_w‖_F² ≤ (2σ²)⁷ ∑_k ‖R_k‖_F²`, which with `∑_k ‖R_k‖_F² = 4 hsSq` is the notes'
`∑_I ‖D_I‖_F² ≤ 2 d_eff` after the normalisation `D = R / (√2 σ)`.

Proof plan.
1. Helper (private): for `Y : Matrix n p ℂ`, `∑_k cfrob (R k * Y) ≤ c * cfrob Y`. Column form: `(R k * Y) a b =
   (R k *ᵥ (fun a => Y a b)) a` (`Matrix.mul_apply`, `Matrix.mulVec`, `dotProduct`), so
   `cfrob (R k * Y) = ∑_b cnsq (R k *ᵥ Y_col b)` (`Finset.sum_comm`); apply `hR` to each column, sum.
2. `sum_cfrob_wprod_mul`: induction on `j` generalizing nothing (X fixed). `j = 0`: the empty word, `wprod = 1`,
   `one_mul`, `pow_zero`. Step: `sum_fin_succ_cons`, `wprod_cons`, `Matrix.mul_assoc`, swap sums
   (`Finset.sum_comm`), helper with `Y = wprod R w * X`, `Finset.mul_sum`, induction hypothesis, `pow_succ`.
3. `sum_cfrob_wprod_succ`: `sum_fin_succ_snoc`, `wprod_snoc`, `Finset.sum_comm`, step 2 with `X = R a`
   (`p = n`), `Finset.mul_sum`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Column form of the Frobenius norm: `cfrob X = ∑_b |X_{·b}|²`. -/
private theorem cfrob_eq_sum_cols' {p : Type*} [Fintype p] (X : Matrix n p ℂ) :
    cfrob X = ∑ b, cnsq (fun a => X a b) := by
  unfold cfrob cnsq
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- Column by column, the Frobenius norm of `R * Y` is the sum of `|R x_b|²` over the columns `x_b` of `Y`. -/
private theorem cfrob_mul_eq_sum {p : Type*} [Fintype p] (R : Matrix n n ℂ) (Y : Matrix n p ℂ) :
    cfrob (R * Y) = ∑ b, cnsq (R *ᵥ fun a => Y a b) := by
  rw [cfrob_eq_sum_cols']
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcol : (fun a => (R * Y) a b) = R *ᵥ fun a => Y a b := by
    funext a
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]

omit [DecidableEq n] in
/-- Row contraction on the left: `∑_k ‖R_k Y‖_F² ≤ c ‖Y‖_F²` when `∑_k |R_k v|² ≤ c |v|²` for all `v`. -/
private theorem sum_cfrob_mul_le {κ : Type*} [Fintype κ] {p : Type*} [Fintype p] (R : κ → Matrix n n ℂ)
    {c : ℝ} (hR : ∀ v : n → ℂ, ∑ k, cnsq (R k *ᵥ v) ≤ c * cnsq v) (Y : Matrix n p ℂ) :
    ∑ k, cfrob (R k * Y) ≤ c * cfrob Y := by
  calc ∑ k, cfrob (R k * Y) = ∑ b, ∑ k, cnsq (R k *ᵥ fun a => Y a b) := by
        simp only [cfrob_mul_eq_sum]
        exact Finset.sum_comm
    _ ≤ ∑ b, c * cnsq (fun a => Y a b) := Finset.sum_le_sum fun b _ => hR _
    _ = c * cfrob Y := by rw [cfrob_eq_sum_cols', Finset.mul_sum]

theorem sum_cfrob_wprod_mul (R : κ → Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ v : n → ℂ, ∑ k, cnsq (R k *ᵥ v) ≤ c * cnsq v) (j : ℕ) {p : Type*} [Fintype p]
    (X : Matrix n p ℂ) :
    ∑ w : Fin j → κ, cfrob (wprod R w * X) ≤ c ^ j * cfrob X := by
  induction j with
  | zero => simp [wprod]
  | succ j ih =>
    rw [sum_fin_succ_cons]
    have h1 : ∀ (a : κ) (w : Fin j → κ),
        cfrob (wprod R (Fin.cons a w : Fin (j + 1) → κ) * X) = cfrob (R a * (wprod R w * X)) := by
      intro a w
      rw [wprod_cons, Matrix.mul_assoc]
    simp only [h1]
    rw [Finset.sum_comm]
    calc ∑ w : Fin j → κ, ∑ a, cfrob (R a * (wprod R w * X))
        ≤ ∑ w : Fin j → κ, c * cfrob (wprod R w * X) :=
          Finset.sum_le_sum fun w _ => sum_cfrob_mul_le R hR (wprod R w * X)
      _ = c * ∑ w : Fin j → κ, cfrob (wprod R w * X) := by rw [Finset.mul_sum]
      _ ≤ c * (c ^ j * cfrob X) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (j + 1) * cfrob X := by ring

theorem sum_cfrob_wprod_succ (R : κ → Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ v : n → ℂ, ∑ k, cnsq (R k *ᵥ v) ≤ c * cnsq v) (j : ℕ) :
    ∑ w : Fin (j + 1) → κ, cfrob (wprod R w) ≤ c ^ j * ∑ k, cfrob (R k) := by
  rw [sum_fin_succ_snoc]
  simp only [wprod_snoc]
  rw [Finset.sum_comm]
  calc ∑ a : κ, ∑ w : Fin j → κ, cfrob (wprod R w * R a)
      ≤ ∑ a : κ, c ^ j * cfrob (R a) :=
        Finset.sum_le_sum fun a _ => sum_cfrob_wprod_mul R hc hR j (R a)
    _ = c ^ j * ∑ k, cfrob (R k) := by rw [Finset.mul_sum]

end GwExponent.Algebra

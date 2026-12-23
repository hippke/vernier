-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Word matrices of a linear representation (package `WordMatrix`)

For `R : LinRep ι r` and `M(y) = ∑ yᵢ Aᵢ`:
* `∑_{|w|=j} y_w · wordMat w = M(y)^j`;
* if `R.val I = g_I / k₀^{|I|}` then `∑_{|I|=j} g_I y_I = k₀^j ω ⬝ M(y)^j γ`;
* contractivity iterates: `∑_{|w|=j} ‖wordMat w x‖² ≤ ‖x‖²`, so `∑_{|w|=j} ‖wordMat w‖_F² ≤ r`;
* `‖M(y) x‖² ≤ ‖y‖² ‖x‖²` (so `‖M‖ ≤ h` on the chirp).

Source: ORDERED.md sect. 2 (`‖M‖_op ≤ h`, `∑_{|I|=8} ‖D_I‖_F² ≤ r`), LOWER.md Thm 2.1 proof.

Proof plan.
1. `sum_wordMat_eq_pow`: induction on `j`; `Fin.consEquiv`/`Fin.sum_univ_succ`-style split of
   `∑_{w : Fin (j+1) → ι}` into `∑_i ∑_{w'}`, `List.ofFn_succ`, `LinRep.wordMat` (cons case),
   `pow_succ`, `Finset.sum_mul`, `Finset.mul_sum`, `smul_mul_smul`.
2. `wordPart_eq_rep`: `g I = k₀^{|I|} R.val I` (`List.length_ofFn`), `Matrix.dotProduct_sum`/`Matrix.sum_mulVec`
   (linearity of `mulVec` in the matrix), step 1.
3. `contractive_words`: induction on `j`, `Matrix.mulVec_mulVec`, apply contractivity to `wordMat w' x`
   after summing over the last letter (use the cons split with `wordMat (i :: I) = wordMat I * A i`:
   `∑_i ∑_{w'} ‖W_{w'} (A_i x)‖² ≤ ∑_i ‖A_i x‖² ≤ ‖x‖²`).
4. `frob_words_le`: `frob A = ∑_b nsq (A.mulVec (Pi.single b 1))` (`Matrix.mulVec_single`), then step 3 with
   `x = e_b` and `nsq e_b = 1`; `Finset.sum_comm`, `Finset.card_univ`, `Fintype.card_fin`.
5. `op_mulVec_nsq_le`: `M x = ∑ yᵢ Aᵢ x`; per coordinate Cauchy-Schwarz
   `(∑ yᵢ (Aᵢx)_a)² ≤ (∑ yᵢ²)(∑ (Aᵢx)_a²)` (`Finset.sum_mul_sq_le_sq_mul_sq`), sum over `a`, contractivity.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {r : ℕ}

/-- Splitting off the first letter: a sum over words of length `j + 1` is a double sum over the first
letter `a` and the tail `w : Fin j → ι`, written as `Fin.cons a w`. -/
private lemma sum_fin_succ_cons {β : Type*} [AddCommMonoid β] (j : ℕ) (F : (Fin (j + 1) → ι) → β) :
    ∑ w : Fin (j + 1) → ι, F w = ∑ a : ι, ∑ w : Fin j → ι, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) => ι).sum_comp F, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] in
/-- The first letter of a word is applied first, so it multiplies on the right:
`wordMat (a :: I) = wordMat I * A a`. -/
private lemma wordMat_ofFn_cons (R : LinRep ι r) (a : ι) {j : ℕ} (w : Fin j → ι) :
    R.wordMat (List.ofFn (Fin.cons a w : Fin (j + 1) → ι)) = R.wordMat (List.ofFn w) * R.A a := by
  rw [List.ofFn_succ]
  simp [LinRep.wordMat]

theorem sum_wordMat_eq_pow (R : LinRep ι r) (y : ι → ℝ) (j : ℕ) :
    ∑ w : Fin j → ι, (∏ t, y (w t)) • R.wordMat (List.ofFn w) = (R.op y) ^ j := by
  induction j with
  | zero => simp [LinRep.wordMat]
  | succ j ih =>
    rw [sum_fin_succ_cons (F := fun w => (∏ t, y (w t)) • R.wordMat (List.ofFn w)), pow_succ, ← ih]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, wordMat_ofFn_cons, LinRep.op,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
    rw [smul_mul_smul_comm]
    congr 1
    ring

theorem wordPart_eq_rep (R : LinRep ι r) (g : List ι → ℝ) {k0 : ℝ} (hk0 : k0 ≠ 0)
    (hval : ∀ I, R.val I = scaleLen k0 g I) (j : ℕ) (y : ι → ℝ) :
    wordPart g j y = k0 ^ j * (R.ω ⬝ᵥ ((R.op y) ^ j).mulVec R.γ) := by
  /- `g` is `k0^|I|` times the coefficient `val I`, on words of length `j`. -/
  have hg : ∀ w : Fin j → ι, g (List.ofFn w) = k0 ^ j * R.val (List.ofFn w) := by
    intro w
    have h := hval (List.ofFn w)
    simp only [scaleLen, List.length_ofFn] at h
    rw [h]
    field_simp
  unfold wordPart
  simp only [hg]
  rw [← sum_wordMat_eq_pow, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, LinRep.val]
  ring

/-- Contractivity iterates: `∑_{|w| = j} ‖W_w x‖² ≤ ‖x‖²`, by induction on the length (split off the first
letter, then apply the induction hypothesis to `A_a x`). -/
theorem contractive_words (R : LinRep ι r) (hR : R.Contractive) (j : ℕ) (x : Fin r → ℝ) :
    ∑ w : Fin j → ι, nsq ((R.wordMat (List.ofFn w)).mulVec x) ≤ nsq x := by
  induction j generalizing x with
  | zero => simp [LinRep.wordMat]
  | succ j ih =>
    rw [sum_fin_succ_cons (F := fun w => nsq ((R.wordMat (List.ofFn w)).mulVec x))]
    simp only [wordMat_ofFn_cons, ← Matrix.mulVec_mulVec]
    calc ∑ a : ι, ∑ w : Fin j → ι, nsq ((R.wordMat (List.ofFn w)).mulVec ((R.A a).mulVec x))
        ≤ ∑ a : ι, nsq ((R.A a).mulVec x) :=
          Finset.sum_le_sum fun a _ => ih _
      _ ≤ nsq x := hR.1 x

/-- The Frobenius norm is the sum of the squared norms of the columns `A e_b`. -/
private lemma frob_eq_sum_col (A : Matrix (Fin r) (Fin r) ℝ) :
    frob A = ∑ b : Fin r, nsq (A.mulVec (Pi.single b 1)) := by
  simp only [frob, nsq, Matrix.mulVec_single_one, Matrix.col_apply]
  exact Finset.sum_comm

/-- Summed Frobenius norms of the word matrices are bounded by the dimension. -/
theorem frob_words_le (R : LinRep ι r) (hR : R.Contractive) (j : ℕ) :
    ∑ w : Fin j → ι, frob (R.wordMat (List.ofFn w)) ≤ r := by
  have hsingle : ∀ b : Fin r, nsq (Pi.single b (1 : ℝ)) = 1 := by
    intro b
    simp [nsq, Pi.single_apply]
  calc ∑ w : Fin j → ι, frob (R.wordMat (List.ofFn w))
      = ∑ w : Fin j → ι, ∑ b : Fin r, nsq ((R.wordMat (List.ofFn w)).mulVec (Pi.single b 1)) :=
        Finset.sum_congr rfl fun w _ => frob_eq_sum_col _
    _ = ∑ b : Fin r, ∑ w : Fin j → ι, nsq ((R.wordMat (List.ofFn w)).mulVec (Pi.single b 1)) :=
        Finset.sum_comm
    _ ≤ ∑ b : Fin r, nsq (Pi.single b (1 : ℝ)) :=
        Finset.sum_le_sum fun b _ => contractive_words R hR j _
    _ = r := by simp [hsingle]

/-- `‖M(y) x‖² ≤ ‖y‖² ‖x‖²`: per coordinate Cauchy-Schwarz, then contractivity. -/
theorem op_mulVec_nsq_le (R : LinRep ι r) (hR : R.Contractive) (y : ι → ℝ) (x : Fin r → ℝ) :
    nsq ((R.op y).mulVec x) ≤ (∑ i, y i ^ 2) * nsq x := by
  have hmv : ∀ a : Fin r, ((R.op y).mulVec x) a = ∑ i, y i * (R.A i).mulVec x a := by
    intro a
    simp [LinRep.op, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply]
  calc nsq ((R.op y).mulVec x)
      = ∑ a : Fin r, (∑ i, y i * (R.A i).mulVec x a) ^ 2 := by
        simp only [nsq, hmv]
    _ ≤ ∑ a : Fin r, (∑ i, y i ^ 2) * ∑ i, ((R.A i).mulVec x a) ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, y i ^ 2) * ∑ i, nsq ((R.A i).mulVec x) := by
        simp only [nsq, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ (∑ i, y i ^ 2) * nsq x :=
        mul_le_mul_of_nonneg_left (hR.1 x) (Finset.sum_nonneg fun i _ => sq_nonneg _)

end GwExponent.Algebra

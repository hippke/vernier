-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValDefs

/-!
# Frame bound for powers of a word sum (package `ValTensorPow`)

Statement. Let `R(θ) = ∑_{w : Fin j → ι} c_w ∏ₜ μ_{θ, w t}` (a word series of length `j`). Then `R^q` is the
word series of length `q j` with the tensor-power coefficients `tensorCoef c q` (concatenation of `q` words
of length `j`; distinct tuples give distinct words), whose squared norm is `‖c‖^{2q}`. Hence a frame bound at
length `q j` with constant `K` gives
  `E_θ R(θ)^{2q} ≤ K ‖c‖^{2q}`.
This is the step "R_j^{q_j} is a word series of length j q_j ≥ 8 with tensor-product coefficients of norm
‖f_j‖^{q_j}" of VALIANT.md Lemma 4.

Source: VALIANT.md 3.2, Lemma 4, proof.

Proof plan.
1. `pow_wordSum_eq`: `R^q = ∏_{k : Fin q} R` (`Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`);
   `Finset.prod_univ_sum` / `Fintype.prod_sum` turns it into `∑_{ws : Fin q → Fin j → ι} ∏_k (c (ws k) ∏ₜ μ (ws k t))`.
   Reindex with the equivalence `e : (Fin q → Fin j → ι) ≃ (Fin (q * j) → ι)`,
   `e = (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))`
   (i.e. `e ws s = ws (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2`), via `Equiv.sum_comp`.
   Then `∏_k c (ws k) = tensorCoef c q (e ws)` (`Equiv.symm_apply_apply`) and
   `∏_k ∏_t μ (ws k t) = ∏_s μ (e ws s)` (`Fintype.prod_prod_type`, `Equiv.prod_comp finProdFinEquiv`).
   `Finset.prod_mul_distrib` separates the coefficient and the `μ` products.
2. `sum_tensorCoef_sq`: same reindexing; `(∏_k c(ws k))² = ∏_k c(ws k)²` (`Finset.prod_pow`) and
   `∑_{ws} ∏_k c(ws k)² = ∏_k ∑_w c w² = (∑_w c w²)^q` (`Fintype.prod_sum` read backwards, `prod_const`).
3. `frame_pow`: `R^{2q} = (R^q)²` (`pow_mul`, `mul_comm`), step 1, `hK (tensorCoef c q)`, step 2.
-/

open Finset

namespace GwExponent.Algebra

section WordReindex

variable {ι : Type*}

/-- Reindexing of word tuples: a tuple `ws : Fin q → Fin j → ι` of `q` blocks of length `j` is the
word `W : Fin (q * j) → ι` obtained by concatenating the blocks. -/
private def wordEquiv (q j : ℕ) (ι : Type*) : (Fin q → Fin j → ι) ≃ (Fin (q * j) → ι) :=
  (Equiv.curry (Fin q) (Fin j) ι).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))

/-- The concatenated word: the `s`-th letter of `wordEquiv ws` is letter `(finProdFinEquiv.symm s).2`
of block `(finProdFinEquiv.symm s).1`. -/
private lemma wordEquiv_apply {q j : ℕ} (ws : Fin q → Fin j → ι) (s : Fin (q * j)) :
    wordEquiv q j ι ws s = ws (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 := rfl

/-- The tensor coefficient of a concatenated word is the product of the block coefficients. -/
private lemma tensorCoef_wordEquiv {j : ℕ} (c : (Fin j → ι) → ℝ) (q : ℕ) (ws : Fin q → Fin j → ι) :
    tensorCoef c q (wordEquiv q j ι ws) = ∏ k, c (ws k) := by
  unfold tensorCoef
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  funext t
  simp [wordEquiv_apply]

/-- Products of block sums: `∏_k ∏_t y (ws k t) = ∏_s y (W s)` for the concatenated word `W`. -/
private lemma prod_wordEquiv (q j : ℕ) (y : ι → ℝ) (ws : Fin q → Fin j → ι) :
    ∏ k : Fin q, ∏ t : Fin j, y (ws k t) = ∏ s : Fin (q * j), y (wordEquiv q j ι ws s) := by
  rw [← Fintype.prod_prod_type' (f := fun k t => y (ws k t))]
  rw [← Equiv.prod_comp finProdFinEquiv.symm (fun p : Fin q × Fin j => y (ws p.1 p.2))]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [wordEquiv_apply]

/-- Per-tuple identity behind `pow_wordSum_eq`. -/
private lemma prod_block_eq {j : ℕ} (c : (Fin j → ι) → ℝ) (y : ι → ℝ) (q : ℕ)
    (ws : Fin q → Fin j → ι) :
    ∏ k : Fin q, (c (ws k) * ∏ t, y (ws k t)) =
      tensorCoef c q (wordEquiv q j ι ws) * ∏ s, y (wordEquiv q j ι ws s) := by
  rw [Finset.prod_mul_distrib, tensorCoef_wordEquiv, prod_wordEquiv]

end WordReindex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem pow_wordSum_eq {j : ℕ} (c : (Fin j → ι) → ℝ) (y : ι → ℝ) (q : ℕ) :
    (∑ w : Fin j → ι, c w * ∏ t, y (w t)) ^ q =
      ∑ W : Fin (q * j) → ι, tensorCoef c q W * ∏ s, y (W s) := by
  rw [show (∑ w : Fin j → ι, c w * ∏ t, y (w t)) ^ q =
      ∏ _k : Fin q, ∑ w : Fin j → ι, c w * ∏ t, y (w t) by simp]
  rw [Fintype.prod_sum]
  rw [← (wordEquiv q j ι).sum_comp]
  exact Finset.sum_congr rfl fun ws _ => prod_block_eq c y q ws

theorem sum_tensorCoef_sq {j : ℕ} (c : (Fin j → ι) → ℝ) (q : ℕ) :
    ∑ W : Fin (q * j) → ι, tensorCoef c q W ^ 2 = (∑ w : Fin j → ι, c w ^ 2) ^ q := by
  rw [← (wordEquiv q j ι).sum_comp]
  simp only [tensorCoef_wordEquiv, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun _ w => c w ^ 2)]
  simp

theorem frame_pow (μ : Θ → ι → ℝ) {j q : ℕ} {K : ℝ} (hK : FrameBound μ (q * j) K)
    (c : (Fin j → ι) → ℝ) :
    eθ (fun θ => (∑ w : Fin j → ι, c w * ∏ t, μ θ (w t)) ^ (2 * q)) ≤
      K * (∑ w : Fin j → ι, c w ^ 2) ^ q := by
  have h1 : eθ (fun θ => (∑ w : Fin j → ι, c w * ∏ t, μ θ (w t)) ^ (2 * q)) =
      eθ (fun θ => (∑ W : Fin (q * j) → ι, tensorCoef c q W * ∏ s, μ θ (W s)) ^ 2) := by
    unfold eθ
    congr 1
    refine Finset.sum_congr rfl fun θ _ => ?_
    dsimp only
    rw [← pow_wordSum_eq c (μ θ) q, ← pow_mul, mul_comm 2 q]
  rw [h1, ← sum_tensorCoef_sq c q]
  exact hK (tensorCoef c q)

end GwExponent.Algebra

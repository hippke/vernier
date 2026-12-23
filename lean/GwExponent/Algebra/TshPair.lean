-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshDefs

/-!
# Pair grouping and the projection matrix (package `TshPair`)

Source: `TREESHARED.md` sect. 2, Lemma P4 (proof).

* `tsh_pair_fst`, `tsh_pair_snd`: `(tshPairEquiv ι w k).1 = w (finProdFinEquiv (k, 0))`, `.2 = w (finProdFinEquiv (k, 1))`.
* `tsh_prod_pair`: `∏_{t : Fin 8} y (w t) = ∏_{k : Fin 4} y (pair k).1 * y (pair k).2`.
* `tsh_formSq_pair`: `rspFormSq e y = ∑_{p : ι × ι} tshP e p.1 p.2 * (y p.1 * y p.2)` (no orthonormality needed).
* `tsh_P_frob`: for orthonormal `e`, `∑_{p : ι × ι} tshP e p.1 p.2 ^ 2 = r` (`tr P² = rank P`).

Proof plan.
* `tsh_pair_fst/snd`: `rfl`, or `simp [tshPairEquiv, Equiv.arrowCongr_apply, Equiv.curry, finTwoArrowEquiv]`.
* `tsh_prod_pair`: `Fintype.prod_equiv finProdFinEquiv (fun q => y (w (finProdFinEquiv q))) _ (fun _ => rfl)` (reindex
  `Fin 8` as `Fin 4 × Fin 2`, used backwards), then `Fintype.prod_prod_type` and `Fin.prod_univ_two`, then rewrite with
  `tsh_pair_fst/snd`.
* `tsh_formSq_pair`: unfold `rspFormSq`, `tshP`; `sq`, `Finset.sum_mul_sum` turns `(∑ₖ eₐₖ yₖ)²` into `∑ᵢ ∑ⱼ`;
  `Finset.sum_comm` to move `∑ₐ` inside; `Fintype.sum_prod_type` for the `ι × ι` sum; `Finset.sum_mul`; `ring_nf` per term.
* `tsh_P_frob`: `tshP e i j ^ 2 = ∑ₐ ∑_b eₐᵢ eₐⱼ e_bᵢ e_bⱼ` (`sq`, `Finset.sum_mul_sum`); sum over `i, j`
  (`Fintype.sum_prod_type`), swap sums (`Finset.sum_comm`), factor `∑ᵢ eₐᵢ e_bᵢ * ∑ⱼ eₐⱼ e_bⱼ` (`Finset.sum_mul_sum` backwards),
  `he a b` twice: `(if a = b then 1 else 0)²`; `Finset.sum_ite_eq`, `Finset.card_univ`, `Fintype.card_fin`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tsh_pair_fst (w : Fin 8 → ι) (k : Fin 4) :
    (tshPairEquiv ι w k).1 = w (finProdFinEquiv (k, (0 : Fin 2))) := by rfl

theorem tsh_pair_snd (w : Fin 8 → ι) (k : Fin 4) :
    (tshPairEquiv ι w k).2 = w (finProdFinEquiv (k, (1 : Fin 2))) := by rfl

theorem tsh_prod_pair (y : ι → ℝ) (w : Fin 8 → ι) :
    ∏ t, y (w t) = ∏ k : Fin 4, (y (tshPairEquiv ι w k).1 * y (tshPairEquiv ι w k).2) := by
  have h1 : ∏ q : Fin 4 × Fin 2, y (w (finProdFinEquiv q)) = ∏ t, y (w t) :=
    Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)
  rw [← h1, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_two]
  rw [tsh_pair_fst, tsh_pair_snd]

theorem tsh_formSq_pair {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) :
    rspFormSq e y = ∑ p : ι × ι, tshP e p.1 p.2 * (y p.1 * y p.2) := by
  have key : ∀ a : Fin r, (∑ k, e a k * y k) ^ 2 = ∑ i, ∑ j, e a i * e a j * (y i * y j) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold rspFormSq
  simp only [key, tshP]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem tsh_P_frob {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) :
    ∑ p : ι × ι, tshP e p.1 p.2 ^ 2 = (r : ℝ) := by
  have h2 : ∀ i j : ι, tshP e i j ^ 2 = ∑ a, ∑ b, (e a i * e b i) * (e a j * e b j) := by
    intro i j
    unfold tshP
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : ∀ a b : Fin r, ∑ i, ∑ j, (e a i * e b i) * (e a j * e b j)
      = (∑ i, e a i * e b i) * (∑ j, e a j * e b j) := by
    intro a b
    rw [Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [h2]
  have hswap : ∑ i, ∑ j, ∑ a, ∑ b, (e a i * e b i) * (e a j * e b j)
      = ∑ a, ∑ b, ∑ i, ∑ j, (e a i * e b i) * (e a j * e b j) := by
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, (e a i * e b i) * (e a j * e b j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, (e a i * e b i) * (e a j * e b j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, (e a i * e b i) * (e a j * e b j) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, (e a i * e b i) * (e a j * e b j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hO : ∀ a b : Fin r, ∑ i, e a i * e b i = if a = b then 1 else 0 := he
  rw [hswap]
  simp only [h3, hO]
  simp

end GwExponent.Algebra

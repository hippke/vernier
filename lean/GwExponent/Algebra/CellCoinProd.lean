-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellInj

/-!
# Product coin weights of the hybrids (package `CellCoinProd`)

Source: CELL.md Thm 6.1 proof ("E_b = rows 1..b replaced by (I, g'), with g' drawn from P₀(f | I) by public coins").
A coin of row `b` is a table `t : board → atom → α` drawn with independent factors `hybKer` (`hybW`); rows are independent
(`coinW`).

* `cell_hybKer_nonneg`, `cell_hybKer_sum`, `cell_hybKer_real` (on realised atoms the kernel is `P₀(msg = a | atom)`).
* `cell_hybW_nonneg`, `cell_hybW_sum`, `cell_hybW_marg` (`Σ_t hybW b t · 1[t σ i = a] = hybKer b σ a i`).
* `cell_coinW_nonneg`, `cell_coinW_sum`, `cell_coinW_resample` (redrawing the coin of row `j` does not change the law).

Proof plan. `hybKer`: `split_ifs`, `cell_cellCond_nonneg`, `cell_cellCond_sum` (realised `i = part b σ x`),
`Finset.sum_ite_eq'`. `hybW`: `Finset.prod_univ_sum` (`∏_{(σ,i)} Σ_a k = Σ_t ∏ k(t σ i)`; curry with
`Fintype.sum_prod_type'`/`Equiv.curry` or work with `Finset.prod_univ_sum` twice), `Finset.prod_eq_one`. Marginal:
same with the factor at `(σ, i)` replaced by `k · 1[· = a]` (`Finset.prod_univ_sum`, then `Finset.prod_eq_single`-type
evaluation: `∏_{(σ',i')} (Σ_a' f) = k σ i a`). `coinW`: same pattern over rows. `cell_coinW_resample`: split `u` as
`(u j, u off j)` (`Equiv.piSplitAt` or `Fintype.sum_equiv (Equiv.funSplitAt j _)`), `coinW u = hybW j (u j) · Π_{b≠j}`,
`Function.update` only changes the `j` entry, then `cell_hybW_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] {K : ℕ}

namespace TwoLayer

/-- Sum over all coin tables of a product of independent per-cell factors (a product of sums, `Fintype.prod_sum`). -/
private theorem coin_sum_prod_sum {Ι' α' : Type*} [Fintype Ι'] [DecidableEq Ι'] [Fintype α'] [DecidableEq α']
    {σ' : Type*} [Fintype σ'] [DecidableEq σ'] (G : σ' → Ι' → α' → ℝ) :
    ∑ t : σ' → Ι' → α', ∏ σ, ∏ i, G σ i (t σ i) = ∏ σ, ∏ i, ∑ a, G σ i a := by
  have h1 : ∀ σ, ∏ i, ∑ a, G σ i a = ∑ g : Ι' → α', ∏ i, G σ i (g i) := fun σ =>
    Fintype.prod_sum fun i a => G σ i a
  rw [Finset.prod_congr rfl fun σ _ => h1 σ]
  exact (Fintype.prod_sum fun σ (g : Ι' → α') => ∏ i, G σ i (g i)).symm

/-- Resampling identity for a product weight `h (u j) * R u` on `n → X`, with `R` blind to coordinate `j` and `∑ h = 1`:
resampling coordinate `j` from `h` leaves `∑ u, h (u j) R u F u` unchanged. -/
private theorem coin_resample_general {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    (j : n) (h : X → ℝ) (R : (n → X) → ℝ) (hR : ∀ u s, R (Function.update u j s) = R u) (hh : ∑ s, h s = 1)
    (F : (n → X) → ℝ) :
    ∑ u, h (u j) * R u * ∑ t, h t * F (Function.update u j t) = ∑ u, h (u j) * R u * F u := by
  obtain ⟨D, hD⟩ : ∃ D : X → ℝ, ∀ t, D t = ∑ w ∈ Finset.univ.filter (fun w : n → X => w j = t), R w * F w :=
    ⟨_, fun t => rfl⟩
  have fib : ∀ g : (n → X) → ℝ, ∑ u, g u = ∑ s, ∑ u ∈ Finset.univ.filter (fun u : n → X => u j = s), g u :=
    fun g => (Finset.sum_fiberwise Finset.univ (fun u : n → X => u j) g).symm
  -- shifting the coordinate `j` of a fibre to the value `t` gives `D t`
  have shift : ∀ s t, ∑ u ∈ Finset.univ.filter (fun u : n → X => u j = s), R u * F (Function.update u j t) = D t := by
    intro s t
    rw [hD t]
    refine Finset.sum_nbij' (fun u => Function.update u j t) (fun w => Function.update w j s) ?_ ?_ ?_ ?_ ?_
    · intro u _
      simp
    · intro w _
      simp
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Function.update_idem, ← hu, Function.update_eq_self]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Function.update_idem, ← hw, Function.update_eq_self]
    · intro u _
      rw [hR u t]
  have hLHS : ∑ u, h (u j) * R u * ∑ t, h t * F (Function.update u j t) = ∑ t, h t * D t := by
    rw [fib]
    have inner : ∀ s, ∑ u ∈ Finset.univ.filter (fun u : n → X => u j = s),
        h (u j) * R u * ∑ t, h t * F (Function.update u j t) = h s * ∑ t, h t * D t := by
      intro s
      have e1 : ∑ u ∈ Finset.univ.filter (fun u : n → X => u j = s),
          R u * ∑ t, h t * F (Function.update u j t) = ∑ t, h t * D t := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [← shift s t, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [← e1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
      ring
    rw [Finset.sum_congr rfl (fun s _ => inner s), ← Finset.sum_mul, hh, one_mul]
  have hRHS : ∑ u, h (u j) * R u * F u = ∑ t, h t * D t := by
    rw [fib]
    apply Finset.sum_congr rfl
    intro s _
    rw [hD s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
    ring
  rw [hLHS, hRHS]

theorem cell_hybKer_nonneg (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) (σ : Fin K → Option α) (a : α) (i : Ι) : 0 ≤ T.hybKer part b σ a i := by
  unfold hybKer
  split_ifs <;> first | exact cell_cellCond_nonneg _ _ _ _ | norm_num

theorem cell_hybKer_sum (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) (σ : Fin K → Option α) (i : Ι) : ∑ a, T.hybKer part b σ a i = 1 := by
  by_cases h : ∃ x, part b σ x = i
  · obtain ⟨x0, rfl⟩ := h
    have hr : ∀ a, T.hybKer part b σ a (part b σ x0) =
        cellCond (part b σ) (T.msg b σ) a (part b σ x0) := fun a => by
      unfold hybKer
      rw [if_pos ⟨x0, rfl⟩]
    simp only [hr]
    exact cell_cellCond_sum _ _ x0
  · have hr : ∀ a, T.hybKer part b σ a i = if a = T.msg b σ (fun _ => false) then 1 else 0 := fun a => by
      unfold hybKer
      rw [if_neg h]
    simp only [hr]
    simp

theorem cell_hybKer_real (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) (σ : Fin K → Option α) (x : ι → Bool) (a : α) :
    T.hybKer part b σ a (part b σ x) = cellCond (part b σ) (T.msg b σ) a (part b σ x) := by
  unfold hybKer
  rw [if_pos ⟨x, rfl⟩]

theorem cell_hybW_nonneg (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) (t : (Fin K → Option α) → Ι → α) : 0 ≤ T.hybW part b t := by
  unfold hybW
  exact Finset.prod_nonneg fun σ _ => Finset.prod_nonneg fun i _ => cell_hybKer_nonneg _ _ _ _ _ _

theorem cell_hybW_sum (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) : ∑ t, T.hybW part b t = 1 := by
  have h := coin_sum_prod_sum (σ' := Fin K → Option α) (Ι' := Ι) (α' := α)
    (fun σ i a => T.hybKer part b σ a i)
  unfold hybW
  rw [h]
  simp [cell_hybKer_sum]

theorem cell_hybW_marg (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (b : Fin K) (σ : Fin K → Option α) (i : Ι) (a : α) :
    ∑ t, T.hybW part b t * (if t σ i = a then 1 else 0) = T.hybKer part b σ a i := by
  have key : ∀ t : (Fin K → Option α) → Ι → α,
      T.hybW part b t * (if t σ i = a then 1 else 0) =
        ∏ σ', ∏ i', (T.hybKer part b σ' (t σ' i') i' *
          (if σ' = σ then (if i' = i then (if t σ' i' = a then 1 else 0) else 1) else 1)) := by
    intro t
    have hind : ∏ σ', ∏ i', (if σ' = σ then (if i' = i then (if t σ' i' = a then (1:ℝ) else 0) else 1) else 1)
        = if t σ i = a then 1 else 0 := by
      rw [Finset.prod_eq_single σ]
      · rw [Finset.prod_eq_single i]
        · simp
        · intro i' _ hi'
          simp [hi']
        · intro h
          exact absurd (Finset.mem_univ i) h
      · intro σ' _ hσ'
        simp [hσ']
      · intro h
        exact absurd (Finset.mem_univ σ) h
    unfold hybW
    rw [← hind]
    simp only [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun t _ => key t)]
  refine (coin_sum_prod_sum (σ' := Fin K → Option α) (Ι' := Ι) (α' := α)
    (fun σ' i' a' => T.hybKer part b σ' a' i' *
      (if σ' = σ then (if i' = i then (if a' = a then 1 else 0) else 1) else 1))).trans ?_
  rw [Finset.prod_eq_single σ]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi', cell_hybKer_sum]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro σ' _ hσ'
    simp [hσ', cell_hybKer_sum]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem cell_coinW_nonneg (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (u : Fin K → (Fin K → Option α) → Ι → α) : 0 ≤ T.coinW part u := by
  unfold coinW
  exact Finset.prod_nonneg fun b _ => cell_hybW_nonneg _ _ _ _

theorem cell_coinW_sum (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) :
    ∑ u, T.coinW part u = 1 := by
  have h := Fintype.prod_sum (fun (b : Fin K) (t : (Fin K → Option α) → Ι → α) => T.hybW part b t)
  unfold coinW
  rw [← h]
  simp [cell_hybW_sum]

theorem cell_coinW_resample (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (j : Fin K) (F : (Fin K → (Fin K → Option α) → Ι → α) → ℝ) :
    ∑ u, T.coinW part u * ∑ t, T.hybW part j t * F (Function.update u j t) = ∑ u, T.coinW part u * F u := by
  have hsplit : ∀ u, T.coinW part u = T.hybW part j (u j) * ∏ b ∈ Finset.univ.erase j, T.hybW part b (u b) := by
    intro u
    unfold coinW
    exact (Finset.mul_prod_erase Finset.univ (fun b => T.hybW part b (u b)) (Finset.mem_univ j)).symm
  have hR : ∀ (u : Fin K → (Fin K → Option α) → Ι → α) (s : (Fin K → Option α) → Ι → α),
      ∏ b ∈ Finset.univ.erase j, T.hybW part b (Function.update u j s b) =
        ∏ b ∈ Finset.univ.erase j, T.hybW part b (u b) := by
    intro u s
    apply Finset.prod_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  simp only [hsplit]
  exact coin_resample_general j (T.hybW part j) (fun u => ∏ b ∈ Finset.univ.erase j, T.hybW part b (u b))
    hR (cell_hybW_sum T part j) F

end TwoLayer

end GwExponent.Algebra

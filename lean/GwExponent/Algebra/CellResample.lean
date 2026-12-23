-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellInj
import GwExponent.Algebra.CellRectProd

/-!
# The public-coin resample of one row message (package `CellResample`)

Source: CELL.md Thm 5.1 (`E'`: "g1' drawn from s_·(I) with public coins, independently of x given I"; "the resampled
experiment is a column-rectangle transcript, so ST(1) applies to it").

Coins are tables `u : Ι → α` (one resampled message per atom) with product weights.
* `cell_exists_coins`: there are weights `r ≥ 0`, `Σ r = 1` on `Ι → α` with
  `Σ_u r u · 1[u (I x) = a] = P₀(g = a | I = I x)` for every input `x` and value `a`.
* `cell_lawRes_coins`: for such weights, the resampled law is the coin mixture of the deterministic experiments in which
  `g1` is replaced by `u ∘ I`: `lawRes P I s leaf = Σ_u r u · lawAug P I (u ∘ I) leaf`.
* `cell_coin_rect`: for a fixed coin table the transcript `(I, u(I), leaf_{u(I)})` is a rectangle transcript over the
  columns when `I` is a cell-rectangle partition and every leaf map is a column rectangle transcript.

Proof plan. `cell_exists_coins`: kernel `k i a = cellCond I g a i` if `i` is realised (`∃ x, I x = i`), else
`1[a = g (fun _ => false)]`; `r u = ∏_i k i (u i)`. `Σ_u ∏_i k i (u i) = ∏_i Σ_a k i a = 1` (`Finset.prod_univ_sum`,
`Fintype.piFinset_univ`, `cell_cellCond_sum`); the marginal identity is the same computation with the factor at `i = I x`
replaced by `k i a · 1[· = a]` (`Finset.prod_univ_sum` again, `Finset.prod_ite_eq`, or `Fintype.sum_pi_single`-style
splitting `Equiv.piSplitAt`). `cell_lawRes_coins`: unfold, `Finset.mul_sum`, `Finset.sum_comm`, marginal identity.
`cell_coin_rect`: `cell_rect_pair` twice; the middle component is a function of `I`; the leaf component: if `H x = H y`
then `I x = I y`, so the swap keeps `I` (`hI.2`) and hence the same leaf map `leaf (u (I x))` is used (`hleaf`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Marginal of a product of probability vectors: if every `k i` sums to `1`, then
`∑_u (∏_i k i (u i)) · 1[u i₀ = a] = k i₀ a` over all coin tables `u`. -/
private lemma cellRes_marg {Ι α : Type*} [Fintype Ι] [DecidableEq Ι] [Fintype α] [DecidableEq α]
    (k : Ι → α → ℝ) (hk : ∀ i, ∑ b, k i b = 1) (i₀ : Ι) (a : α) :
    ∑ u : Ι → α, (∏ i, k i (u i)) * (if u i₀ = a then (1 : ℝ) else 0) = k i₀ a := by
  -- the same product with the factor at `i₀` restricted to the value `a`
  let h : Ι → α → ℝ := fun i b => k i b * (if i = i₀ then (if b = a then (1 : ℝ) else 0) else 1)
  have hpt : ∀ u : Ι → α, (∏ i, k i (u i)) * (if u i₀ = a then (1 : ℝ) else 0) = ∏ i, h i (u i) := by
    intro u
    have hsplit : ∏ i, h i (u i) = (∏ i, k i (u i)) *
        ∏ i, (if i = i₀ then (if u i = a then (1 : ℝ) else 0) else 1) := by
      rw [← Finset.prod_mul_distrib]
    rw [hsplit, Finset.prod_eq_single i₀ (fun i _ hi => if_neg hi) (fun hn => absurd (Finset.mem_univ i₀) hn)]
    simp
  simp only [hpt]
  have hprod := Finset.prod_univ_sum (fun _ : Ι => (Finset.univ : Finset α)) h
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod, Finset.prod_eq_single i₀]
  · simp [h]
  · intro i _ hi
    simp only [h, hi, if_false, mul_one]
    exact hk i
  · exact fun hn => absurd (Finset.mem_univ i₀) hn

open Classical in
/-- The coin kernel of the cell partition: `P₀(g = a | I = i)` on realised atoms `i`, and the point mass at the value
of the all-`false` input on unrealised atoms (so that it is a probability vector on every atom). -/
private noncomputable def cellKer {α Ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq Ι]
    (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (i : Ι) (a : α) : ℝ :=
  if ∃ x, I x = i then cellCond I g a i else if a = g (fun _ => false) then 1 else 0

/-- The coin kernel is nonnegative. -/
private lemma cellKer_nonneg {α Ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq Ι]
    (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (i : Ι) (a : α) : 0 ≤ cellKer I g i a := by
  unfold cellKer
  split_ifs
  · exact cell_cellCond_nonneg I g a i
  · norm_num
  · norm_num

/-- The coin kernel sums to `1` over the values `a`, on every atom. -/
private lemma cellKer_sum {α Ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq Ι]
    (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (i : Ι) : ∑ a, cellKer I g i a = 1 := by
  by_cases h : ∃ x, I x = i
  · obtain ⟨x, hx⟩ := h
    have hc : ∀ a, cellKer I g i a = cellCond I g a (I x) := by
      intro a
      unfold cellKer
      rw [if_pos (⟨x, hx⟩ : ∃ y, I y = i), hx]
    rw [Finset.sum_congr rfl fun a _ => hc a]
    exact cell_cellCond_sum I g x
  · unfold cellKer
    simp [h]

theorem cell_exists_coins {α Ι : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι]
    (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) :
    ∃ r : (Ι → α) → ℝ, (∀ u, 0 ≤ r u) ∧ ∑ u, r u = 1 ∧
      ∀ x a, ∑ u, r u * (if u (I x) = a then 1 else 0) = cellCond I g a (I x) := by
  refine ⟨fun u => ∏ i, cellKer I g i (u i), fun u => Finset.prod_nonneg fun i _ => cellKer_nonneg I g i (u i),
    ?_, ?_⟩
  · dsimp only
    have hprod := Finset.prod_univ_sum (fun _ : Ι => (Finset.univ : Finset α)) (fun i a => cellKer I g i a)
    rw [Fintype.piFinset_univ] at hprod
    rw [← hprod]
    exact Finset.prod_eq_one fun i _ => cellKer_sum I g i
  · intro x a
    rw [cellRes_marg (cellKer I g) (cellKer_sum I g) (I x) a]
    unfold cellKer
    rw [if_pos (⟨x, rfl⟩ : ∃ y, I y = I x)]

theorem cell_lawRes_coins {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι]
    [DecidableEq Lf] (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (g : (ι → Bool) → α)
    (leaf : α → (ι → Bool) → Lf) (r : (Ι → α) → ℝ)
    (hr : ∀ x a, ∑ u, r u * (if u (I x) = a then 1 else 0) = cellCond I g a (I x)) (t : Ι × α × Lf) :
    lawRes P I (fun a x => cellCond I g a (I x)) leaf t = ∑ u, r u * lawAug P I (fun x => u (I x)) leaf t := by
  have hs : ∀ x, cellCond I g t.2.1 (I x) = ∑ u, r u * (if u (I x) = t.2.1 then (1 : ℝ) else 0) :=
    fun x => (hr x t.2.1).symm
  unfold lawRes lawAug
  dsimp only
  simp only [hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hC : I x = t.1 ∧ leaf t.2.1 x = t.2.2
  · rw [if_pos hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u (I x) = t.2.1
    · have hC' : I x = t.1 ∧ u (I x) = t.2.1 ∧ leaf t.2.1 x = t.2.2 := ⟨hC.1, hu, hC.2⟩
      rw [if_pos hu, if_pos hC']
      ring
    · have hC' : ¬ (I x = t.1 ∧ u (I x) = t.2.1 ∧ leaf t.2.1 x = t.2.2) := fun h => hu h.2.1
      rw [if_neg hu, if_neg hC']
      ring
  · rw [if_neg hC, mul_zero]
    refine Eq.symm (Finset.sum_eq_zero fun u _ => ?_)
    have hn : ¬ (I x = t.1 ∧ u (I x) = t.2.1 ∧ leaf t.2.1 x = t.2.2) := fun h => hC ⟨h.1, h.2.2⟩
    rw [if_neg hn, mul_zero, mul_zero]

theorem cell_coin_rect {α Ι Lf : Type*} (B : Finset ι) (col : ι → κ) (I : (ι → Bool) → Ι)
    (hI : CellPartition B col I) (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, RectTranscript col (leaf a))
    (u : Ι → α) : RectTranscript col (fun x => (I x, u (I x), leaf (u (I x)) x)) := by
  obtain ⟨_, hIr⟩ := hI
  intro x y b hxy
  have h1 : I x = I y := congrArg Prod.fst hxy
  have h3 : leaf (u (I x)) x = leaf (u (I y)) y := congrArg (fun p => p.2.2) hxy
  have hz : I (fun j => if col j = b then y j else x j) = I x := hIr x y b h1
  have hl : leaf (u (I x)) x = leaf (u (I x)) y := by
    have hu : u (I x) = u (I y) := by rw [h1]
    rw [hu]
    rw [hu] at h3
    exact h3
  have hleaf' := hleaf (u (I x)) x y b hl
  show (I (fun j => if col j = b then y j else x j),
      u (I (fun j => if col j = b then y j else x j)),
      leaf (u (I (fun j => if col j = b then y j else x j))) (fun j => if col j = b then y j else x j))
    = (I x, u (I x), leaf (u (I x)) x)
  rw [hz, hleaf']

end GwExponent.Algebra

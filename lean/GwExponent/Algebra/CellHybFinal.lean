-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybBasic
import GwExponent.Algebra.CellRectProd

/-!
# The fully resampled hybrid is a coin mixture of rectangle transcripts (package `CellHybFinal`)

Source: CELL.md Thm 6.1 proof ("E_K is a transcript (coins; I_b's, g'_b's; column protocol) whose fibres given the
coins are column rectangles (as in Thm 4.2), with H₀(T | U) ≤ ln2 (K s + L)").

`cell_hyb_final`: for fixed coin tables `u`, the map `x ↦ (atoms of the resampled run, leaf)` with values in
`(Fin K → Ι) × Lf` is a rectangle transcript over the columns, and the acceptance of hybrid `K` factors through it with
a decision in `[0, 1]`.

Proof plan. The resampled board is a function of the atoms: define by recursion `bd : (Fin K → Ι) → ℕ → board`,
`bd i (n+1) = update (bd i n) n (u n (bd i n) (i n))`; show `hybStage K u x n = bd (atoms x) n` (induction, `n < K`).
Rectangle: if `H x = H y`, swap column `c` of `y` into `x` (= `x'`); by induction on `n` the boards of `x'` and `x` agree
at every stage and `part n σ x' = part n σ x` (`hpart n σ` is a rectangle transcript, `part n σ x = part n σ y` from
`H x = H y`); the leaf: same final board, `hT.2`. Decision: `G (i, l) = g (bd i K) l`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [DecidableEq α] {K : ℕ}

namespace TwoLayer

/-- Board after `n` steps of the fully resampled run, as a function of the atom tuple `i` alone: row `n` writes the
coin value `u n board (i n)`. -/
private def resBoard (u : Fin K → (Fin K → Option α) → Ι → α) (i : Fin K → Ι) : ℕ → (Fin K → Option α)
  | 0 => fun _ => none
  | n + 1 =>
      if h : n < K then
        Function.update (resBoard u i n) ⟨n, h⟩ (some (u ⟨n, h⟩ (resBoard u i n) (i ⟨n, h⟩)))
      else resBoard u i n

/-- The fully resampled hybrid board is `resBoard` at the atoms of the run: by induction on `n`, row `n` reads the
atom `part n (board before row n) x`, which is the atom entry of the same board. -/
private lemma hybStage_eq_resBoard (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (u : Fin K → (Fin K → Option α) → Ι → α)
    (x : ι → Bool) (n : ℕ) :
    T.hybStage part K u x n = resBoard u (fun b : Fin K => part b (T.hybStage part K u x b) x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · simp only [hybStage, resBoard, dif_pos hK, if_pos hK, ih]
    · simp only [hybStage, resBoard, dif_neg hK, ih]

/-- Swap lemma: if the atoms of `x` at its own boards agree with those of `y` (same row, same board), then exchanging
column `c` of `x` for that of `y` leaves every board of the fully resampled run unchanged. Induction on `n`; at row `n`
the cell-rectangle property of `part n σ` gives the same atom. -/
private lemma hybStage_swap_eq (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) (u : Fin K → (Fin K → Option α) → Ι → α)
    (x y : ι → Bool) (c : κ)
    (h : ∀ b : Fin K, part b (T.hybStage part K u x b) x = part b (T.hybStage part K u x b) y) (n : ℕ) :
    T.hybStage part K u (fun j => if T.col j = c then y j else x j) n = T.hybStage part K u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · have hrect := (hpart ⟨n, hK⟩ (T.hybStage part K u x n)).2 x y c (h ⟨n, hK⟩)
      simp only [hybStage, dif_pos hK, if_pos hK, ih, hrect]
    · simp only [hybStage, dif_neg hK, ih]

theorem cell_hyb_final (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ))
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1)
    (u : Fin K → (Fin K → Option α) → Ι → α) :
    RectTranscript T.col (fun x => ((fun b : Fin K => part b (T.hybStage part K u x b) x),
        T.leaf (T.hybStage part K u x K) x)) ∧
      ∃ G : (Fin K → Ι) × Lf → ℝ, (∀ t, 0 ≤ G t ∧ G t ≤ 1) ∧
        ∀ x, T.hybAcc part g K u x = G ((fun b : Fin K => part b (T.hybStage part K u x b) x),
          T.leaf (T.hybStage part K u x K) x) := by
  constructor
  · intro x y c hxy
    -- equal transcripts give equal atoms, hence equal boards at every stage
    have hAt : (fun b : Fin K => part b (T.hybStage part K u x b) x) =
        (fun b : Fin K => part b (T.hybStage part K u y b) y) := congrArg Prod.fst hxy
    have hst : ∀ n, T.hybStage part K u x n = T.hybStage part K u y n := by
      intro n
      rw [hybStage_eq_resBoard T part u x n, hybStage_eq_resBoard T part u y n]
      have hfun : (fun b : Fin K => part b (T.hybStage part K u x b) x) =
          (fun b : Fin K => part b (T.hybStage part K u y b) y) := hAt
      rw [hfun]
    have hleaf : T.leaf (T.hybStage part K u x K) x = T.leaf (T.hybStage part K u x K) y := by
      have h2 : T.leaf (T.hybStage part K u x K) x = T.leaf (T.hybStage part K u y K) y := congrArg Prod.snd hxy
      rw [h2, hst K]
    have hsw := hybStage_swap_eq T part hpart u x y c (fun b => by
      have h1 := congrFun hAt b
      rw [← hst b.val] at h1
      exact h1)
    dsimp only
    refine Prod.ext ?_ ?_
    · funext b
      dsimp only
      rw [hsw b.val]
      have h1 := congrFun hAt b
      rw [← hst b.val] at h1
      exact (hpart b (T.hybStage part K u x b.val)).2 x y c h1
    · rw [hsw K]
      exact (hT.2 (T.hybStage part K u x K)) x y c hleaf
  · refine ⟨fun t => g (resBoard u t.1 K) t.2, fun t => hg _ _, fun x => ?_⟩
    unfold hybAcc
    rw [hybStage_eq_resBoard T part u x K]

end TwoLayer

end GwExponent.Algebra

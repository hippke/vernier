-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadOTrace
import GwExponent.Streaming.WeakBlock

/-!
# The switch-number bound for oblivious programs, generic form (package `RereadOGap`)

Source: PIPE2.md Thm 2.1 (with the revealed set handled by zeroing means, see `RereadChirpSwitch`): a program
whose address sequence has `K` block changes is a rectangle transcript with `K + 2` states, so the weak-block lemma
(STREAMING (1), `Streaming.weak_block`) applies with `log |T| = (K + 2) log |St|`.

Statements.
* `obl_gap`: `(oGap μ O)² ≤ 4 Λ (switches blk O.reads + 2) log |St| + 100 ∑_b v_b²` under the hypotheses of
  `weak_block` (`|μ| ≤ 1/2`, operator-norm bound `hΛ`, block bounds `v_b ≤ 1`).
* `obl_gap_card`: the same with `v_b = |b| B` for `μ² ≤ B`, blocks of at most `ℓ` coordinates, `ℓ B ≤ 1`:
  `(oGap μ O)² ≤ 4 Λ (switches + 2) log |St| + 100 ℓ B² |ι|`.

Proof plan.
* `obl_gap`: `omachine_transcript O blk` gives `H`, `hH`, `g`, `hg`. Put `gR t = if g t then 1 else 0`
  (values in `[0,1]`); `O.acc = fun x => gR (H x)` (`funext`, `OMachine.acc`, `hg`). Apply `weak_block blk H hH μ hμ
  hΛ0 hΛ v hv hv1 gR _`; `Fintype.card (Fin K → St) = |St|^K` (`Fintype.card_fun`, `Fintype.card_fin`),
  `Real.log_pow`; rearrange (`oGap`, `Nat.cast_add`). Same as the `hWB`/`hlogT` block of `Streaming.streaming_bound`.
* `obl_gap_card`: `obl_gap` with `v b = (card of block b) * B`: `hv` from `Finset.sum_le_sum` (`μ² ≤ B`) and
  `Finset.sum_const`; `hv1` from `card ≤ ℓ`, `ℓ B ≤ 1`, `B ≥ 0` (`B ≥ μ² ≥ 0` needs `ι` nonempty; if `ι` is empty
  every block is empty and `v = 0`: handle by `B ≥ 0` hypothesis `hB0`). Then
  `∑_b v_b² ≤ (ℓ B) ∑_b v_b = ℓ B · B · |ι|` (`Finset.sum_le_sum`, `Finset.card_eq_sum_card_fiberwise`
  with `f = blk`, `Finset.sum_mul`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem obl_gap {ι κ Θ St : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Θ]
    [Nonempty Θ] [Fintype St] [DecidableEq St] (O : OMachine ι St) (blk : ι → κ)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) :
    oGap μ O ^ 2 ≤
      4 * Λ * ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) + 100 * ∑ b, v b ^ 2 := by
  obtain ⟨H, hH, g, hg⟩ := omachine_transcript O blk
  -- the decision as a `[0,1]`-valued function of the transcript
  have hgR : ∀ t : Fin (switches blk O.reads + 2) → St,
      0 ≤ (if g t then (1 : ℝ) else 0) ∧ (if g t then (1 : ℝ) else 0) ≤ 1 := fun t => by
    split_ifs <;> norm_num
  have hacc : O.acc = fun x => (if g (H x) then (1 : ℝ) else 0) := by
    funext x
    unfold OMachine.acc
    rw [hg x]
  have hW := weak_block blk H hH μ hμ hΛ0 hΛ v hv hv1 (fun t => if g t then (1 : ℝ) else 0) hgR
  have hlog : Real.log (Fintype.card (Fin (switches blk O.reads + 2) → St)) =
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  rw [hlog] at hW
  unfold oGap
  rw [hacc]
  simpa only [mul_assoc] using hW

theorem obl_gap_card {ι κ Θ St : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype Θ] [Nonempty Θ] [Fintype St] [DecidableEq St] (O : OMachine ι St) (blk : ι → κ)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) (hℓB : (ℓ : ℝ) * B ≤ 1) :
    oGap μ O ^ 2 ≤
      4 * Λ * ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) +
        100 * ℓ * B ^ 2 * Fintype.card ι := by
  -- the block energy bound `v b = |b| B` and the block sizes
  have hcard : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) ≤ ℓ := fun b =>
    by exact_mod_cast hℓ b
  have hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤
      ((univ.filter (fun j => blk j = b)).card : ℝ) * B := by
    intro θ b
    calc ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2
        ≤ ∑ j ∈ univ.filter (fun j => blk j = b), B := Finset.sum_le_sum fun j _ => hB θ j
      _ = ((univ.filter (fun j => blk j = b)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hv1 : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * B ≤ 1 := fun b =>
    (mul_le_mul_of_nonneg_right (hcard b) hB0).trans hℓB
  have hW := obl_gap O blk μ hμ hΛ0 hΛ _ hv hv1
  refine hW.trans ?_
  -- the squared block energies sum to at most `ℓ B² |ι|`
  have hsum : ∑ b, ((univ.filter (fun j => blk j = b)).card : ℝ) = Fintype.card ι := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := (univ : Finset κ))
      (f := blk) (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at h
    rw [h, Nat.cast_sum]
  have hsq : ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2 ≤
      (ℓ : ℝ) * B ^ 2 * Fintype.card ι := by
    calc ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2
        ≤ ∑ b, (ℓ : ℝ) * B * (((univ.filter (fun j => blk j = b)).card : ℝ) * B) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hc : 0 ≤ ((univ.filter (fun j => blk j = b)).card : ℝ) * B :=
            mul_nonneg (Nat.cast_nonneg _) hB0
          have : (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2 =
              ((univ.filter (fun j => blk j = b)).card : ℝ) * B *
                (((univ.filter (fun j => blk j = b)).card : ℝ) * B) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcard b) hB0) hc
      _ = (ℓ : ℝ) * B * (B * ∑ b, ((univ.filter (fun j => blk j = b)).card : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = (ℓ : ℝ) * B ^ 2 * Fintype.card ι := by
          rw [hsum]; ring
  have hfin : ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2 ≤
      (ℓ : ℝ) * B ^ 2 * Fintype.card ι := hsq
  nlinarith [hfin]

end GwExponent.Algebra

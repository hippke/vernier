-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsRect
import GwExponent.Algebra.YlTapeEnc
import GwExponent.Algebra.YlTapeDec

/-!
# The crossing transcript of a one-tape machine (package `YlTapeTrans`)

Source: LOCALITY.md sect. 1 (the protocol: intervals as parties, crossings as messages `(state, direction)`, a halt
needs a stop bit and the output; the protocol simulates the same computation for every offset).

Statements (`M.Halts`, `q ≥ 1`, any offset `o`, any budget `C`).
* `yl_tape_rect`: `ylTapeTrans M q o C` is a rectangle transcript for the interval blocks
  `j ↦ ylParty q o (M.pos j)`.
* `yl_tape_dec`: `ylTapeA (H x) ≤ acc x ≤ ylTapeA (H x) + ylTapeB (H x)` and `ylTapeB (H x) = 1[C < crossings]`.
* `yl_tape_card`: `|T| = (2|St| + 1)^C · 3`; `yl_tape_logb`: `log₂|T| = C log₂(2|St|+1) + log₂ 3`.

Proof plan.
* `yl_tape_rect`: `YlLocSys.yl_locsys_rect` with `S = ylTapeSys M q o`, `k0 = (M.q0, M.start)`,
  `σ0 x = (ylTapeInit M q o x).2`, `hdec = yl_tape_decodable M q hq o`, `hloc = yl_tape_local`,
  `hhalt = yl_tape_halts M q o hM`; the transcript is `ylTapeTrans` (`rfl`: `ylTapeInit M q o x` is the pair
  `((M.q0, M.start), (ylTapeInit M q o x).2)` by `Prod` eta).
* `yl_tape_dec`: unfold `ylTapeTrans`, `YlLocSys.trans`, `ylTapeA`, `ylTapeB`, `YlTape.acc`; rewrite with
  `yl_tape_nCross`, `yl_tape_haltT`, `yl_tape_final`; `by_cases hC : M.crossings q o x ≤ C`; `split_ifs`; `norm_num`
  (`acc ∈ {0, 1}`).
* `yl_tape_card`: `Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_fin`, `Fintype.card_option`,
  `Fintype.card_prod`, `Fintype.card_bool`; `ring`.
* `yl_tape_logb`: `Real.logb_mul`, `Real.logb_pow` (`Nat.cast` bookkeeping, positivity of the factors).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι St Γ : Type*} [Fintype ι] [DecidableEq ι] (M : YlTape ι St Γ)

/-- The crossing transcript of a one-tape machine is a rectangle transcript for the interval blocks. -/
theorem yl_tape_rect (hM : M.Halts) (q : ℕ) (hq : 1 ≤ q) (o : ℤ) (C : ℕ) :
    RectTranscript (fun j => ylParty q o (M.pos j)) (ylTapeTrans M q o C) := by
  exact (ylTapeSys M q o).yl_locsys_rect (yl_tape_decodable M q hq o) (fun j => ylParty q o (M.pos j))
    (M.q0, M.start) (fun x => (ylTapeInit M q o x).2)
    (fun π x y h => yl_tape_local M q o π x y h) (fun x => yl_tape_halts M q o hM x) C

/-- Acceptance and time-out decisions of the transcript sandwich the acceptance probability. -/
theorem yl_tape_dec (q : ℕ) (o : ℤ) (C : ℕ) (x : ι → Bool) :
    ylTapeA (ylTapeTrans M q o C x) ≤ M.acc x ∧
      M.acc x ≤ ylTapeA (ylTapeTrans M q o C x) + ylTapeB (ylTapeTrans M q o C x) ∧
      ylTapeB (ylTapeTrans M q o C x) = if C < M.crossings q o x then 1 else 0 := by
  have hN := yl_tape_nCross M q o x
  have hF := yl_tape_final M q o x
  have hT : ylTapeTrans M q o C x =
      ((fun i : Fin C => if (i : ℕ) < M.crossings q o x then
          some ((ylTapeSys M q o).msgAt (ylTapeInit M q o x) i) else none),
        if M.crossings q o x ≤ C then
          some (decide (M.out (M.cfg x (M.haltTime x)).1.1 = some true)) else none) := by
    unfold ylTapeTrans YlLocSys.trans
    rw [hN, yl_tape_haltT, hF]
  rw [hT]
  unfold ylTapeA ylTapeB YlTape.acc
  by_cases hC : M.crossings q o x ≤ C
  · have hC' : ¬ C < M.crossings q o x := by omega
    by_cases hA : M.out (M.cfg x (M.haltTime x)).1.1 = some true
    · simp [hC, hC', hA]
    · simp [hC, hC', hA]
  · have hC' : C < M.crossings q o x := by omega
    simp [hC, hC']
    split_ifs <;> norm_num

/-- Number of possible transcripts: `(2|St|+1)^C · 3`. -/
theorem yl_tape_card (St : Type*) [Fintype St] (C : ℕ) :
    Fintype.card ((Fin C → Option (St × Bool)) × Option Bool) = (2 * Fintype.card St + 1) ^ C * 3 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_bool, Fintype.card_prod]
  ring

/-- Logarithm of the number of transcripts. -/
theorem yl_tape_logb (St : Type*) [Fintype St] (C : ℕ) :
    Real.logb 2 (Fintype.card ((Fin C → Option (St × Bool)) × Option Bool)) =
      C * Real.logb 2 (2 * Fintype.card St + 1) + Real.logb 2 3 := by
  rw [yl_tape_card]
  push_cast
  rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_pow]

end GwExponent.Algebra

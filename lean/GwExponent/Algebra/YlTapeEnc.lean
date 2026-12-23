-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsLocal

/-!
# The one-tape machine as a local-access system (package `YlTapeEnc`)

Source: LOCALITY.md sect. 1 ("Each interval is a party, storing its entire tape contents").

`ylTapeEnc q o` sends a tape configuration `((s, p), τ)` to `((s, p), σ)` with `σ π p' = some (τ p')` if `p'` lies in
interval `π` and `none` otherwise. The machine `ylTapeSys M q o` simulates `M` step by step under this encoding.

Statements.
* `yl_tape_enc_step`: `gstep (enc c) = enc (M.step c)`.
* `yl_tape_enc_run`: `run (ylTapeInit M q o x) t = enc (M.cfg x t)`.
* `yl_tape_haltT`: `haltT (ylTapeInit M q o x) = M.haltTime x`.
* `yl_tape_halts`: `M.Halts` gives halting of the encoded runs.
* `yl_tape_nCross`: `nCross (ylTapeInit M q o x) = M.crossings q o x`.
* `yl_tape_final`: the output read off the final control is `decide (M.out (final state) = some true)`.

Proof plan.
* `yl_tape_enc_step`: unfold `YlLocSys.gstep`, `YlTape.step`, `ylTapeEnc`, `ylTapeSys`; `by_cases` on
  `(M.out c.1.1).isSome`. Halted: both sides unchanged. Otherwise the memory of the head's party at the head cell is
  `some (c.2 c.1.2)` (`if_pos rfl`), so the `match` takes the `some` branch; controls agree; memories: `funext π p'`,
  `Function.update_apply`, `split_ifs` (if `p' = c.1.2` then the party of `p'` is the head's party).
* `yl_tape_enc_run`: induction on `t` with `Function.iterate_succ_apply'` on both sides and `yl_tape_enc_step`
  (`YlLocSys.run`, `YlTape.cfg`, `ylTapeInit`).
* `yl_tape_haltT`: by `yl_tape_enc_run` the halting predicates agree at every time (`ylTapeEnc` keeps the control,
  `hlt k = (M.out k.1).isSome`); unfold `haltT`, `haltTime`, `dif_pos`/`dif_neg` on equivalent hypotheses and
  `Nat.find_congr'` (or `le_antisymm` with `Nat.find_min'`).
* `yl_tape_halts`: rewrite with `yl_tape_enc_run`.
* `yl_tape_nCross`: `Nat.count_eq_card_filter_range`; `Finset.filter_congr` on `range (haltTime x)`: for
  `t < haltTime x` the control is not halted (`Nat.find_min`; if the machine does not halt on `x` the range is empty),
  so `crossB = decide (party change)`; the controls are those of `M.cfg` (`yl_tape_enc_run`).
* `yl_tape_final`: `yl_tape_enc_run`, unfold `outB`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι St Γ : Type*} (M : YlTape ι St Γ) (q : ℕ) (o : ℤ)

/-- Every step before the halting time is from a non-halting state. -/
private theorem yl_tape_pre_halt (x : ι → Bool) (t : ℕ) (ht : t < M.haltTime x) :
    (M.out (M.cfg x t).1.1).isSome = false := by
  unfold YlTape.haltTime at ht
  by_cases h : ∃ s, (M.out (M.cfg x s).1.1).isSome = true
  · rw [dif_pos h] at ht
    have := Nat.find_min h ht
    simpa using this
  · rw [dif_neg h] at ht
    omega

theorem yl_tape_enc_step (c : (St × ℤ) × (ℤ → Γ)) :
    (ylTapeSys M q o).gstep (ylTapeEnc q o c) = ylTapeEnc q o (M.step c) := by
  cases hb : (M.out c.1.1).isSome with
  | true =>
    have hh : (ylTapeSys M q o).hlt (ylTapeEnc q o c).1 = true := by
      simp [ylTapeSys, ylTapeEnc, hb]
    have hs : M.step c = c := by simp [YlTape.step, hb]
    unfold YlLocSys.gstep
    rw [if_pos hh, hs]
  | false =>
    have hh : (ylTapeSys M q o).hlt (ylTapeEnc q o c).1 = false := by
      simp [ylTapeSys, ylTapeEnc, hb]
    have hs : M.step c = (((M.δ c.1.1 (c.2 c.1.2)).1, c.1.2 + (((M.δ c.1.1 (c.2 c.1.2)).2.2 : SignType) : ℤ)),
        Function.update c.2 c.1.2 (M.δ c.1.1 (c.2 c.1.2)).2.1) := by
      simp [YlTape.step, hb]
    unfold YlLocSys.gstep
    simp only [hh, Bool.false_eq_true, if_false]
    rw [hs]
    simp only [ylTapeSys, ylTapeEnc]
    refine Prod.ext rfl ?_
    funext π' p''
    by_cases h1 : π' = ylParty q o c.1.2 <;> by_cases h2 : p'' = c.1.2 <;>
      by_cases h3 : ylParty q o p'' = π' <;> simp_all

theorem yl_tape_enc_run (x : ι → Bool) (t : ℕ) :
    (ylTapeSys M q o).run (ylTapeInit M q o x) t = ylTapeEnc q o (M.cfg x t) := by
  induction t with
  | zero =>
    simp [YlLocSys.yl_run_zero, ylTapeInit, YlTape.cfg]
  | succ t ih =>
    have hc : M.cfg x (t + 1) = M.step (M.cfg x t) := by
      simp only [YlTape.cfg, Function.iterate_succ_apply']
    rw [YlLocSys.yl_run_succ, ih, yl_tape_enc_step, hc]

theorem yl_tape_haltT (x : ι → Bool) : (ylTapeSys M q o).haltT (ylTapeInit M q o x) = M.haltTime x := by
  have key : ∀ t, (ylTapeSys M q o).hlt ((ylTapeSys M q o).run (ylTapeInit M q o x) t).1 =
      (M.out (M.cfg x t).1.1).isSome := by
    intro t
    rw [yl_tape_enc_run]
    rfl
  have hall : ∀ t, (ylTapeSys M q o).hlt ((ylTapeSys M q o).run (ylTapeInit M q o x) t).1 = true ↔
      (M.out (M.cfg x t).1.1).isSome = true := fun t => by rw [key t]
  unfold YlLocSys.haltT YlTape.haltTime
  by_cases h : ∃ t, (M.out (M.cfg x t).1.1).isSome = true
  · have h' : ∃ t, (ylTapeSys M q o).hlt ((ylTapeSys M q o).run (ylTapeInit M q o x) t).1 = true := by
      obtain ⟨t, ht⟩ := h
      exact ⟨t, (hall t).2 ht⟩
    rw [dif_pos h', dif_pos h]
    apply le_antisymm
    · exact Nat.find_min' h' ((hall _).2 (Nat.find_spec h))
    · exact Nat.find_min' h ((hall _).1 (Nat.find_spec h'))
  · have h' : ¬ ∃ t, (ylTapeSys M q o).hlt ((ylTapeSys M q o).run (ylTapeInit M q o x) t).1 = true :=
      fun ⟨t, ht⟩ => h ⟨t, (hall t).1 ht⟩
    rw [dif_neg h', dif_neg h]

theorem yl_tape_halts (hM : M.Halts) (x : ι → Bool) :
    ∃ t, (ylTapeSys M q o).hlt ((ylTapeSys M q o).run (ylTapeInit M q o x) t).1 = true := by
  obtain ⟨t, ht⟩ := hM x
  exact ⟨t, by
    rw [yl_tape_enc_run]
    exact ht⟩

theorem yl_tape_nCross (x : ι → Bool) :
    (ylTapeSys M q o).nCross (ylTapeInit M q o x) = M.crossings q o x := by
  unfold YlLocSys.nCross YlTape.crossings
  rw [yl_tape_haltT, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro t ht
  rw [Finset.mem_range] at ht
  have hnh : (M.out (M.cfg x t).1.1).isSome = false := yl_tape_pre_halt M x t ht
  unfold YlLocSys.crossB
  rw [yl_tape_enc_run, yl_tape_enc_run]
  simp only [ylTapeSys, ylTapeEnc, hnh, Bool.not_false, Bool.true_and]
  exact decide_eq_true_iff

theorem yl_tape_final (x : ι → Bool) :
    (ylTapeSys M q o).outB ((ylTapeSys M q o).run (ylTapeInit M q o x) (M.haltTime x)).1 =
      decide (M.out (M.cfg x (M.haltTime x)).1.1 = some true) := by
  rw [yl_tape_enc_run]
  rfl

end GwExponent.Algebra

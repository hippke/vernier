-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# Crossing messages of the tape machine: state and direction suffice (package `YlTapeDec`)

Source: LOCALITY.md sect. 1: "A crossing requires the state, direction and a continuation bit; the receiving position
is an endpoint." (The continuation bit is the `some`/`none` of the outcome slot here.)

Statements (`q ≥ 1`).
* `yl_party_succ`: if `p + 1` lies in another interval than `p`, then `p + 1 = (party p + 1) q + o` (left end of the next
  interval). `yl_party_pred`: if `p - 1` lies in another interval, `p - 1 = (party p) q + o - 1`.
* `yl_tape_decodable`: `ylTapeSys M q o` is decodable (the new control after a crossing is determined by the old party
  and the message `(new state, direction)`).
* `yl_tape_local`: the start memory of party `π` depends only on the input signs placed in interval `π`.
* `yl_tape_move`: the head moves by at most one cell per step.

Proof plan.
* `yl_party_succ`: put `r = (p - o) % q`, `Q = (p - o)/q` (`Int.ediv_add_emod`, `Int.emod_nonneg`,
  `Int.emod_lt_of_pos`). If `r + 1 < q` then `(p + 1 - o)/q = Q` (`Int.add_mul_ediv_left` after writing
  `p + 1 - o = (r + 1) + q Q`, `Int.ediv_eq_zero_of_lt`), contradiction; so `r = q - 1` and
  `p + 1 - o = q (Q + 1)`; `ylParty`, `ring`/`linarith`. `yl_party_pred`: same with `r = 0`.
* `yl_tape_decodable`: unfold `Decodable`, `ylTapeSys`. Both steps are not halted; if a memory slot is `none` the
  `match` returns the old control, whose party did not change: contradiction. So the new controls are
  `(s'ᵢ, pᵢ + dᵢ)`; `dᵢ ≠ 0` (the party changes), the messages give `s'₁ = s'₂` and the same direction
  (`decide (p < p + d)`; `cases d₁ <;> cases d₂`, `SignType.coe_neg`, `SignType.coe_pos`, `SignType.coe_zero`);
  conclude with `yl_party_succ`/`yl_party_pred` and the equal parties.
* `yl_tape_local`: `ylTapeInit`, `ylTapeEnc`, `YlTape.initCfg`; `funext p`, `split_ifs` with `h : party p = π`;
  `M.init_local p x y` (a sign at `p` has `ylParty q o (M.pos j) = ylParty q o p = π`).
* `yl_tape_move`: unfold `YlTape.step`, `split_ifs`; `cases` on the `SignType`; `abs_le`, `norm_num`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι St Γ : Type*} (M : YlTape ι St Γ)

/-- Auxiliary: if `(a+1)/q ≠ a/q` then `a+1 = (a/q + 1) q`. -/
private lemma ediv_succ_aux (q : ℤ) (hq : 0 < q) (a : ℤ) (h : (a + 1) / q ≠ a / q) :
    a + 1 = (a / q + 1) * q := by
  have e1 : a % q = a - q * (a / q) := Int.emod_def a q
  have r0 : 0 ≤ a % q := Int.emod_nonneg a hq.ne'
  have r1 : a % q < q := Int.emod_lt_of_pos a hq
  have hR : a % q = q - 1 := by
    by_contra hne
    apply h
    have h2 : a + 1 = (a % q + 1) + q * (a / q) := by linarith
    rw [h2, Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  linarith

/-- Auxiliary: if `(a-1)/q ≠ a/q` then `a = (a/q) q`. -/
private lemma ediv_pred_aux (q : ℤ) (hq : 0 < q) (a : ℤ) (h : (a - 1) / q ≠ a / q) :
    a = (a / q) * q := by
  have e1 : a % q = a - q * (a / q) := Int.emod_def a q
  have r0 : 0 ≤ a % q := Int.emod_nonneg a hq.ne'
  have r1 : a % q < q := Int.emod_lt_of_pos a hq
  have hR : a % q = 0 := by
    by_contra hne
    apply h
    have h2 : a - 1 = (a % q - 1) + q * (a / q) := by linarith
    rw [h2, Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  linarith

/-- Successor step: a crossing to the right lands on the left end of the next interval.
Proof: `(a+1)/q ≠ a/q` forces `a % q = q - 1`. -/
theorem yl_party_succ (q : ℕ) (hq : 1 ≤ q) (o p : ℤ) (h : ylParty q o (p + 1) ≠ ylParty q o p) :
    p + 1 = (ylParty q o p + 1) * q + o := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold ylParty at h ⊢
  have h' : (p - o + 1) / (q : ℤ) ≠ (p - o) / (q : ℤ) := by
    intro e; apply h; rw [show p + 1 - o = p - o + 1 by ring, e]
  have := ediv_succ_aux (q : ℤ) hq0 (p - o) h'
  linarith

/-- Predecessor step: a crossing to the left lands on the right end of the previous interval. -/
theorem yl_party_pred (q : ℕ) (hq : 1 ≤ q) (o p : ℤ) (h : ylParty q o (p - 1) ≠ ylParty q o p) :
    p - 1 = ylParty q o p * q + o - 1 := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold ylParty at h ⊢
  have h' : (p - o - 1) / (q : ℤ) ≠ (p - o) / (q : ℤ) := by
    intro e; apply h; rw [show p - 1 - o = p - o - 1 by ring, e]
  have := ediv_pred_aux (q : ℤ) hq0 (p - o) h'
  linarith

/-- Sign values lie in `{-1, 0, 1}`. -/
private lemma sign_cast_cases (σ : SignType) : (σ : ℤ) = -1 ∨ (σ : ℤ) = 0 ∨ (σ : ℤ) = 1 := by
  cases σ <;> simp

/-- Two moves by at most one cell from the same interval, both changing the interval, with
equal direction flags, land on the same cell. -/
private lemma move_key (q : ℕ) (hq : 1 ≤ q) (o p₁ p₂ d₁ d₂ : ℤ)
    (hd₁ : d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1) (hd₂ : d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1)
    (hπ : ylParty q o p₁ = ylParty q o p₂)
    (hc₁ : ylParty q o (p₁ + d₁) ≠ ylParty q o p₁)
    (hc₂ : ylParty q o (p₂ + d₂) ≠ ylParty q o p₂)
    (hdec : decide (p₁ < p₁ + d₁) = decide (p₂ < p₂ + d₂)) :
    p₁ + d₁ = p₂ + d₂ := by
  rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl <;>
    simp at hc₁ hc₂ hdec ⊢
  · have e₁ := yl_party_pred q hq o p₁ (by simpa [sub_eq_add_neg] using hc₁)
    have e₂ := yl_party_pred q hq o p₂ (by simpa [sub_eq_add_neg, hπ] using hc₂)
    rw [hπ] at e₁
    linarith
  · have e₁ := yl_party_succ q hq o p₁ (by simpa using hc₁)
    have e₂ := yl_party_succ q hq o p₂ (by simpa using hc₂)
    rw [hπ] at e₁
    linarith

theorem yl_tape_decodable (q : ℕ) (hq : 1 ≤ q) (o : ℤ) : (ylTapeSys M q o).Decodable := by
  intro k₁ k₂ l₁ l₂ hpty hh₁ hh₂ hc₁ hc₂ hmsg
  obtain ⟨s₁, p₁⟩ := k₁
  obtain ⟨s₂, p₂⟩ := k₂
  simp only [ylTapeSys] at hpty hh₁ hh₂ hc₁ hc₂ hmsg ⊢
  cases ha₁ : l₁ p₁ with
  | none => simp [ha₁] at hc₁
  | some a₁ =>
    cases ha₂ : l₂ p₂ with
    | none => simp [ha₂] at hc₂
    | some a₂ =>
      simp only [ha₁, ha₂] at hc₁ hc₂ hmsg ⊢
      simp only [Prod.mk.injEq] at hmsg
      obtain ⟨hs, hdec⟩ := hmsg
      have hpos := move_key q hq o p₁ p₂ _ _ (sign_cast_cases _) (sign_cast_cases _) hpty hc₁ hc₂ hdec
      exact Prod.ext hs hpos

theorem yl_tape_local (q : ℕ) (o : ℤ) (π : ℤ) (x y : ι → Bool)
    (h : ∀ j, ylParty q o (M.pos j) = π → x j = y j) :
    (ylTapeInit M q o x).2 π = (ylTapeInit M q o y).2 π := by
  simp only [ylTapeInit, ylTapeEnc, YlTape.initCfg]
  funext p
  split_ifs with hp
  · congr 1
    apply M.init_local
    intro j hj
    apply h j
    rw [hj]; exact hp
  · rfl

theorem yl_tape_move (c : (St × ℤ) × (ℤ → Γ)) : |(M.step c).1.2 - c.1.2| ≤ 1 := by
  have key : ∀ σ : SignType, |((σ : ℤ))| ≤ 1 := by
    intro σ; rcases sign_cast_cases σ with h | h | h <;> rw [h] <;> norm_num
  unfold YlTape.step
  split_ifs
  · simp
  · simpa using key (M.δ c.1.1 (c.2 c.1.2)).2.2

end GwExponent.Algebra

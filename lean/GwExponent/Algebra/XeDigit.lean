-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDefs

/-!
# Every colouring has a base-`2^d` code (package `XeDigit`)

Statements.
* `exists_digits B hB n f hf`: for `0 < B` and digits `f : Fin n → ℕ` with `f l < B` there is `k < B^n` with
  `⌊k / B^l⌋ mod B = f l` for every `l` (base-`B` expansion).
* `digitCol_surj m d col`: every colouring `col : Fin (m³) → Fin (2^d)` is `digitCol m d k` for some `k < (2^d)^(m³)`.

Source: elementary (the canonical colouring of `XeDefs` searches the codes `k`; this makes the search finite).

Proof plan.
* `exists_digits`: induction on `n` (generalising `f`).
  - `n = 0`: `k = 0`; `0 < B^0 = 1` (`pow_zero`); no `l` (`Fin.elim0`).
  - `n + 1`: apply the induction hypothesis to `f ∘ Fin.succ` (digits `< B` by `hf (Fin.succ l)`), get `k' < B^n`;
    put `k = f 0 + B * k'`.
    Bound: `f 0 < B` and `k' + 1 ≤ B^n` give `k < B + B * k' = B * (k' + 1) ≤ B * B^n = B^(n+1)`
    (`pow_succ'`, `Nat.mul_le_mul_left`, `omega`/`nlinarith`).
    Digits: `refine Fin.cases ?_ (fun l => ?_) l`.
    `l = 0`: `B^0 = 1`, `Nat.div_one`, `Nat.add_mul_mod_self_left` (`(f 0 + B * k') % B = f 0 % B`), `Nat.mod_eq_of_lt (hf 0)`.
    `l = succ l'`: `B^(l'+1) = B * B^l'` (`pow_succ'`), `Nat.div_div_eq_div_mul` (`k / B / B^l' = k / (B * B^l')`),
    `(f 0 + B * k') / B = k'` (`Nat.add_mul_div_left _ _ hB` and `Nat.div_eq_of_lt (hf 0)`), then the hypothesis on `k'`
    (`Fin.val_succ`).
* `digitCol_surj`: `exists_digits (2^d) (Nat.two_pow_pos d) (m^3) (fun l => (col l : ℕ)) (fun l => (col l).isLt)` gives `k`;
  `refine ⟨k, hk, funext fun l => Fin.ext ?_⟩`; `simp only [digitCol]; exact hdig l`.
-/

namespace GwExponent.Algebra

theorem exists_digits (B : ℕ) (hB : 0 < B) :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∀ l, f l < B) → ∃ k < B ^ n, ∀ l : Fin n, k / B ^ (l : ℕ) % B = f l := by
  intro n
  induction n with
  | zero =>
    intro f _
    exact ⟨0, by simp, fun l => l.elim0⟩
  | succ n ih =>
    intro f hf
    obtain ⟨k', hk', hdig⟩ := ih (fun l => f l.succ) (fun l => hf l.succ)
    refine ⟨f 0 + B * k', ?_, ?_⟩
    · calc f 0 + B * k' < B + B * k' := Nat.add_lt_add_right (hf 0) _
        _ = B * (k' + 1) := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk')
        _ = B ^ (n + 1) := by ring
    · intro l
      refine Fin.cases ?_ (fun l' => ?_) l
      · show (f 0 + B * k') / B ^ 0 % B = f 0
        rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      · show (f 0 + B * k') / B ^ ((l' : ℕ) + 1) % B = f l'.succ
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt (hf 0), zero_add]
        exact hdig l'

theorem digitCol_surj (m d : ℕ) (col : Fin (m ^ 3) → Fin (2 ^ d)) :
    ∃ k < (2 ^ d) ^ (m ^ 3), digitCol m d k = col := by
  obtain ⟨k, hk, hdig⟩ := exists_digits (2 ^ d) (Nat.two_pow_pos d) (m ^ 3)
    (fun l => (col l : ℕ)) (fun l => (col l).isLt)
  refine ⟨k, hk, funext fun l => Fin.ext ?_⟩
  simp only [digitCol]
  exact hdig l

end GwExponent.Algebra

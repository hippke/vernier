-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarDefs

/-!
# Dbar: chains of largest big parts and the crossing element (MSR Theorem D, "Chains", "Crossing")

Setting: `nx` with `DbarChainOK nx m0 b kL` (for `|τ| ≥ kL`: `nx τ ⊆ τ`, `|nx τ| < |τ|`, `|nx τ| ≥ m0`,
`2 |nx τ| + b ≥ |τ| + 1`) and `kL ≤ κ`.

Statements.
* `dbarCross_sub`: the crossing element is a subset of the start.
* `dbarCross_mem_win`: if `κ < |τ| ≤ n + κ`, the crossing element has size in the window `dbarWin m0 b κ`.
* `dbarCross_reach`: if `τ` is reached in `U |τ|` and the transfer hypothesis (third part of `DbarClosureOK`)
  holds, the crossing element is reached in `U` of its size.

Proof plan (about 120 lines). All three by induction on the fuel `n` generalising `τ`
(`dbarCross` unfolds by `rfl`/`simp only [dbarCross]`; case split `τ.card ≤ κ`).
* `sub`: in the step `κ < |τ|`, so `kL ≤ |τ|` (`hκ`), `nx τ ⊆ τ`; `Finset.Subset.trans`.
* `mem_win`: in the step, `c' = |nx τ|` has `m0 ≤ c'` and `κ + 2 ≤ |τ| + 1 ≤ 2c' + b`. If `c' ≤ κ` the recursive call
  returns `nx τ` at once (for fuel `0` by definition, for fuel `n+1` by the `if`), and `c'` is in the window
  (`mem_filter`, `mem_range`, `omega`). If `c' > κ` use the induction hypothesis with `c' ≤ |τ| - 1 ≤ (n - 1) + κ`.
  Fuel `0` with `κ < |τ| ≤ κ` is impossible.
* `reach`: in the step `kL ≤ |τ|`; apply the transfer hypothesis with `k = |τ|` to get `h ∈ U |nx τ|`,
  `h (nx τ) ≠ 0`; induction hypothesis.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- A letter set of size `≤ κ` is a fixed point of `dbarCross` (for every fuel). -/
private lemma dbarCross_of_le (nx : Finset (DLet j) → Finset (DLet j)) (κ n : ℕ)
    (x : Finset (DLet j)) (h : x.card ≤ κ) : dbarCross nx κ n x = x := by
  cases n with
  | zero => rfl
  | succ m => simp [dbarCross, h]

theorem dbarCross_sub (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hκ : kL ≤ κ) :
    ∀ (n : ℕ) (τ : Finset (DLet j)), dbarCross nx κ n τ ⊆ τ := by
  intro n
  induction n with
  | zero => intro τ; exact Finset.Subset.refl _
  | succ n ih =>
    intro τ
    by_cases h : τ.card ≤ κ
    · rw [dbarCross_of_le nx κ (n + 1) τ h]
    · have hk : kL ≤ τ.card := by omega
      have e : dbarCross nx κ (n + 1) τ = dbarCross nx κ n (nx τ) := by
        simp [dbarCross, h]
      rw [e]
      exact (ih (nx τ)).trans (hok τ hk).1

theorem dbarCross_mem_win (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hκ : kL ≤ κ) :
    ∀ (n : ℕ) (τ : Finset (DLet j)), κ < τ.card → τ.card ≤ n + κ →
      (dbarCross nx κ n τ).card ∈ dbarWin m0 b κ := by
  intro n
  induction n with
  | zero => intro τ h1 h2; omega
  | succ n ih =>
    intro τ h1 h2
    by_cases h : τ.card ≤ κ
    · omega
    · obtain ⟨_, hlt, hm0, hb⟩ := hok τ (by omega)
      have e : dbarCross nx κ (n + 1) τ = dbarCross nx κ n (nx τ) := by
        simp [dbarCross, h]
      rw [e]
      by_cases hc : (nx τ).card ≤ κ
      · rw [dbarCross_of_le nx κ n (nx τ) hc]
        simp only [dbarWin, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hm0, by omega⟩
      · exact ih (nx τ) (by omega) (by omega)

theorem dbarCross_reach (U : ℕ → Submodule ℚ (Finset (DLet j) → ℚ))
    (nx : Finset (DLet j) → Finset (DLet j)) (kL κ : ℕ) (hκ : kL ≤ κ)
    (htr : ∀ k, kL ≤ k → ∀ g ∈ U k, ∀ τ : Finset (DLet j), τ.card = k → g τ ≠ 0 →
      ∃ h ∈ U (nx τ).card, h (nx τ) ≠ 0) :
    ∀ (n : ℕ) (τ : Finset (DLet j)) (g : Finset (DLet j) → ℚ), g ∈ U τ.card → g τ ≠ 0 →
      ∃ h ∈ U (dbarCross nx κ n τ).card, h (dbarCross nx κ n τ) ≠ 0 := by
  intro n
  induction n with
  | zero => intro τ g hg hτ; exact ⟨g, hg, hτ⟩
  | succ n ih =>
    intro τ g hg hτ
    by_cases h : τ.card ≤ κ
    · rw [dbarCross_of_le nx κ (n + 1) τ h]
      exact ⟨g, hg, hτ⟩
    · have hk : kL ≤ τ.card := by omega
      obtain ⟨h', hh', hh'ne⟩ := htr τ.card hk g hg τ rfl hτ
      have e : dbarCross nx κ (n + 1) τ = dbarCross nx κ n (nx τ) := by
        simp [dbarCross, h]
      rw [e]
      exact ih (nx τ) h' hh' hh'ne

end GwExponent.Algebra

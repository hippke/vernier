-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs

/-!
# The binary-trie split rule (package `StrTrie`)

SPLIT.md Def SC, example "structured circuits": for a vtree, `Π(M) = {M ∩ left(lca M), M ∩ right(lca M)}`. For the
complete binary trie over addresses `< 2^dep` the lca of `M` is the longest common address prefix, i.e. the split is at
the highest bit on which two addresses of `M` differ.

Proof plan.
- `trieSplit_rule`: for `|M| ≥ 2` pick `i ≠ i'` in `M` (`Finset.one_lt_card`); `addr i ≠ addr i'` (injective), so
  some bit differs (`Nat.eq_of_testBit_eq`), and that bit is `< dep` because `addr < 2^dep` (`Nat.testBit_eq_false_of_lt`
  with `Nat.pow_le_pow_right`). Hence the predicate of `topBit` holds at some `t ≤ dep`, and `Nat.findGreatest_spec`
  gives two letters of `M` differing at `topBit`: the one with bit `false` is in `trieSplit` (nonempty), the one with
  bit `true` is not (`≠ M`); `⊆` by `Finset.filter_subset`.
- `trieSplit_halves`: letters of `T1 ∪ T2` agree on every bit `t > s` (`Nat.testBit_div_two_pow`: bit `t` of `x` is
  bit `t - s - 1` of `x / 2^(s+1)`, and `x / 2^(s+1) = (x / 2^s) / 2 = p` for both halves, `Nat.div_div_eq_div_mul`);
  at bit `s`: `T1` has `false` (`(2p) % 2 = 0`, `Nat.testBit` via `Nat.testBit_div_two_pow` with `t = s`), `T2` has
  `true`. So `topBit = s` (`Nat.findGreatest_eq_iff`: `P s` holds, `P t` fails for `s < t ≤ dep`) and the filter is `T1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bit `s` of `x` is `0` when `x / 2^s` is even. -/
private lemma testBit_of_div_even {x s p : ℕ} (h : x / 2 ^ s = 2 * p) : x.testBit s = false := by
  have h0 := Nat.testBit_div_two_pow (n := s) x 0
  rw [zero_add, h, Nat.testBit_zero] at h0
  have h2 : (2 * p) % 2 = 0 := by omega
  rw [← h0, h2]
  rfl

/-- Bit `s` of `x` is `1` when `x / 2^s` is odd. -/
private lemma testBit_of_div_odd {x s p : ℕ} (h : x / 2 ^ s = 2 * p + 1) : x.testBit s = true := by
  have h0 := Nat.testBit_div_two_pow (n := s) x 0
  rw [zero_add, h, Nat.testBit_zero] at h0
  have h2 : (2 * p + 1) % 2 = 1 := by omega
  rw [← h0, h2]
  rfl

/-- Bit `s + 1 + u` of `x` is bit `u` of `p` whenever `x / 2^s / 2 = p`. -/
private lemma testBit_high {x s p u : ℕ} (h : x / 2 ^ s / 2 = p) :
    x.testBit (s + 1 + u) = p.testBit u := by
  have e : x / 2 ^ (s + 1) = x / 2 ^ s / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have key := Nat.testBit_div_two_pow (n := s + 1) x u
  rw [e, h, show u + (s + 1) = s + 1 + u by omega] at key
  exact key.symm

omit [Fintype ι] [DecidableEq ι] in
/-- `topBit` is `s` when two letters differ at bit `s`, `s ≤ dep`, and no bit `t` with `s < t ≤ dep` separates two
letters. -/
private lemma topBit_eq_of {addr : ι → ℕ} {dep s : ℕ} {M : Finset ι} (hs : s ≤ dep)
    (hP : ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit s ≠ (addr i').testBit s)
    (hAbove : ∀ t, s < t → t ≤ dep → ¬ ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit t ≠ (addr i').testBit t) :
    topBit addr dep M = s := by
  classical
  unfold topBit
  exact Nat.findGreatest_eq_iff.2 ⟨hs, fun _ => hP, fun n hlt hle => hAbove n hlt hle⟩

omit [Fintype ι] [DecidableEq ι] in
/-- If two letters of `M` differ at bit `t ≤ dep`, then the top bit `topBit` is a bit where two letters differ. -/
private lemma topBit_differ (addr : ι → ℕ) (dep : ℕ) {M : Finset ι} {t : ℕ} (ht : t ≤ dep)
    (hP : ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit t ≠ (addr i').testBit t) :
    ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit (topBit addr dep M) ≠ (addr i').testBit (topBit addr dep M) := by
  classical
  unfold topBit
  exact Nat.findGreatest_spec (P := fun t => ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit t ≠ (addr i').testBit t) ht hP

/-- The binary-trie split rule is a split rule: for `|M| ≥ 2` it returns a proper nonempty part. -/
theorem trieSplit_rule (addr : ι → ℕ) {dep : ℕ} (hinj : Function.Injective addr)
    (hlt : ∀ i, addr i < 2 ^ dep) : IsSplitRule (trieSplit addr dep) := by
  intro M hM
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < M.card)
  -- some bit separates the two addresses
  have hdiff : ∃ t, (addr i).testBit t ≠ (addr i').testBit t := by
    by_contra h
    push Not at h
    exact hne (hinj (Nat.eq_of_testBit_eq h))
  obtain ⟨t, ht⟩ := hdiff
  -- that bit is at most `dep`
  have htdep : t ≤ dep := by
    by_contra h
    push Not at h
    have b1 : (addr i).testBit t = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt i) (Nat.pow_le_pow_right (by norm_num) h.le))
    have b2 : (addr i').testBit t = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt i') (Nat.pow_le_pow_right (by norm_num) h.le))
    exact ht (by rw [b1, b2])
  obtain ⟨j, hj, j', hj', hjne⟩ := topBit_differ addr dep htdep ⟨i, hi, i', hi', ht⟩
  -- one of the two letters has bit `topBit` equal to `false`, the other `true`
  have bool_cases : ∀ a b : Bool, a ≠ b → (a = false ∧ b = true) ∨ (a = true ∧ b = false) := by decide
  have key : ∃ a ∈ M, ∃ b ∈ M, (addr a).testBit (topBit addr dep M) = false ∧
      (addr b).testBit (topBit addr dep M) = true := by
    rcases bool_cases _ _ hjne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨j, hj, j', hj', h1, h2⟩
    · exact ⟨j', hj', j, hj, h2, h1⟩
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := key
  refine ⟨Finset.filter_subset _ _, ⟨a, Finset.mem_filter.2 ⟨ha, hfa⟩⟩, ?_⟩
  intro heq
  have hbmem : b ∈ trieSplit addr dep M := by
    rw [heq]
    exact hb
  have := (Finset.mem_filter.1 hbmem).2
  exact absurd (hfb.symm.trans this) (by decide)

/-- Halves of a binary split: if the letters of `T1` have `addr / 2^s = 2p` and those of `T2` have `2p + 1`, then
`trieSplit` of `T1 ∪ T2` is `T1`, since the top bit is `s`. -/
theorem trieSplit_halves (addr : ι → ℕ) {dep s p : ℕ} (hs : s < dep) {T1 T2 : Finset ι}
    (h1 : ∀ i ∈ T1, addr i / 2 ^ s = 2 * p) (h2 : ∀ i ∈ T2, addr i / 2 ^ s = 2 * p + 1)
    (hn1 : T1.Nonempty) (hn2 : T2.Nonempty) : trieSplit addr dep (T1 ∪ T2) = T1 := by
  have hbit : ∀ i ∈ T1, (addr i).testBit s = false := fun i hi => testBit_of_div_even (h1 i hi)
  have hbit2 : ∀ i ∈ T2, (addr i).testBit s = true := fun i hi => testBit_of_div_odd (h2 i hi)
  -- every letter of `T1 ∪ T2` has `addr / 2^s / 2 = p`
  have hdiv : ∀ i ∈ T1 ∪ T2, addr i / 2 ^ s / 2 = p := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · rw [h1 i h]; omega
    · rw [h2 i h]; omega
  -- above `s` the two halves agree
  have hP : ∀ t, s < t → ∀ i ∈ T1 ∪ T2, ∀ i' ∈ T1 ∪ T2,
      (addr i).testBit t = (addr i').testBit t := by
    intro t ht i hi i' hi'
    obtain ⟨u, rfl⟩ : ∃ u, t = s + 1 + u := ⟨t - (s + 1), by omega⟩
    rw [testBit_high (hdiv i hi), testBit_high (hdiv i' hi')]
  have htop : topBit addr dep (T1 ∪ T2) = s := by
    obtain ⟨i, hi⟩ := hn1
    obtain ⟨j, hj⟩ := hn2
    refine topBit_eq_of hs.le ⟨i, Finset.mem_union_left _ hi, j, Finset.mem_union_right _ hj, ?_⟩ ?_
    · rw [hbit i hi, hbit2 j hj]
      decide
    · intro t ht _ hex
      obtain ⟨i1, hi1, i2, hi2, hne⟩ := hex
      exact hne (hP t ht i1 hi1 i2 hi2)
  unfold trieSplit
  rw [htop]
  ext i
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hu, hb⟩
    rcases hu with hu | hu
    · exact hu
    · rw [hbit2 i hu] at hb
      exact absurd hb (by decide)
  · intro hi
    exact ⟨Or.inl hi, hbit i hi⟩

end GwExponent.Algebra

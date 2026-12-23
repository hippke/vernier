-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs

/-!
# Halving intervals: bounds, children, lengths (package `FrCpIvLen`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "𝒯_k is the set of colour sets of size k produced by iterated
halving of [m]. These are intervals of [m] ... sizes at depth d lie in [m/2^d - 1, m/2^d + 1]".

Statements (`len p = p.2 - p.1`).
* `cpIv_le`: `p ∈ cpIv m d` ⇒ `p.1 ≤ p.2 ∧ p.2 ≤ m`.
* `cpIv_left`, `cpIv_right`: the two children `(p.1, mid)`, `(mid, p.2)` (`mid = p.1 + (len p + 1)/2`) of
  `p ∈ cpIv m d` lie in `cpIv m (d+1)`.
* `cpIv_len`: `p ∈ cpIv m d` ⇒ `|m - len p · 2^d| < 2^d` (two integer inequalities), i.e. `len p ∈ {⌊m/2^d⌋, ⌈m/2^d⌉}`.
* `cpIv_mem_K`: `p ∈ cpIv m d` ⇒ `p ∈ cpIvK m (len p)`.

Proof plan. Induction on `d` (`cpIv m (d+1)` is a `biUnion` over parents: `Finset.mem_biUnion`, `mem_insert`,
`mem_singleton`).
* `cpIv_le`: base `(0, m)`; step: `mid ≤ p.2` since `(L + 1)/2 ≤ L` for `L ≥ 1` and `= 0` for `L = 0` (`omega`).
* `cpIv_left/right`: `Finset.mem_biUnion.2 ⟨p, hp, by simp⟩` (`unfold cpIv` / `simp only [cpIv]`).
* `cpIv_len`: base `|m - m| = 0 < 1`. Step: with `t = 2^d`, parent length `L`, child length `L' ∈ {(L+1)/2, L/2}`
  (`cpIv_le` for `L = p.2 - p.1`, `omega` for the child lengths), so `L - 2L' ∈ {-1, 0, 1}` and
  `m - L'·2t = (m - L t) + (L - 2L') t`; hence `|m - L'·2t| < t + t = 2^(d+1)` (`pow_succ`, `push_cast`, `nlinarith`
  or a case split on `L - 2L'` with `linarith`).
* `cpIv_mem_K`: `unfold cpIvK`; `Finset.mem_filter`, `Finset.mem_product`, `Finset.mem_range` (`p.1 ≤ p.2 ≤ m`), and
  `⟨⟨d, hp⟩, rfl⟩`.
-/

open Finset

namespace GwExponent.Algebra

/-- Membership in `cpIv m (d+1)`: a child of some interval of depth `d`. -/
private lemma mem_cpIv_succ {m d : ℕ} {q : ℕ × ℕ} :
    q ∈ cpIv m (d + 1) ↔ ∃ p ∈ cpIv m d,
      q = (p.1, p.1 + (p.2 - p.1 + 1) / 2) ∨ q = (p.1 + (p.2 - p.1 + 1) / 2, p.2) := by
  simp only [cpIv, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Membership in `cpIv m 0`: the whole interval `(0, m)`. -/
private lemma mem_cpIv_zero {m : ℕ} {p : ℕ × ℕ} : p ∈ cpIv m 0 ↔ p = (0, m) := by
  simp only [cpIv, Finset.mem_singleton]

/-- Integer inequalities for one halving step on a length `L`: the child length `L'` of `[lo, lo+L)`
(left, `⌈L/2⌉`, or right, `L - ⌈L/2⌉`) satisfies `|L - 2 L'| ≤ 1`. -/
private lemma halving_len_bound {L L' : ℕ} (h : L' = (L + 1) / 2 ∨ L' = L - (L + 1) / 2) :
    (L : ℤ) - 2 * (L' : ℤ) ≤ 1 ∧ -1 ≤ (L : ℤ) - 2 * (L' : ℤ) := by
  rcases h with h | h <;> omega

theorem cpIv_le {m d : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIv m d) : p.1 ≤ p.2 ∧ p.2 ≤ m := by
  induction d generalizing p with
  | zero =>
    rw [mem_cpIv_zero] at hp
    subst hp
    exact ⟨Nat.zero_le _, le_refl _⟩
  | succ d ih =>
    obtain ⟨q, hq, hpq⟩ := mem_cpIv_succ.1 hp
    obtain ⟨hq1, hq2⟩ := ih hq
    rcases hpq with rfl | rfl <;> dsimp only <;> omega

theorem cpIv_left {m d : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIv m d) :
    (p.1, p.1 + (p.2 - p.1 + 1) / 2) ∈ cpIv m (d + 1) := by
  exact mem_cpIv_succ.2 ⟨p, hp, Or.inl rfl⟩

theorem cpIv_right {m d : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIv m d) :
    (p.1 + (p.2 - p.1 + 1) / 2, p.2) ∈ cpIv m (d + 1) := by
  exact mem_cpIv_succ.2 ⟨p, hp, Or.inr rfl⟩

/-- One halving step in integers: if `|m - L t| < t` and the child length `L'` satisfies `|L - 2 L'| ≤ 1`,
then `|m - L' (2t)| < 2t`. -/
private lemma halving_step {m : ℕ} {t L L' : ℤ} (ht : 0 < t) (h1 : (m : ℤ) - L * t < t)
    (h2 : L * t - m < t) (hL : -1 ≤ L - 2 * L') (hU : L - 2 * L' ≤ 1) :
    (m : ℤ) - L' * (t * 2) < t * 2 ∧ L' * (t * 2) - m < t * 2 := by
  constructor <;>
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 1 - (L - 2 * L') by linarith) ht.le,
      mul_nonneg (show (0 : ℤ) ≤ 1 + (L - 2 * L') by linarith) ht.le]

theorem cpIv_len {m d : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIv m d) :
    (m : ℤ) - ((p.2 - p.1 : ℕ) : ℤ) * 2 ^ d < 2 ^ d ∧ ((p.2 - p.1 : ℕ) : ℤ) * 2 ^ d - m < 2 ^ d := by
  induction d generalizing p with
  | zero =>
    rw [mem_cpIv_zero] at hp
    subst hp
    norm_num
  | succ d ih =>
    obtain ⟨q, hq, hpq⟩ := mem_cpIv_succ.1 hp
    obtain ⟨hq1, hq2⟩ := cpIv_le hq
    obtain ⟨ih1, ih2⟩ := ih hq
    have ht : (0 : ℤ) < 2 ^ d := by positivity
    have hpow : (2 : ℤ) ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
    rw [hpow]
    rcases hpq with rfl | rfl
    · dsimp only
      have e : q.1 + (q.2 - q.1 + 1) / 2 - q.1 = (q.2 - q.1 + 1) / 2 := by omega
      rw [e]
      have hb := halving_len_bound (L := q.2 - q.1) (L' := (q.2 - q.1 + 1) / 2) (Or.inl rfl)
      exact halving_step ht ih1 ih2 hb.2 hb.1
    · dsimp only
      have e : q.2 - (q.1 + (q.2 - q.1 + 1) / 2) = (q.2 - q.1) - (q.2 - q.1 + 1) / 2 := by omega
      rw [e]
      have hb := halving_len_bound (L := q.2 - q.1) (L' := (q.2 - q.1) - (q.2 - q.1 + 1) / 2) (Or.inr rfl)
      exact halving_step ht ih1 ih2 hb.2 hb.1

theorem cpIv_mem_K {m d : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIv m d) : p ∈ cpIvK m (p.2 - p.1) := by
  obtain ⟨h1, h2⟩ := cpIv_le hp
  unfold cpIvK
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, ⟨d, hp⟩, trivial⟩

end GwExponent.Algebra

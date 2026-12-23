-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrCpIvLen

/-!
# Halving intervals of one length are few (package `FrCpIvCount`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "For k ≥ 8, a given size occurs at only one halving depth ..., and
the intervals of one depth are disjoint, so |𝒯_k| ≤ m/k".

Statements.
* `cpIv_disjoint`: distinct `p, p' ∈ cpIv m d` (same depth) have disjoint `Ico p.1 p.2`, `Ico p'.1 p'.2`.
* `cpIv_depth_unique`: `p ∈ cpIv m d`, `p' ∈ cpIv m d'`, equal lengths `k ≥ 3` ⇒ `d = d'`.
* `card_cpIvK_mul_le`: `3 ≤ k` ⇒ `(cpIvK m k).card * k ≤ m`.

Proof plan.
* `cpIv_disjoint`: induction on `d` generalising `p p'`. Step: `p` is a child of `P`, `p'` a child of `P'`
  (`Finset.mem_biUnion`). If `P = P'`, the two distinct children are `[P.1, mid)`, `[mid, P.2)`: disjoint
  (`Finset.Ico_disjoint_Ico_consecutive`). If `P ≠ P'`: IH gives disjoint parents, and each child's `Ico` is contained
  in its parent's (`Finset.Ico_subset_Ico`, `cpIv_le`, `mid ≤ P.2`), `Disjoint.mono`.
* `cpIv_depth_unique`: by `cpIv_len` at both depths (integers, `t = 2^d`, `t' = 2^d'`): `m < (k+1) t` and
  `k t' < m + t'`. If `d < d'` then `t' ≥ 2t` (`pow_le_pow_right`, `pow_succ`), so `(k-1) t' < (k+1) t ≤ (k+1) t'/2`,
  i.e. `2(k-1) < k+1`, `k < 3`: contradiction (`nlinarith`). Symmetric for `d' < d` (`lt_trichotomy`).
* `card_cpIvK_mul_le`: if `cpIvK m k = ∅` trivial. Otherwise every element of `cpIvK m k` lies in `cpIv m d` for
  one `d` (pick `d0` from one element; `cpIv_depth_unique` for the others). The `Ico`s are pairwise disjoint
  (`cpIv_disjoint`), each of card `k` (`Nat.card_Ico`) and contained in `Ico 0 m` (`cpIv_le`). So
  `card * k = ∑_{p} card (Ico p) = card (biUnion) ≤ card (Ico 0 m) = m` (`Finset.card_biUnion`,
  `Finset.sum_const`, `Finset.card_le_card`, `Finset.biUnion_subset`).
-/

open Finset

namespace GwExponent.Algebra

/-- Membership in `cpIv m (d+1)`: a child of some interval of depth `d`. -/
private lemma mem_cpIv_succ' {m d : ℕ} {q : ℕ × ℕ} :
    q ∈ cpIv m (d + 1) ↔ ∃ p ∈ cpIv m d,
      q = (p.1, p.1 + (p.2 - p.1 + 1) / 2) ∨ q = (p.1 + (p.2 - p.1 + 1) / 2, p.2) := by
  simp only [cpIv, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- A child of an interval `P = [a, b)` (left or right half) is contained in `Ico P.1 P.2`. -/
private lemma child_subset {P q : ℕ × ℕ} (hP : P.1 ≤ P.2)
    (hq : q = (P.1, P.1 + (P.2 - P.1 + 1) / 2) ∨ q = (P.1 + (P.2 - P.1 + 1) / 2, P.2)) :
    Ico q.1 q.2 ⊆ Ico P.1 P.2 := by
  rcases hq with rfl | rfl
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega

/-- Two distinct children of one interval have disjoint `Ico`s (left and right halves). -/
private lemma children_disjoint {P p p' : ℕ × ℕ}
    (hp : p = (P.1, P.1 + (P.2 - P.1 + 1) / 2) ∨ p = (P.1 + (P.2 - P.1 + 1) / 2, P.2))
    (hp' : p' = (P.1, P.1 + (P.2 - P.1 + 1) / 2) ∨ p' = (P.1 + (P.2 - P.1 + 1) / 2, P.2))
    (hne : p ≠ p') : Disjoint (Ico p.1 p.2) (Ico p'.1 p'.2) := by
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
  · exact absurd rfl hne
  · exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  · exact (Finset.Ico_disjoint_Ico_consecutive _ _ _).symm
  · exact absurd rfl hne

/-- Integer contradiction: with `K ≥ 3`, `x > 0` and `y ≥ 2x`, the two length bounds
`m - K x < x` and `K y - m < y` cannot both hold. -/
private lemma depth_contra {K m x y : ℤ} (hK : 3 ≤ K) (hx : 0 < x) (hxy : 2 * x ≤ y)
    (h1 : m - K * x < x) (h2 : K * y - m < y) : False := by
  have hyx : 0 ≤ y - x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hK) hyx]

/-- Membership in `cpIvK m k` gives a depth and the length. -/
private lemma of_mem_cpIvK {m k : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIvK m k) :
    (∃ d, p ∈ cpIv m d) ∧ p.2 - p.1 = k := by
  unfold cpIvK at hp
  simp only [Finset.mem_filter] at hp
  exact ⟨hp.2.1, hp.2.2⟩

theorem cpIv_disjoint {m d : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ cpIv m d) (hp' : p' ∈ cpIv m d) (hne : p ≠ p') :
    Disjoint (Ico p.1 p.2) (Ico p'.1 p'.2) := by
  induction d generalizing p p' with
  | zero =>
    simp only [cpIv, Finset.mem_singleton] at hp hp'
    exact absurd (hp.trans hp'.symm) hne
  | succ d ih =>
    obtain ⟨P, hP, hpc⟩ := mem_cpIv_succ'.1 hp
    obtain ⟨P', hP', hpc'⟩ := mem_cpIv_succ'.1 hp'
    by_cases hPP : P = P'
    · subst hPP
      exact children_disjoint hpc hpc' hne
    · have hdisj := ih hP hP' hPP
      have hle := (cpIv_le hP).1
      have hle' := (cpIv_le hP').1
      exact Disjoint.mono (child_subset hle hpc) (child_subset hle' hpc') hdisj

theorem cpIv_depth_unique {m d d' : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ cpIv m d) (hp' : p' ∈ cpIv m d')
    (hlen : p.2 - p.1 = p'.2 - p'.1) (h3 : 3 ≤ p.2 - p.1) : d = d' := by
  obtain ⟨h1, h2⟩ := cpIv_len hp
  obtain ⟨h1', h2'⟩ := cpIv_len hp'
  rw [← hlen] at h1' h2'
  have hK : (3 : ℤ) ≤ ((p.2 - p.1 : ℕ) : ℤ) := by exact_mod_cast h3
  rcases lt_trichotomy d d' with h | h | h
  · exfalso
    have hpow : (2 : ℤ) ^ d * 2 ≤ 2 ^ d' := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    exact depth_contra hK (by positivity) (by linarith) h1 h2'
  · exact h
  · exfalso
    have hpow : (2 : ℤ) ^ d' * 2 ≤ 2 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    exact depth_contra hK (by positivity) (by linarith) h1' h2

theorem card_cpIvK_mul_le (m : ℕ) {k : ℕ} (hk : 3 ≤ k) : (cpIvK m k).card * k ≤ m := by
  rcases (cpIvK m k).eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · simp [hE]
  obtain ⟨⟨d0, hd0⟩, hk0⟩ := of_mem_cpIvK hp0
  -- every element of `cpIvK m k` lies at the depth `d0` of `p0`
  have hdepth : ∀ p ∈ cpIvK m k, p ∈ cpIv m d0 := by
    intro p hp
    obtain ⟨⟨d, hd⟩, hkp⟩ := of_mem_cpIvK hp
    have hlen : p.2 - p.1 = p0.2 - p0.1 := by rw [hkp, hk0]
    rw [← cpIv_depth_unique hd hd0 hlen (by omega)]
    exact hd
  have hdisj : (cpIvK m k : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Ico p.1 p.2) :=
    fun p hp q hq hne => cpIv_disjoint (hdepth p hp) (hdepth q hq) hne
  have hterm : ∀ p ∈ cpIvK m k, (Ico p.1 p.2).card = k := fun p hp => by
    rw [Nat.card_Ico]
    exact (of_mem_cpIvK hp).2
  have hcard : ((cpIvK m k).biUnion (fun p => Ico p.1 p.2)).card = (cpIvK m k).card * k := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsub : (cpIvK m k).biUnion (fun p => Ico p.1 p.2) ⊆ Ico 0 m := by
    apply Finset.biUnion_subset.2
    intro p hp
    obtain ⟨⟨d, hd⟩, _⟩ := of_mem_cpIvK hp
    obtain ⟨h1, h2⟩ := cpIv_le hd
    intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico, Nat.sub_zero] at hle
  exact hle

end GwExponent.Algebra

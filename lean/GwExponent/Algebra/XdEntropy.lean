-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Xd: the binomial coefficient `binom(3m, m)` is at least `(27/4)^m / (3m+1)` (package `XdEntropy`)

Source: MSR.md sect. 3, Theorem D, "Numbers" (`binom(j, j/3) = 2^((H(1/3) - o(1)) j)`, `H(1/3) = 0.918`); here in the
exact form `27^m ≤ (3m+1) 4^m binom(3m, m)` (`(27/4)^(1/3) = 2^0.918...`), plus the shift to the window edge.
Numerics: `out_test_xd.txt` (items 1, 2: `xd_entropy` for `m < 200`;
`xd_choose_shift` fails exactly for `m = 3, 4, 5`).

Statements.
* `xd_entropy m`: `27^m ≤ (3m+1) · 4^m · binom(3m, m)`.
* `xd_choose_shift` (`9 ≤ m`): `binom(3m, m) ≤ 27 · binom(3m, m-3)`.

Proof plan.
* `xd_entropy` (about 80 lines). Put `t k := binom(3m, k) · 2^(3m-k)`. Binomial theorem: `∑_{k ≤ 3m} t k = 3^(3m) = 27^m`
  (`add_pow` with `1 + 2`, or `Nat.sum_range_choose_mul_pow`-type; `(1+2)^(3m) = ∑ binom(3m,k) 1^k 2^(3m-k)`;
  `pow_mul`). Ratio: `t (k+1) · 2 (k+1) = t k · (3m - k)` (`Nat.choose_succ_right_eq`), so `t k ≤ t (k+1)` for
  `k < m` (`3m - k ≥ 2k + 2`) and `t (k+1) ≤ t k` for `k ≥ m`. By induction `t k ≤ t m` for all `k ≤ 3m`
  (two monotone runs). Hence `27^m ≤ (3m+1) · t m` (`Finset.sum_le_card_nsmul`, `card_range`), and
  `t m = binom(3m, m) · 2^(2m) = binom(3m,m) · 4^m` (`pow_mul`).
* `xd_choose_shift` (about 30 lines). Three steps of `Nat.choose_succ_right_eq`:
  `binom(n, r+1)(r+1) = binom(n, r)(n - r)` with `n = 3m`, `r = m-3, m-2, m-1`, each ratio `(n-r)/(r+1) ≤ 3` for
  `m ≥ 9` (`3m - r ≤ 3(r+1)`). Multiply: `binom(3m, m) · (m-2)(m-1)m ≤ 27 binom(3m, m-3) · (m-2)(m-1)m`... simplest:
  show `binom(n, r+1) ≤ 3 binom(n, r)` for `r + 1 ≥ m - 2` (from the identity and `n - r ≤ 3(r+1)`,
  `Nat.le_of_mul_le_mul_right`), then chain three times (write `m = (m-3) + 3`).
-/

namespace GwExponent.Algebra

/-- The weighted binomial `t k = 2^(3m-k) · binom(3m, k)`; its sum over `k ≤ 3m` is `3^(3m) = 27^m`. -/
private def xdT (m k : ℕ) : ℕ := 2 ^ (3 * m - k) * (3 * m).choose k

/-- Ratio identity `t (k+1) · 2(k+1) = t k · (3m - k)` for `k + 1 ≤ 3m`, from `choose_succ_right_eq`. -/
private lemma xdT_ratio (m k : ℕ) (hk : k + 1 ≤ 3 * m) :
    xdT m (k + 1) * (2 * (k + 1)) = xdT m k * (3 * m - k) := by
  have he : 3 * m - k = (3 * m - (k + 1)) + 1 := by omega
  have hc := Nat.choose_succ_right_eq (3 * m) k
  rw [he] at hc
  unfold xdT
  rw [he]
  calc 2 ^ (3 * m - (k + 1)) * (3 * m).choose (k + 1) * (2 * (k + 1))
      = 2 ^ (3 * m - (k + 1)) * 2 * ((3 * m).choose (k + 1) * (k + 1)) := by ring
    _ = 2 ^ (3 * m - (k + 1)) * 2 * ((3 * m).choose k * (3 * m - (k + 1) + 1)) := by rw [hc]
    _ = 2 ^ (3 * m - (k + 1) + 1) * (3 * m).choose k * (3 * m - (k + 1) + 1) := by ring

/-- `t` is nondecreasing up to the middle: `t k ≤ t (k+1)` for `k + 1 ≤ m`. -/
private lemma xdT_up (m k : ℕ) (hk : k + 1 ≤ m) : xdT m k ≤ xdT m (k + 1) := by
  have h := xdT_ratio m k (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * (k + 1) by omega)
  rw [h]
  exact Nat.mul_le_mul le_rfl (by omega)

/-- `t` is nonincreasing after the middle: `t (k+1) ≤ t k` for `m ≤ k`. -/
private lemma xdT_down (m k : ℕ) (hk : m ≤ k) (hk1 : k + 1 ≤ 3 * m) :
    xdT m (k + 1) ≤ xdT m k := by
  have h := xdT_ratio m k hk1
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * (k + 1) by omega)
  rw [h]
  exact Nat.mul_le_mul le_rfl (by omega)

/-- The maximum of `t` on `[0, 3m]` is attained at `k = m`. -/
private lemma xdT_le_mid (m k : ℕ) (hk : k ≤ 3 * m) : xdT m k ≤ xdT m m := by
  rcases le_total m k with h | h
  · have key : ∀ j, m + j ≤ 3 * m → xdT m (m + j) ≤ xdT m m := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [← Nat.add_assoc]
        exact le_trans (xdT_down m (m + j) (by omega) (by omega)) (ih (by omega))
    have := key (k - m) (by omega)
    rwa [show m + (k - m) = k by omega] at this
  · have key : ∀ j, j ≤ m → xdT m (m - j) ≤ xdT m m := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have := xdT_up m (m - (j + 1)) (by omega)
        rw [show m - (j + 1) + 1 = m - j by omega] at this
        exact le_trans this (ih (by omega))
    have := key (m - k) (by omega)
    rwa [show m - (m - k) = k by omega] at this

/-- The weighted binomials sum to `3^(3m) = 27^m`. -/
private lemma xdT_sum (m : ℕ) : ∑ k ∈ Finset.range (3 * m + 1), xdT m k = 27 ^ m := by
  have h := add_pow (1 : ℕ) 2 (3 * m)
  have h27 : (27 : ℕ) ^ m = (1 + 2) ^ (3 * m) := by
    rw [pow_mul]
    norm_num
  rw [h27, h]
  unfold xdT
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_comm]

/-- One step of the ratio test for `choose`: `binom(n, r+1) ≤ 3 binom(n, r)` when `n - r ≤ 3(r+1)`. -/
private lemma xd_choose_step (n r : ℕ) (h : n - r ≤ 3 * (r + 1)) :
    n.choose (r + 1) ≤ 3 * n.choose r := by
  have hc := Nat.choose_succ_right_eq n r
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < r + 1 by omega)
  calc n.choose (r + 1) * (r + 1) = n.choose r * (n - r) := hc
    _ ≤ n.choose r * (3 * (r + 1)) := Nat.mul_le_mul le_rfl h
    _ = 3 * n.choose r * (r + 1) := by ring

theorem xd_entropy (m : ℕ) : 27 ^ m ≤ (3 * m + 1) * 4 ^ m * (3 * m).choose m := by
  have hsum : 27 ^ m ≤ (3 * m + 1) * xdT m m := by
    rw [← xdT_sum]
    calc ∑ k ∈ Finset.range (3 * m + 1), xdT m k
        ≤ ∑ k ∈ Finset.range (3 * m + 1), xdT m m :=
          Finset.sum_le_sum (fun k hk => xdT_le_mid m k (by simp at hk; omega))
      _ = (3 * m + 1) * xdT m m := by simp
  have h4 : xdT m m = 4 ^ m * (3 * m).choose m := by
    unfold xdT
    rw [show 3 * m - m = 2 * m by omega, pow_mul]
    norm_num
  rw [h4] at hsum
  rw [mul_assoc]
  exact hsum

theorem xd_choose_shift {m : ℕ} (hm : 9 ≤ m) : (3 * m).choose m ≤ 27 * (3 * m).choose (m - 3) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  have h1 : (3 * (s + 3)).choose (s + 1) ≤ 3 * (3 * (s + 3)).choose s :=
    xd_choose_step _ s (by omega)
  have h2 : (3 * (s + 3)).choose (s + 2) ≤ 3 * (3 * (s + 3)).choose (s + 1) :=
    xd_choose_step _ (s + 1) (by omega)
  have h3 : (3 * (s + 3)).choose (s + 3) ≤ 3 * (3 * (s + 3)).choose (s + 2) :=
    xd_choose_step _ (s + 2) (by omega)
  rw [show s + 3 - 3 = s by omega]
  omega

end GwExponent.Algebra

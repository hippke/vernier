-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarDefs

/-!
# Xd: the window `W_(2m)` for `b = 8` and its factorial sum (package `XdWindow`)

Source: MSR.md sect. 3, Theorem D, "Numbers" (`κ = ⌊2j/3⌋`, `W_κ ⊆ [j/3 - b/2, 2j/3]`, every `binom(j, k)` on `W_κ`
is at least the value at the lower edge, `|W_κ| ≤ j/3 + b/2 + 1`). Here `b = 8`, `κ = 2m`, `m = ⌊J/3⌋`:
`W = dbarWin 8 8 (2m) = [m - 3, 2m]` (`m ≥ 11`), `|W| = m + 4`.
Numerics: `out_test_xd.txt` (items 3-5, `11 ≤ m < 200`, `J ∈ {3m, 3m+1, 3m+2}`).

Statements.
* `xd_win_eq` (`11 ≤ m`): `dbarWin 8 8 (2m) = Icc (m - 3) (2m)`.
* `xd_choose_win` (`11 ≤ m`, `3m ≤ J`, `k ∈ [m-3, 2m]`): `binom(3m, m-3) ≤ binom(J, k)`.
* `xd_win_sum` (`11 ≤ m`, `3m ≤ J`): `binom(3m, m-3) · ∑_{k ∈ dbarWin 8 8 (2m)} k! (J-k)! ≤ (m+4) · J!`.

Proof plan (about 120 lines).
* `xd_win_eq`: `ext k; simp [dbarWin, mem_Icc]; omega`.
* `xd_choose_win`: `binom(3m, m-3) ≤ binom(J, m-3)` (`Nat.choose_le_choose _ hJ`); then unimodality
  `binom(J, m-3) ≤ binom(J, k)` for `m - 3 ≤ k ≤ J - (m - 3)` (here `k ≤ 2m ≤ J - m + 3`). Prove the helper
  "`r ≤ k`, `r + k ≤ n` ⇒ `binom(n, r) ≤ binom(n, k)`": if `k ≤ n/2` induct on `k - r` with
  `Nat.choose_le_succ_of_lt_half_left`; otherwise use `Nat.choose_symm_diff`/`Nat.choose_symm` to replace `k` by
  `n - k` (`r ≤ n - k ≤ n/2`) and reduce to the first case.
* `xd_win_sum`: rewrite with `xd_win_eq`. For each `k ∈ [m-3, 2m]` (`k ≤ J`):
  `binom(J,k) · k! (J-k)! = J!` (`Nat.choose_mul_factorial_mul_factorial`), so
  `binom(3m, m-3) · k! (J-k)! ≤ binom(J,k) · k! (J-k)! = J!` (`xd_choose_win`, `Nat.mul_le_mul_right`).
  `Finset.mul_sum`, `Finset.sum_le_card_nsmul`, `Nat.card_Icc` (`2m + 1 - (m - 3) = m + 4`).
-/

open Finset

namespace GwExponent.Algebra

/-- Left half of unimodality: `binom(n, r) ≤ binom(n, r + d)` as long as `r + d` stays at most `n / 2`. -/
private lemma choose_le_add_of_two_mul_le {n r : ℕ} :
    ∀ d : ℕ, 2 * (r + d) ≤ n → n.choose r ≤ n.choose (r + d)
  | 0, _ => le_rfl
  | d + 1, h => by
      have ih : n.choose r ≤ n.choose (r + d) := choose_le_add_of_two_mul_le d (by omega)
      have step : n.choose (r + d) ≤ n.choose (r + d + 1) :=
        Nat.choose_le_succ_of_lt_half_left (by omega)
      rw [show r + (d + 1) = r + d + 1 by omega]
      exact ih.trans step

/-- Unimodality on the left half: `r ≤ k` and `2 k ≤ n` give `binom(n, r) ≤ binom(n, k)`. -/
private lemma choose_le_of_two_mul_le {n r k : ℕ} (hrk : r ≤ k) (hk : 2 * k ≤ n) :
    n.choose r ≤ n.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  exact choose_le_add_of_two_mul_le d hk

/-- Unimodality of binomial coefficients: `r ≤ k` and `r + k ≤ n` give `binom(n, r) ≤ binom(n, k)`.
On the right half, replace `k` by `n - k` (same binomial coefficient) and use the left-half lemma. -/
private lemma choose_le_choose_of_le_of_add_le {n r k : ℕ} (hrk : r ≤ k) (hsum : r + k ≤ n) :
    n.choose r ≤ n.choose k := by
  rcases le_total (2 * k) n with hk | hk
  · exact choose_le_of_two_mul_le hrk hk
  · have hkn : k ≤ n := by omega
    rw [← Nat.choose_symm hkn]
    exact choose_le_of_two_mul_le (by omega) (by omega)

theorem xd_win_eq {m : ℕ} (hm : 11 ≤ m) : dbarWin 8 8 (2 * m) = Icc (m - 3) (2 * m) := by
  ext k
  simp only [dbarWin, mem_filter, mem_range, mem_Icc]
  omega

/-- Every binomial coefficient `binom(J, k)` with `k` in the window `[m - 3, 2m]` is at least
`binom(3m, m - 3)`, the value at the lower edge (`J ≥ 3m`). -/
theorem xd_choose_win {m J k : ℕ} (hm : 11 ≤ m) (hJ : 3 * m ≤ J) (hk : k ∈ Icc (m - 3) (2 * m)) :
    (3 * m).choose (m - 3) ≤ J.choose k := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  exact (Nat.choose_le_choose _ hJ).trans (choose_le_choose_of_le_of_add_le hk1 (by omega))

theorem xd_win_sum {m J : ℕ} (hm : 11 ≤ m) (hJ : 3 * m ≤ J) :
    (3 * m).choose (m - 3) * ∑ k ∈ dbarWin 8 8 (2 * m), k.factorial * (J - k).factorial ≤
      (m + 4) * J.factorial := by
  rw [xd_win_eq hm, Finset.mul_sum]
  have hterm : ∀ k ∈ Icc (m - 3) (2 * m),
      (3 * m).choose (m - 3) * (k.factorial * (J - k).factorial) ≤ J.factorial := by
    intro k hk
    have hkJ : k ≤ J := by
      have := mem_Icc.mp hk
      omega
    calc (3 * m).choose (m - 3) * (k.factorial * (J - k).factorial)
        ≤ J.choose k * (k.factorial * (J - k).factorial) :=
          Nat.mul_le_mul_right _ (xd_choose_win hm hJ hk)
      _ = J.choose k * k.factorial * (J - k).factorial := by ring
      _ = J.factorial := Nat.choose_mul_factorial_mul_factorial hkJ
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Nat.card_Icc, smul_eq_mul, show 2 * m + 1 - (m - 3) = m + 4 by omega]

end GwExponent.Algebra

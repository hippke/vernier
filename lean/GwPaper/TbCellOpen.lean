-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbLex

/-!
# Tb package `TbCellOpen`: the open truncated octahedron lies in the nearest-point cell

Statements:
* `tb_sqn_sub`: `sqn (y - b) = sqn y - 2 ⟨b, y⟩ + sqn b`;
* `tb_even_term`: for an integer `c` and `|y| < 1`: `0 ≤ 2c² - 2cy`, with `<` if `c ≠ 0`;
* `tb_odd_term`: for an odd integer `n` and `|y| < 1`: `1/2 - s y ≤ n²/2 - n y` where `s = 1` if `n > 0` and
  `s = -1` if `n < 0`;
* `tb_open_strict`: `y ∈ truncOctOpen`, `k ≠ 0` → `sqn y < sqn (y - bccHom k)`;
* `tb_open_sub_cell`: `truncOctOpen ⊆ tbCell`.

Mathematics (parity argument, no sorting). `sqn (y - b) - sqn y = sqn b - 2⟨b,y⟩ = 2 Σ_i (b_i²/2 - b_i y_i)`.
Write `b = bccHom k = (2k₀ + k₂, 2k₁ + k₂, k₂)`.
* `k₂` even, `k₂ = 2e` (`Int.even_or_odd`): `b = 2c`, `c = (k₀ + e, k₁ + e, e) ≠ 0` (else `k = 0`), and
  `b_i²/2 - b_i y_i = 2c_i² - 2c_i y_i ≥ 0`, strictly for `c_i ≠ 0` since `|c_i| ≥ 1 > |y_i|` (`tb_even_term`).
* `k₂` odd: all `b_i` are odd (`Int.odd_add`, `Odd.add_even`), so by `tb_odd_term`
  `Σ_i (b_i²/2 - b_i y_i) ≥ 3/2 - (s₀ y₀ + s₁ y₁ + s₂ y₂)` with signs `s_i = ±1`, and
  `|s₀ y₀ + s₁ y₁ + s₂ y₂| < 3/2` is one of the four hexagonal conditions of `truncOctOpen` (8 sign cases; for
  `s = (1,1,1)` use `|y0 + y1 + y2| < 3/2`, for `(1,1,-1)` `|y0 + y1 - y2|`, for `(1,-1,1)` `|y0 - y1 + y2|`, for
  `(1,-1,-1)` `|y0 - y1 - y2|`, and their negatives with the same conditions; `abs_lt.1` then `linarith`).

Proof plan.
1. `tb_sqn_sub`: `simp only [sqn, Fin.sum_univ_three, Pi.sub_apply]; ring`.
2. `tb_even_term`: `abs_lt.1 hy`; cases `c = 0` (trivial) / `1 ≤ c` / `c ≤ -1` (`Int.cast_le`, `exact_mod_cast`);
   `nlinarith`.
3. `tb_odd_term`: `obtain ⟨e, rfl⟩ := hn` (`n = 2e + 1`); if `0 ≤ e` then `n > 0`, `s = 1`, and the difference is
   `2e(1 + e - y) ≥ 0`; if `e ≤ -1` then `n < 0`, `s = -1`, `n = -(2e' + 1)` with `e' = -e - 1 ≥ 0`, difference
   `2e'(1 + e' + y) ≥ 0`. `push_cast; nlinarith [abs_lt.1 hy]`. State `s` as `if 0 < n then 1 else -1`
   (`split_ifs`).
4. `tb_open_strict`: rewrite with `tb_sqn_sub` and `tb_bccHom_apply*`; case on `Int.even_or_odd (k 2)`; apply the two
   term lemmas to each coordinate; in the even case one `c_i ≠ 0` gives strictness (`by_contra`, all `c_i = 0` gives
   `k = 0` via `funext i; fin_cases i; omega`); in the odd case the oddness of `2 k_i + k₂` is
   `Even.add_odd (even_two_mul _) h2`; sign cases `rcases lt_or_gt_of_ne (Odd.pos/ne_zero)`; then `linarith` with the
   relevant `abs_lt` conjunct of `hy`.
5. `tb_open_sub_cell`: `intro y hy k hk; exact tb_key_lt_of_sqn _ _ (tb_open_strict y hy k hk)`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_sqn_sub (y b : Fin 3 → ℝ) : sqn (y - b) = sqn y - 2 * ∑ i, b i * y i + sqn b := by
  simp only [sqn, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem tb_even_term (c : ℤ) (y : ℝ) (hy : |y| < 1) :
    0 ≤ 2 * (c : ℝ) ^ 2 - 2 * c * y ∧ (c ≠ 0 → 0 < 2 * (c : ℝ) ^ 2 - 2 * c * y) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have key : c = 0 ∨ 1 ≤ c ∨ c ≤ -1 := by omega
  rcases key with h | h | h
  · subst h; simp
  · have h' : (1 : ℝ) ≤ c := by exact_mod_cast h
    constructor <;> intros <;> nlinarith
  · have h' : (c : ℝ) ≤ -1 := by exact_mod_cast h
    constructor <;> intros <;> nlinarith

theorem tb_odd_term (n : ℤ) (hn : Odd n) (y : ℝ) (hy : |y| < 1) :
    1 / 2 - (if 0 < n then y else -y) ≤ (n : ℝ) ^ 2 / 2 - n * y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  obtain ⟨e, rfl⟩ := hn
  split_ifs with h
  · have he : 0 ≤ e := by omega
    have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
    push_cast
    nlinarith
  · have he : e ≤ -1 := by omega
    have he' : (e : ℝ) ≤ -1 := by exact_mod_cast he
    push_cast
    nlinarith

private lemma tb_open_strict_aux (y : Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    sqn (y - b) - sqn y = 2 * ((b 0 ^ 2 / 2 - b 0 * y 0) + (b 1 ^ 2 / 2 - b 1 * y 1)
      + (b 2 ^ 2 / 2 - b 2 * y 2)) := by
  rw [tb_sqn_sub]; simp only [sqn, Fin.sum_univ_three]; ring

theorem tb_open_strict (y : Fin 3 → ℝ) (hy : y ∈ truncOctOpen) (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    sqn y < sqn (y - bccHom k) := by
  obtain ⟨hi, ha, hb, hc, hd⟩ := hy
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have hfun : sqn (y - bccHom k) - sqn y = _ := tb_open_strict_aux y (bccHom k)
  suffices 0 < sqn (y - bccHom k) - sqn y by linarith
  rw [hfun]
  simp only [tb_bccHom_apply0, tb_bccHom_apply1, tb_bccHom_apply2]
  rcases Int.even_or_odd (k 2) with ⟨e, he⟩ | ho
  · -- k 2 = e + e
    have hc0 : (2 * (k 0 : ℝ) + k 2) = 2 * ((k 0 + e : ℤ) : ℝ) := by
      rw [he]; push_cast; ring
    have hc1 : (2 * (k 1 : ℝ) + k 2) = 2 * ((k 1 + e : ℤ) : ℝ) := by
      rw [he]; push_cast; ring
    have hc2 : ((k 2 : ℤ) : ℝ) = 2 * (e : ℝ) := by
      rw [he]; push_cast; ring
    obtain ⟨a0, a0'⟩ := tb_even_term (k 0 + e) (y 0) h0
    obtain ⟨a1, a1'⟩ := tb_even_term (k 1 + e) (y 1) h1
    obtain ⟨a2, a2'⟩ := tb_even_term e (y 2) h2
    have e0 : (2 * (k 0 : ℝ) + k 2) ^ 2 / 2 - (2 * (k 0 : ℝ) + k 2) * y 0
        = 2 * ((k 0 + e : ℤ) : ℝ) ^ 2 - 2 * ((k 0 + e : ℤ) : ℝ) * y 0 := by
      rw [hc0]; ring
    have e1 : (2 * (k 1 : ℝ) + k 2) ^ 2 / 2 - (2 * (k 1 : ℝ) + k 2) * y 1
        = 2 * ((k 1 + e : ℤ) : ℝ) ^ 2 - 2 * ((k 1 + e : ℤ) : ℝ) * y 1 := by
      rw [hc1]; ring
    have e2 : ((k 2 : ℤ) : ℝ) ^ 2 / 2 - (k 2 : ℝ) * y 2
        = 2 * (e : ℝ) ^ 2 - 2 * (e : ℝ) * y 2 := by
      rw [hc2]; ring
    rw [e0, e1, e2]
    by_cases q0 : k 0 + e = 0
    · by_cases q1 : k 1 + e = 0
      · have q2 : e ≠ 0 := by
          intro q
          apply hk
          funext i
          fin_cases i <;> simp <;> omega
        have := a2' q2
        linarith
      · have := a1' q1
        linarith
    · have := a0' q0
      linarith
  · -- k 2 odd
    have o0 : Odd (2 * k 0 + k 2) := Even.add_odd (even_two_mul _) ho
    have o1 : Odd (2 * k 1 + k 2) := Even.add_odd (even_two_mul _) ho
    have t0 := tb_odd_term _ o0 (y 0) h0
    have t1 := tb_odd_term _ o1 (y 1) h1
    have t2 := tb_odd_term _ ho (y 2) h2
    push_cast at t0 t1
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
    obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
    split_ifs at t0 t1 t2 <;> linarith

theorem tb_open_sub_cell : truncOctOpen ⊆ tbCell := by
  intro y hy k hk
  exact tb_key_lt_of_sqn _ _ (tb_open_strict y hy k hk)

end GwPaper.Ct

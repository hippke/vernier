-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ta package `TaD4PolyB`: polynomial leaf away from the minimum of the 4-tap capture

`80/9 ≤ 9.8696 (1 - 9.8697 x²/6)² (1 + x² (1/(x+1)² + 1/(x-1)² + 1/(x-2)²))` for `0 < x ≤ 3/10`
(`9.8696 < π² < 9.8697`). Margin: the left side minus `80/9` is `≥ 0.195` on the interval (minimum at `x = 3/10`);
after clearing the positive denominator `(x+1)²(x-1)²(x-2)²` the numerator polynomial has no root in `[0, 3/10]`
(exact sympy check). Plain real inequality; no `π`.

* `ta_d4_polyB_piece`: monotone interval bound: for `0 ≤ a ≤ x ≤ b ≤ 3/10` the leaf at `x` is at least
  `LB(a, b) = 9.8696 (1 - 9.8697 b²/6)² (1 + a² (1/(b+1)² + 1/(a-1)² + 1/(a-2)²))`.
* `ta_d4_polyB`: the leaf.

## Proof plan
* piece: on `[0, 3/10]`: `0 < 1 - c b²/6 ≤ 1 - c x²/6` (so the squares compare, `pow_le_pow_left₀`);
  `a² ≤ x²`; `1/(b+1)² ≤ 1/(x+1)²` (`one_div_le_one_div_of_le`, `pow_le_pow_left₀`); `1/(a-1)² ≤ 1/(x-1)²` and
  `1/(a-2)² ≤ 1/(x-2)²` (write `(a-1)² = (1-a)²`, `1 - x ≤ 1 - a`); all factors `≥ 0`; combine with
  `mul_le_mul` (`gcongr` should do most of it once the factor inequalities are in context).
* leaf (rigorous interval route, exact rational check): partition
  `(0, 3/10]` at `0, 3/20, 16/100, 17/100, ..., 29/100, 3/10` (the first piece `[0, 3/20]`, then 15 pieces of width
  `1/100`); on every piece `LB(a, b) ≥ 80/9` with margin `≥ 0.032` (`norm_num`). Case split by `rcases le_or_lt x
  (3/20)` etc. (or a small helper `∀ k < 15, ...` with `interval_cases`), apply `ta_d4_polyB_piece` and `norm_num`.
  Alternative exact route: `field_simp`; `rw [div_le_div_iff (by positivity) (by positivity)]`; `nlinarith` on the
  degree-10 polynomial (may time out).
-/

namespace GwPaper.Ct

theorem ta_d4_polyB_piece (a b x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 3 / 10) :
    98696 / 10000 * (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 *
        (1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2)) ≤
      98696 / 10000 * (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 *
        (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := by
  have hx0 : 0 ≤ x := le_trans ha hax
  have hb0 : 0 ≤ b := le_trans hx0 hxb
  have hx3 : x ≤ 3 / 10 := le_trans hxb hb
  have hb2 : b ^ 2 ≤ 9 / 100 := by nlinarith
  have hbx : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 hxb 2
  have hax2 : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha hax 2
  have hf0 : 0 ≤ 1 - 98697 / 10000 * b ^ 2 / 6 := by nlinarith
  have hf : 1 - 98697 / 10000 * b ^ 2 / 6 ≤ 1 - 98697 / 10000 * x ^ 2 / 6 := by nlinarith
  have hfs : (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 ≤ (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 :=
    pow_le_pow_left₀ hf0 hf 2
  have t1 : 1 / (b + 1) ^ 2 ≤ 1 / (x + 1) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t2 : 1 / (a - 1) ^ 2 ≤ 1 / (x - 1) ^ 2 := by
    have e1 : (a - 1) ^ 2 = (1 - a) ^ 2 := by ring
    have e2 : (x - 1) ^ 2 = (1 - x) ^ 2 := by ring
    rw [e1, e2]
    apply one_div_le_one_div_of_le (by nlinarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t3 : 1 / (a - 2) ^ 2 ≤ 1 / (x - 2) ^ 2 := by
    have e1 : (a - 2) ^ 2 = (2 - a) ^ 2 := by ring
    have e2 : (x - 2) ^ 2 = (2 - x) ^ 2 := by ring
    rw [e1, e2]
    apply one_div_le_one_div_of_le (by nlinarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS0 : 0 ≤ 1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2 := by positivity
  have hS : 1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2 ≤
      1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2 := by linarith
  have hP : a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2) ≤
      x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2) :=
    mul_le_mul hax2 hS hS0 (sq_nonneg x)
  have hP0 : 0 ≤ a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2) :=
    mul_nonneg (sq_nonneg a) hS0
  have hQ : 1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2) ≤
      1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2) := by linarith
  have hQ0 : 0 ≤ 1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2) := by linarith
  have hfs0 : 0 ≤ (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 := sq_nonneg _
  have h1 : (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 *
        (1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2)) ≤
      (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 *
        (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) :=
    mul_le_mul hfs hQ hQ0 (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 98696 / 10000)
  simpa only [mul_assoc] using this

/-- Interval bound used by the leaf. -/
private lemma tab_piece_ge (a b x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 3 / 10)
    (hLB : 80 / 9 ≤ 98696 / 10000 * (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 *
        (1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2))) :
    80 / 9 ≤ 98696 / 10000 * (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 *
      (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) :=
  le_trans hLB (ta_d4_polyB_piece a b x ha hax hxb hb)

theorem ta_d4_polyB (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 3 / 10) :
    80 / 9 ≤ 98696 / 10000 * (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 *
      (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ x → x ≤ b → b ≤ 3 / 10 →
      80 / 9 ≤ 98696 / 10000 * (1 - 98697 / 10000 * b ^ 2 / 6) ^ 2 *
        (1 + a ^ 2 * (1 / (b + 1) ^ 2 + 1 / (a - 1) ^ 2 + 1 / (a - 2) ^ 2)) →
      80 / 9 ≤ 98696 / 10000 * (1 - 98697 / 10000 * x ^ 2 / 6) ^ 2 *
        (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) :=
    fun a b ha hax hxb hb h => tab_piece_ge a b x ha hax hxb hb h
  by_cases hA : x ≤ 3 / 20
  · exact key 0 (3 / 20) le_rfl h0.le hA (by norm_num) (by norm_num)
  rw [not_le] at hA
  -- pieces of width 1/100 from 15/100 + k/100 to 15/100 + (k+1)/100
  have hk : ∃ k : ℕ, k < 15 ∧ (15 + (k:ℝ)) / 100 ≤ x ∧ x ≤ (16 + (k:ℝ)) / 100 := by
    have hm1 : 15 < ⌈100 * x⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith)
    have hm2 : ⌈100 * x⌉₊ ≤ 30 := Nat.ceil_le.2 (by push_cast; linarith)
    have hm3 : (100 * x) ≤ (⌈100 * x⌉₊ : ℝ) := Nat.le_ceil _
    have hm4 : (⌈100 * x⌉₊ : ℝ) < 100 * x + 1 := Nat.ceil_lt_add_one (by linarith)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌈100 * x⌉₊ = k + 16 := ⟨⌈100 * x⌉₊ - 16, by omega⟩
    rw [hk] at hm3 hm4
    push_cast at hm3 hm4
    refine ⟨k, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨k, hk15, hkl, hku⟩ := hk
  have : k ∈ Finset.range 15 := Finset.mem_range.2 hk15
  have hkc : k ≤ 14 := by omega
  interval_cases k <;> norm_num at hkl hku <;>
    exact key _ _ (by norm_num) hkl hku (by norm_num) (by norm_num)

end GwPaper.Ct

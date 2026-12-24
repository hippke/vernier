-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvArith

/-!
# Nv: soundness of interval multiplication and natural powers

`ivMul p a b` encloses `x * y` for `x ∈ a`, `y ∈ b` (any signs); `ivPow p a k` encloses `x ^ k`.

Proof plan.
* Corner lemma (`mul_mem_corners`, private helper suggested): for reals `a₁ ≤ x ≤ a₂`, `b₁ ≤ y ≤ b₂`:
  `min (min (a₁b₁) (a₁b₂)) (min (a₂b₁) (a₂b₂)) ≤ x*y ≤ max (...)`. Proof: `x*y` is affine in `x` for fixed
  `y`, so `x*y ≥ min (a₁*y) (a₂*y)` (cases on the sign of `y`: `mul_le_mul_of_nonneg_right` /
  `mul_le_mul_of_nonpos_right`); then `a₁*y ≥ min (a₁b₁) (a₁b₂)` (cases on the sign of `a₁`), same for
  `a₂`; combine with `min_le_iff`/`le_min_iff`. Upper bound symmetric (or apply the lower bound to `-x`).
* `mem_ivMul`: with `A_i = a.i / 2^p`, `B_j = b.j / 2^p` the corner products are `c_ij / 2^(2p)`
  (`push_cast`, `field_simp`). The real min of the `c_ij/2^{2p}` equals `(min c_ij : ℤ)/2^{2p}`
  (`Int.cast_min`, `min_div_div_right` with positive divisor). Then `fdiv_le (min ..) (sc_pos p)` gives
  `fdiv(min)/2^p ≤ min/2^p/2^p`; same for max with `le_cdiv`.
* `mem_ivPow`: induction on `k`. `ivPow p a 0 = (sc p, sc p)` and `x^0 = 1 = 2^p/2^p` (`sc_int_eq`);
  `ivPow p a (k+1) = ivMul p (ivPow p a k) a` by `rfl`, `pow_succ`, `mem_ivMul`.
-/

namespace GwPaper.Nv

private lemma nvmul_one (c lo hi t : ℝ) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    min (c * lo) (c * hi) ≤ c * t ∧ c * t ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

private lemma nvmul_corner (a1 a2 b1 b2 x y : ℝ) (hx1 : a1 ≤ x) (hx2 : x ≤ a2)
    (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx := nvmul_one y a1 a2 x hx1 hx2
  have h1 := nvmul_one a1 b1 b2 y hy1 hy2
  have h2 := nvmul_one a2 b1 b2 y hy1 hy2
  rw [mul_comm y x] at hx
  constructor
  · refine le_trans ?_ hx.1
    rw [mul_comm y a1, mul_comm y a2]
    exact min_le_min h1.1 h2.1
  · refine le_trans hx.2 ?_
    rw [mul_comm y a1, mul_comm y a2]
    exact max_le_max h1.2 h2.2

theorem mem_ivMul {p : ℕ} {a b : Iv} {x y : ℝ} (ha : Mem p a x) (hb : Mem p b y) :
    Mem p (ivMul p a b) (x * y) := by
  obtain ⟨hx1, hx2⟩ := ha
  obtain ⟨hy1, hy2⟩ := hb
  have hq : (0 : ℝ) < 2 ^ p := by positivity
  have hs : 0 < sc p := sc_pos p
  have hsr : ((sc p : ℕ) : ℝ) = 2 ^ p := sc_eq p
  obtain ⟨hl, hu⟩ := nvmul_corner _ _ _ _ x y hx1 hx2 hy1 hy2
  have e : ∀ u v : ℤ, ((u : ℝ) / 2 ^ p) * ((v : ℝ) / 2 ^ p) = ((u * v : ℤ) : ℝ) / 2 ^ p / 2 ^ p := by
    intro u v; push_cast; field_simp
  simp only [e] at hl hu
  unfold ivMul
  simp only [Mem]
  constructor
  · refine le_trans ?_ hl
    have := fdiv_le (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) hs
    rw [hsr] at this
    have h2 := div_le_div_of_nonneg_right this hq.le
    refine h2.trans (le_of_eq ?_)
    push_cast
    rw [min_div_div_right hq.le, min_div_div_right hq.le, min_div_div_right hq.le,
      min_div_div_right hq.le, min_div_div_right hq.le, min_div_div_right hq.le]
  · refine le_trans hu ?_
    have := le_cdiv (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) hs
    rw [hsr] at this
    have h2 := div_le_div_of_nonneg_right this hq.le
    refine (le_of_eq ?_).trans h2
    push_cast
    rw [max_div_div_right hq.le, max_div_div_right hq.le, max_div_div_right hq.le,
      max_div_div_right hq.le, max_div_div_right hq.le, max_div_div_right hq.le]

theorem mem_ivPow {p : ℕ} {a : Iv} {x : ℝ} (ha : Mem p a x) (k : ℕ) : Mem p (ivPow p a k) (x ^ k) := by
  induction k with
  | zero =>
    have h : ivPow p a 0 = ((sc p : ℤ), (sc p : ℤ)) := rfl
    rw [h, pow_zero]
    simp only [Mem, sc_int_eq]
    have hq : (0 : ℝ) < 2 ^ p := by positivity
    rw [div_self hq.ne']
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have h : ivPow p a (k + 1) = ivMul p (ivPow p a k) a := rfl
    rw [h, pow_succ]
    exact mem_ivMul ih ha

end GwPaper.Nv

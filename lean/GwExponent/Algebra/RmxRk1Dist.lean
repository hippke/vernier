-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: distance to a rank-one matrix (package 5)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (i) (Eckart-Young, used only in the easy direction): if every bilinear
value `pᵀ T q` with unit `p, q` is at most `s ≥ 0`, then every rank-one `u vᵀ` has `‖T - u vᵀ‖² ≥ ‖T‖² - s²`.

## Proof plan
* Put `nu := ∑ u²`, `nv := ∑ v²`. If `nu = 0` or `nv = 0` then `u = 0` or `v = 0` (`Finset.sum_eq_zero_iff_of_nonneg`),
  the right side is `∑ T²`, and `s² ≥ 0` closes it.
* Else `p := u / √nu`, `q := v / √nv` are unit (`Real.sq_sqrt`, `Finset.sum_div`), `t := √nu * √nv`, `u x * v y = t * p x * q y`.
  Let `k := ∑ x, ∑ y, p x * T x y * q y`. Then `k ≤ s` (`hT p q`) and `-k ≤ s` (`hT (-p) q`, `-p` is unit), so `k² ≤ s²`
  (`sq_le_sq'`). Expand: `∑ (T - t p q)² = ∑ T² - 2 t k + t² (∑ p²)(∑ q²) = ∑ T² - 2 t k + t² ≥ ∑ T² - k²`
  (`(t - k)² ≥ 0`); `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_mul_sum`; `nlinarith`.
-/

open Finset

namespace GwExponent.Algebra

/-- Expansion of the squared distance to a rank-one tensor `u vᵀ`: `‖T - u vᵀ‖² = ‖T‖² - 2 uᵀ T v + ‖u‖² ‖v‖²`. -/
private lemma rmx_dist_expand {X Y : Type*} [Fintype X] [Fintype Y] (T : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :
    ∑ x, ∑ y, (T x y - u x * v y) ^ 2
      = ∑ x, ∑ y, T x y ^ 2 - 2 * (∑ x, ∑ y, u x * T x y * v y) + (∑ x, u x ^ 2) * (∑ y, v y ^ 2) := by
  have h1 : ∀ x y, (T x y - u x * v y) ^ 2 = T x y ^ 2 - 2 * (u x * T x y * v y) + u x ^ 2 * v y ^ 2 :=
    fun x y => by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_mul_sum]

/-- Scalar step: with `B = a b k`, `a² = ‖u‖²`, `b² = ‖v‖²` and `|k| ≤ s`, we get `2 B - ‖u‖² ‖v‖² ≤ s²`. -/
private lemma rmx_dist_aux (B k a b nu nv s : ℝ) (ha : a ^ 2 = nu) (hb : b ^ 2 = nv) (hB : B = a * b * k)
    (hk : k ≤ s) (hk' : -k ≤ s) : 2 * B - nu * nv ≤ s ^ 2 := by
  have hk2 : k ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hk
  rw [hB, ← ha, ← hb]
  nlinarith [sq_nonneg (a * b - k)]


theorem rmx_rank_one_dist {X Y : Type*} [Fintype X] [Fintype Y] (T : X → Y → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hT : ∀ (p : X → ℝ) (q : Y → ℝ), RmxUnit p → RmxUnit q → ∑ x, ∑ y, p x * T x y * q y ≤ s)
    (u : X → ℝ) (v : Y → ℝ) :
    ∑ x, ∑ y, T x y ^ 2 - s ^ 2 ≤ ∑ x, ∑ y, (T x y - u x * v y) ^ 2 := by
  rw [rmx_dist_expand]
  suffices hkey : 2 * (∑ x, ∑ y, u x * T x y * v y) - (∑ x, u x ^ 2) * (∑ y, v y ^ 2) ≤ s ^ 2 by
    linarith
  have hnu0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hnv0 : 0 ≤ ∑ y, v y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  rcases hnu0.eq_or_lt with hz | hpos
  · -- `‖u‖ = 0`, so `u = 0` and the bilinear term vanishes
    have hu : ∀ x, u x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun x => u x ^ 2)
        (fun x _ => sq_nonneg (u x))).1 hz.symm x (Finset.mem_univ x)
      simpa using this
    have hB : ∑ x, ∑ y, u x * T x y * v y = 0 := by simp [hu]
    rw [hB, ← hz]
    nlinarith [sq_nonneg s]
  rcases hnv0.eq_or_lt with hzv | hposv
  · -- `‖v‖ = 0`, so `v = 0` and the bilinear term vanishes
    have hv : ∀ y, v y = 0 := fun y => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun y => v y ^ 2)
        (fun y _ => sq_nonneg (v y))).1 hzv.symm y (Finset.mem_univ y)
      simpa using this
    have hB : ∑ x, ∑ y, u x * T x y * v y = 0 := by simp [hv]
    rw [hB, ← hzv]
    nlinarith [sq_nonneg s]
  -- both nonzero: normalise `u = a p`, `v = b q` with unit `p`, `q`
  have ha : 0 < √(∑ x, u x ^ 2) := Real.sqrt_pos.2 hpos
  have hb : 0 < √(∑ y, v y ^ 2) := Real.sqrt_pos.2 hposv
  have ha2 : √(∑ x, u x ^ 2) ^ 2 = ∑ x, u x ^ 2 := Real.sq_sqrt hnu0
  have hb2 : √(∑ y, v y ^ 2) ^ 2 = ∑ y, v y ^ 2 := Real.sq_sqrt hnv0
  have hpu : RmxUnit (fun x => u x / √(∑ x, u x ^ 2)) := by
    unfold RmxUnit
    simp only [div_pow]
    rw [← Finset.sum_div, ha2, div_self hpos.ne']
  have hqv : RmxUnit (fun y => v y / √(∑ y, v y ^ 2)) := by
    unfold RmxUnit
    simp only [div_pow]
    rw [← Finset.sum_div, hb2, div_self hposv.ne']
  have hpu' : RmxUnit (fun x => -(u x / √(∑ x, u x ^ 2))) := by
    unfold RmxUnit at hpu ⊢
    simp only [neg_sq]
    exact hpu
  have hk : ∑ x, ∑ y, (u x / √(∑ x, u x ^ 2)) * T x y * (v y / √(∑ y, v y ^ 2)) ≤ s :=
    hT _ _ hpu hqv
  have hk' : -(∑ x, ∑ y, (u x / √(∑ x, u x ^ 2)) * T x y * (v y / √(∑ y, v y ^ 2))) ≤ s := by
    have := hT _ _ hpu' hqv
    simpa [neg_mul, Finset.sum_neg_distrib] using this
  have hB : ∑ x, ∑ y, u x * T x y * v y
      = √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)
        * ∑ x, ∑ y, (u x / √(∑ x, u x ^ 2)) * T x y * (v y / √(∑ y, v y ^ 2)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    field_simp
  exact rmx_dist_aux _ _ _ _ _ _ s ha2 hb2 hB hk hk'

end GwExponent.Algebra

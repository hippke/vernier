-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: a top left singular direction exists (package 7)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (ii) (`u_C` = top singular vector). For a finite matrix `H` with a
nonempty row type there is a unit vector `a` maximising `‖aᵀ H‖²` on the unit sphere, in the homogeneous form
`‖bᵀ H‖² ≤ ‖aᵀ H‖² ‖b‖²` for all `b`.

## Proof plan
* The set `S := {a : Cc → ℝ | ∑ c, a c ^ 2 = 1}` is compact: closed (`isClosed_eq`, continuity by `continuity`/`fun_prop`)
  and bounded (`|a c| ≤ 1` on `S`; `Metric.isBounded_iff_subset_closedBall`, `pi_norm_le_iff_of_nonneg`); use
  `Metric.isCompact_of_isClosed_isBounded`. Nonempty: `Pi.single c0 1` with `c0 : Cc` from `Nonempty`.
* `G a := ∑ z, (∑ c, a c * H c z)²` is continuous; `IsCompact.exists_isMaxOn` gives `a ∈ S` with `G b ≤ G a` on `S`.
* Homogeneity: for `b ≠ 0` (i.e. `nb := ∑ b² > 0`), `b / √nb ∈ S` and `G (b / √nb) = G b / nb`; so `G b ≤ G a * nb`.
  For `nb = 0`, `b = 0` and both sides are `0`.
-/

open Finset

namespace GwExponent.Algebra

/-- Scaling the coefficient vector by `k` scales the squared row norms by `k ^ 2`. -/
private lemma rmx_dir_scale {Cc Z : Type*} [Fintype Cc] [Fintype Z] (H : Cc → Z → ℝ) (k : ℝ)
    (b : Cc → ℝ) :
    ∑ z, (∑ c, (k * b c) * H c z) ^ 2 = k ^ 2 * ∑ z, (∑ c, b c * H c z) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : ∑ c, (k * b c) * H c z = k * ∑ c, b c * H c z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h, mul_pow]

/-- The unit sphere `∑ a c ^ 2 = 1` of the coefficient space is compact. -/
private lemma rmx_dir_sphere_compact {Cc : Type*} [Fintype Cc] [Nonempty Cc] :
    IsCompact {a : Cc → ℝ | ∑ c, a c ^ 2 = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Cc → ℝ)]
    refine ⟨1, fun a ha => ?_⟩
    have ha' : ∑ c, a c ^ 2 = 1 := ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    rw [Real.norm_eq_abs]
    have h1 : a c ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun c => a c ^ 2) (fun i _ => sq_nonneg (a i))
        (Finset.mem_univ c)
      simpa [ha'] using this
    nlinarith [abs_nonneg (a c), sq_abs (a c)]

theorem rmx_max_dir {Cc Z : Type*} [Fintype Cc] [Nonempty Cc] [Fintype Z] (H : Cc → Z → ℝ) :
    ∃ a : Cc → ℝ, RmxUnit a ∧
      ∀ b : Cc → ℝ, ∑ z, (∑ c, b c * H c z) ^ 2 ≤ (∑ z, (∑ c, a c * H c z) ^ 2) * ∑ c, b c ^ 2 := by
  classical
  obtain ⟨c0⟩ := ‹Nonempty Cc›
  have hS : IsCompact {a : Cc → ℝ | ∑ c, a c ^ 2 = 1} := rmx_dir_sphere_compact
  have hne : {a : Cc → ℝ | ∑ c, a c ^ 2 = 1}.Nonempty := by
    refine ⟨Pi.single c0 1, ?_⟩
    simp [Pi.single_apply]
  have hG : Continuous fun a : Cc → ℝ => ∑ z, (∑ c, a c * H c z) ^ 2 := by
    fun_prop
  obtain ⟨a, haS, hmax⟩ := hS.exists_isMaxOn hne hG.continuousOn
  refine ⟨a, haS, fun b => ?_⟩
  have hnb0 : 0 ≤ ∑ c, b c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg (b c)
  rcases hnb0.eq_or_lt with h0 | hpos
  · -- degenerate case: `b = 0`, both sides vanish
    have hb0 : ∀ c, b c = 0 := by
      intro c
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).mp h0.symm
        c (Finset.mem_univ c)
      exact (pow_eq_zero_iff two_ne_zero).mp h1
    simp [hb0]
  · -- main case: rescale `b` to the unit sphere by `s⁻¹`, `s = √(∑ b c ^ 2)`
    obtain ⟨s, hs2, hspos⟩ : ∃ s : ℝ, s ^ 2 = ∑ c, b c ^ 2 ∧ 0 < s :=
      ⟨Real.sqrt _, Real.sq_sqrt hnb0, Real.sqrt_pos.mpr hpos⟩
    have hnb : s⁻¹ ^ 2 * ∑ c, b c ^ 2 = 1 := by
      rw [inv_pow, ← hs2, inv_mul_cancel₀ (pow_ne_zero 2 hspos.ne')]
    have hb'S : (fun c => s⁻¹ * b c) ∈ {a : Cc → ℝ | ∑ c, a c ^ 2 = 1} := by
      show ∑ c, (s⁻¹ * b c) ^ 2 = 1
      have h1 : ∑ c, (s⁻¹ * b c) ^ 2 = (s⁻¹ ^ 2) * ∑ c, b c ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hnb]
    -- the maximality of `a` at the rescaled vector, with the scaling identity
    have hle : ∑ z, (∑ c, (s⁻¹ * b c) * H c z) ^ 2 ≤ ∑ z, (∑ c, a c * H c z) ^ 2 :=
      isMaxOn_iff.mp hmax _ hb'S
    rw [rmx_dir_scale H s⁻¹ b] at hle
    have key := mul_le_mul_of_nonneg_left hle hnb0
    have e : (∑ c, b c ^ 2) * (s⁻¹ ^ 2 * ∑ z, (∑ c, b c * H c z) ^ 2)
        = ∑ z, (∑ c, b c * H c z) ^ 2 := by
      calc (∑ c, b c ^ 2) * (s⁻¹ ^ 2 * ∑ z, (∑ c, b c * H c z) ^ 2)
          = (s⁻¹ ^ 2 * ∑ c, b c ^ 2) * ∑ z, (∑ c, b c * H c z) ^ 2 := by ring
        _ = ∑ z, (∑ c, b c * H c z) ^ 2 := by rw [hnb, one_mul]
    rw [e] at key
    linarith [key, mul_comm (∑ c, b c ^ 2) (∑ z, (∑ c, a c * H c z) ^ 2)]

end GwExponent.Algebra

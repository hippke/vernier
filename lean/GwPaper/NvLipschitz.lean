-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: midpoint rule with certified error for Lipschitz integrands

If `|f x - f y| ≤ L |x - y|` on `[a, b]`, the midpoint sum with `M` cells approximates `∫_a^b f` within
`L (b - a)² / (4M)`.

Proof plan.
* `f` is continuous on `[a, b]` (Lipschitz: `Metric.continuousOn_iff` with `δ = ε/(L+1)`, or
  `LipschitzOnWith.continuousOn` after building `LipschitzOnWith (Real.toNNReal L)`), hence interval
  integrable on every sub-interval (`ContinuousOn.intervalIntegrable`).
* Split `∫_a^b = Σ_{k<M} ∫_{x_k}^{x_{k+1}}`, `x_k = a + k h` (`intervalIntegral.sum_integral_adjacent_intervals`).
* One cell: `∫_{x_k}^{x_{k+1}} f - h f(m_k) = ∫_{x_k}^{x_{k+1}} (f x - f m_k)` (`intervalIntegral.integral_sub`,
  `intervalIntegral.integral_const`), and
  `|∫ (f x - f m_k)| ≤ ∫ L |x - m_k| = L h²/4` (`intervalIntegral.abs_integral_le_integral_abs`,
  `intervalIntegral.integral_mono_on`, and `∫_{m-h/2}^{m+h/2} |x - m| dx = h²/4`, computed on the two halves with
  `integral_id`/`integral_comp_sub_right`).
* Sum over cells with the triangle inequality (`Finset.abs_sum_le_sum_abs`): `M · L h²/4 = L (b-a)²/(4M)`.
-/

open MeasureTheory Set Finset

namespace GwPaper.Nv

private theorem nvlip_abs_integral (m d : ℝ) (hd : 0 ≤ d) :
    ∫ x in (m - d)..(m + d), |x - m| = d ^ 2 := by
  have h1 : ∫ x in (m - d)..m, |x - m| = d ^ 2 / 2 := by
    have : ∫ x in (m - d)..m, |x - m| = ∫ x in (m - d)..m, (m - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    rw [this, intervalIntegral.integral_sub (by simp) (by simp)]
    simp [integral_id]; ring
  have h2 : ∫ x in m..(m + d), |x - m| = d ^ 2 / 2 := by
    have : ∫ x in m..(m + d), |x - m| = ∫ x in m..(m + d), (x - m) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [this, intervalIntegral.integral_sub (by simp) (by simp)]
    simp [integral_id]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [h1, h2]; ring

private theorem nvlip_cell {f : ℝ → ℝ} {L c h : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hint : IntervalIntegrable f volume c (c + h))
    (hlip : ∀ x ∈ Icc c (c + h), |f x - f (c + h / 2)| ≤ L * |x - (c + h / 2)|) :
    |(∫ x in c..(c + h), f x) - h * f (c + h / 2)| ≤ L * h ^ 2 / 4 := by
  set m := c + h / 2 with hm
  have hc : c = m - h / 2 := by rw [hm]; ring
  have hc' : c + h = m + h / 2 := by rw [hm]; ring
  have hle : c ≤ c + h := by linarith
  have e1 : (∫ x in c..(c + h), f x) - h * f m = ∫ x in c..(c + h), (f x - f m) := by
    rw [intervalIntegral.integral_sub hint (by simp)]
    simp
  rw [e1]
  have hint2 : IntervalIntegrable (fun x => f x - f m) volume c (c + h) := hint.sub (by simp)
  have hint3 : IntervalIntegrable (fun x => L * |x - m|) volume c (c + h) := by
    apply Continuous.intervalIntegrable; fun_prop
  calc |∫ x in c..(c + h), (f x - f m)|
      ≤ ∫ x in c..(c + h), |f x - f m| := intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ x in c..(c + h), L * |x - m| := by
        apply intervalIntegral.integral_mono_on hle hint2.abs hint3
        intro x hx; exact hlip x hx
    _ = L * (h / 2) ^ 2 * 1 + 0 := by
        rw [intervalIntegral.integral_const_mul, hc', hc]
        rw [show m - h / 2 = m - (h/2) from rfl]
        have := nvlip_abs_integral m (h / 2) (by linarith)
        rw [this]; ring
    _ = L * h ^ 2 / 4 := by ring

theorem abs_integral_sub_midpoint_le {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - (b - a) / M * ∑ k ∈ range M, f (a + (k + 1 / 2) * ((b - a) / M))| ≤
      L * (b - a) ^ 2 / (4 * M) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hL0 : 0 ≤ L := by
    have := hL a (by simp [hab]) b (by simp [hab])
    have h2 : 0 < |a - b| := abs_pos.mpr (by linarith)
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg (f a - f b)]
  have hcont : ContinuousOn f (Icc a b) := by
    have : LipschitzOnWith L.toNNReal f (Icc a b) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa [Real.dist_eq, Real.coe_toNNReal _ hL0] using hL x hx y hy
    exact this.continuousOn
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set h := (b - a) / M with hh
  have hh0 : 0 ≤ h := by positivity
  have hMh : (M : ℝ) * h = b - a := by rw [hh]; field_simp
  have hsub : ∀ k : ℕ, k ≤ M → a + k * h ∈ Icc a b := by
    intro k hk
    constructor
    · have : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    · have : (k : ℝ) ≤ M := by exact_mod_cast hk
      nlinarith
  have hii : ∀ k ∈ range M, IntervalIntegrable f volume (a + k * h) (a + (k + 1 : ℕ) * h) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply ContinuousOn.intervalIntegrable
    have h1 := hsub k hk'.le
    have h2 := hsub (k + 1) hk'
    rw [Set.uIcc_of_le (by push_cast; nlinarith)]
    exact hcont.mono (Set.Icc_subset_Icc h1.1 h2.2)
  have hsplit : ∫ x in a..b, f x = ∑ k ∈ range M, ∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k : ℕ => a + k * h) (n := M) (fun k hk => hii k (Finset.mem_range.2 hk))
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    rw [this]
    congr 1
    rw [hMh]; ring
  have hcell : ∀ k ∈ range M,
      |(∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x) - h * f (a + (k + 1 / 2) * h)| ≤ L * h ^ 2 / 4 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have e : a + (k + 1 : ℕ) * h = a + k * h + h := by push_cast; ring
    have e2 : a + (k + 1 / 2) * h = a + k * h + h / 2 := by ring
    have hi := hii k hk
    rw [e] at hi
    rw [e, e2]
    apply nvlip_cell hh0 hL0 hi
    intro x hx
    have hxs : x ∈ Icc a b := by
      have h1 := hsub k hk'.le
      have h2 := hsub (k + 1) hk'
      push_cast at h2
      exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h2.2]⟩
    have hms : a + k * h + h / 2 ∈ Icc a b := by
      have h1 := hsub k hk'.le
      have h2 := hsub (k + 1) hk'
      push_cast at h2
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
    exact hL x hxs _ hms
  rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ range M, ((∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x) - h * f (a + (k + 1 / 2) * h))|
      ≤ ∑ k ∈ range M, |(∫ x in (a + k * h)..(a + (k + 1 : ℕ) * h), f x) - h * f (a + (k + 1 / 2) * h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range M, L * h ^ 2 / 4 := Finset.sum_le_sum hcell
    _ = L * (b - a) ^ 2 / (4 * M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]
        field_simp

end GwPaper.Nv

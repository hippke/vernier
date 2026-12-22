-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# Pinsker's inequality for finite distributions

`(p(A) - q(A))² ≤ KL(p ‖ q)/2`. Route: data processing to the two-point partition `{A, Aᶜ}`
(log-sum inequality, `Real.add_pow_le_pow_mul_pow_of_add_eq_one`-style convexity or
`ConvexOn.map_sum_le` for `x log x`), then the binary Pinsker inequality
`a log(a/b) + (1-a) log((1-a)/(1-b)) ≥ 2(a-b)²` (differentiate in `b`). Alternatively transfer
TauCeti's measure-theoretic `two_mul_sq_measureReal_sub_le_klDiv`
(`TauCeti/InformationTheory/KullbackLeibler/Pinsker.lean`) through `klDiv_eq_ofReal_sum_log_singleton`
(`.../KullbackLeibler/Finite.lean`) on the counting-type measure space.
-/

open Finset

namespace GwExponent.Streaming

/-- Tangent-line bound for one term: `p log r + p - r q ≤ p log (p/q)` for `r > 0`. -/
private lemma term_ge (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0)
    (hr : 0 < r) : p * Real.log r + p - r * q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    have : 0 ≤ r * q := by positivity
    simp only [zero_mul, zero_add]
    linarith
  · have hq' : 0 < q := by
      rcases hq.eq_or_lt with h0 | h0
      · exact absurd (hpq h0.symm) h.ne'
      · exact h0
    have hy : 0 < r * q / p := by positivity
    have hlog : Real.log (p / q) = Real.log r - Real.log (r * q / p) := by
      rw [← Real.log_div hr.ne' hy.ne']
      congr 1
      field_simp
    have hy1 : Real.log (r * q / p) ≤ r * q / p - 1 := Real.log_le_sub_one_of_pos hy
    have hpy : p * (r * q / p) = r * q := by field_simp
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_left hy1 h.le]

/-- Log-sum inequality on a finite set `S` of positive `q`-mass. -/
private lemma logsum_ge {α : Type*} [Fintype α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0) (S : Finset α)
    (hQ : 0 < ∑ a ∈ S, q a) :
    (∑ a ∈ S, p a) * Real.log ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) ≤
      ∑ a ∈ S, p a * Real.log (p a / q a) := by
  have hP0 : 0 ≤ ∑ a ∈ S, p a := Finset.sum_nonneg fun a _ => hp a
  rcases hP0.eq_or_lt with hP | hP
  · have hz : ∀ a ∈ S, p a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 hP.symm
    rw [← hP, zero_mul]
    exact Finset.sum_nonneg fun a ha => by rw [hz a ha, zero_mul]
  · have hr : 0 < (∑ a ∈ S, p a) / (∑ a ∈ S, q a) := div_pos hP hQ
    have key := Finset.sum_le_sum fun a (_ : a ∈ S) =>
      term_ge (p a) (q a) ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) (hp a) (hq a) (hpq a) hr
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at key
    have hrQ : (∑ a ∈ S, p a) / (∑ a ∈ S, q a) * (∑ a ∈ S, q a) = ∑ a ∈ S, p a :=
      div_mul_cancel₀ _ hQ.ne'
    linarith

/-- If the `q`-mass of `S` vanishes, so does its `p`-mass. -/
private lemma sum_p_eq_zero_of_sum_q_eq_zero {α : Type*} [Fintype α] (p q : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0) (S : Finset α)
    (h : ∑ a ∈ S, q a = 0) : ∑ a ∈ S, p a = 0 := by
  have hz : ∀ a ∈ S, q a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hq a).1 h
  exact Finset.sum_eq_zero fun a ha => hpq a (hz a ha)

/-- Binary Pinsker at `a = 0`: `2 b² ≤ -log (1 - b)`. -/
private lemma binary_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ -Real.log (1 - b) := by
  let H : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
  have hd : ∀ x, x < 1 → HasDerivAt H (1 / (1 - x) - 4 * x) x := by
    intro x hx
    have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
    have h2 := h1.log hx1
    have h3 := (h2.neg).sub (((hasDerivAt_id' x).pow 2).const_mul 2)
    exact h3.congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn H (Set.Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    · intro x hx
      exact (hd x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 (by linarith [hx.2])).ne'
      rw [(hd x (by linarith [hx.2])).deriv]
      have e : 1 / (1 - x) - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (sq_nonneg _) (sub_pos.2 (by linarith [hx.2])).le
  have h0 : H 0 ≤ H b := hmono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  have e0 : H 0 = 0 := by simp [H]
  have eb : H b = -Real.log (1 - b) - 2 * b ^ 2 := rfl
  linarith

/-- Binary Pinsker for `0 < a ≤ b < 1`, by monotonicity of the gap in `b`. -/
private lemma binary_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha1 : a < 1 := lt_of_le_of_lt hab hb1
  have h1a : (1 : ℝ) - a ≠ 0 := (sub_pos.2 ha1).ne'
  let G : ℝ → ℝ := fun x => a * (Real.log a - Real.log x) +
    (1 - a) * (Real.log (1 - a) - Real.log (1 - x)) - 2 * (a - x) ^ 2
  have hd : ∀ x, 0 < x → x < 1 →
      HasDerivAt G (-a / x + (1 - a) / (1 - x) + 4 * (a - x)) x := by
    intro x hx0 hx1'
    have hx0' : x ≠ 0 := hx0.ne'
    have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx1').ne'
    have hlx : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0'
    have hl1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log hx1
    have e1 := (hlx.const_sub (Real.log a)).const_mul a
    have e2 := (hl1.const_sub (Real.log (1 - a))).const_mul (1 - a)
    have e3 := (((hasDerivAt_id' x).const_sub a).pow 2).const_mul 2
    have h := (e1.add e2).sub e3
    exact h.congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn G (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      exact (hd x (lt_of_lt_of_le ha hx.1) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1' : x < 1 := by linarith [hx.2]
      have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx1').ne'
      rw [(hd x hx0 hx1').deriv]
      have e : -a / x + (1 - a) / (1 - x) + 4 * (a - x) =
          (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp
        ring
      rw [e]
      apply div_nonneg
      · exact mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
      · exact (mul_pos hx0 (sub_pos.2 hx1')).le
  have h := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hGa : G a = 0 := by simp only [G]; ring
  have hGb : G b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
      2 * (a - b) ^ 2 := by
    simp only [G]
    rw [Real.log_div ha.ne' hb.ne', Real.log_div h1a (sub_pos.2 hb1).ne']
  linarith

/-- Binary Pinsker for `0 ≤ a ≤ b < 1`, `0 < b`. -/
private lemma binary_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases ha0.eq_or_lt with h | h
  · rw [← h]
    have e : (1 - 0 : ℝ) * Real.log ((1 - 0) / (1 - b)) = -Real.log (1 - b) := by
      rw [sub_zero, one_mul, one_div, Real.log_inv]
    simp only [zero_mul, zero_add]
    rw [e]
    have e2 : (0 - b : ℝ) ^ 2 = b ^ 2 := by ring
    rw [e2]
    exact binary_zero hb0.le hb1
  · exact binary_pos h hab hb1

/-- Binary Pinsker inequality on `[0,1] × (0,1)`. -/
private lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases le_total a b with hab | hab
  · exact binary_le ha0 hab hb0 hb1
  · have h := binary_le (a := 1 - a) (b := 1 - b) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [show (1 : ℝ) - (1 - a) = a by ring, show (1 : ℝ) - (1 - b) = b by ring] at h
    have e2 : ((1 - a) - (1 - b)) ^ 2 = (a - b) ^ 2 := by ring
    rw [e2] at h
    linarith

theorem pinsker_fin {α : Type*} [Fintype α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0) (hp1 : ∑ a, p a = 1)
    (hq1 : ∑ a, q a = 1) (A : Finset α) :
    (∑ a ∈ A, p a - ∑ a ∈ A, q a) ^ 2 ≤ klFin p q / 2 := by
  classical
  have hK : klFin p q = ∑ a ∈ A, p a * Real.log (p a / q a) +
      ∑ a ∈ Aᶜ, p a * Real.log (p a / q a) := by
    unfold klFin
    rw [Finset.sum_add_sum_compl]
  have hK0 : 0 ≤ klFin p q := by
    have h := logsum_ge p q hp hq hpq Finset.univ (by rw [hq1]; norm_num)
    rw [hp1, hq1] at h
    unfold klFin
    simpa using h
  have hPc : ∑ a ∈ Aᶜ, p a = 1 - ∑ a ∈ A, p a := by
    have := Finset.sum_add_sum_compl A p
    linarith
  have hQc : ∑ a ∈ Aᶜ, q a = 1 - ∑ a ∈ A, q a := by
    have := Finset.sum_add_sum_compl A q
    linarith
  have hP0 : 0 ≤ ∑ a ∈ A, p a := Finset.sum_nonneg fun a _ => hp a
  have hQ0 : 0 ≤ ∑ a ∈ A, q a := Finset.sum_nonneg fun a _ => hq a
  have hPc0 : 0 ≤ ∑ a ∈ Aᶜ, p a := Finset.sum_nonneg fun a _ => hp a
  have hQc0 : 0 ≤ ∑ a ∈ Aᶜ, q a := Finset.sum_nonneg fun a _ => hq a
  rcases hQ0.eq_or_lt with hQ | hQ
  · -- the `q`-mass of `A` vanishes, hence so does the `p`-mass
    have hP : ∑ a ∈ A, p a = 0 :=
      sum_p_eq_zero_of_sum_q_eq_zero p q hq hpq A hQ.symm
    have h0 : ∑ a ∈ A, p a - ∑ a ∈ A, q a = 0 := by linarith
    rw [h0]
    nlinarith [hK0]
  · rcases hQc0.eq_or_lt with hQc' | hQcpos
    · -- the `q`-mass of `Aᶜ` vanishes, so the `p`-mass of `A` is one
      have hPc' : ∑ a ∈ Aᶜ, p a = 0 :=
        sum_p_eq_zero_of_sum_q_eq_zero p q hq hpq Aᶜ hQc'.symm
      have h0 : ∑ a ∈ A, p a - ∑ a ∈ A, q a = 0 := by linarith
      rw [h0]
      nlinarith [hK0]
    · have hQlt : ∑ a ∈ A, q a < 1 := by linarith
      have h1 := logsum_ge p q hp hq hpq A hQ
      have h2 := logsum_ge p q hp hq hpq Aᶜ hQcpos
      rw [hPc, hQc] at h2
      have hb := binary_pinsker hP0 (by linarith) hQ hQlt
      rw [hK]
      linarith

end GwExponent.Streaming

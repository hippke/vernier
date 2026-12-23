-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Selection lemmas (package `GaussSelect`, GE Lemma 5.1 (a), (b); L6)

Source: GE.md Lemma 5.1. (c) (Hölder on an event) and (d) (Gaussian hypercontractivity) are not finite and are not
formalised here (they are used only in GE sect. 5, outside this part's scope).

Proof plan.
* `sel_a`: case `r = 1`: `p^0 = 1` (`Real.rpow_zero`), sum `= M = M^1`. Case `r > 1`: Hölder
  `Real.inner_le_Lp_mul_Lq` on `univ` with `f = p^(1-1/r)`, `g = 1`, exponents `r/(r-1)` and `r`
  (`Real.HolderConjugate`), `(∑ p)^(1-1/r) ≤ 1` (`Real.rpow_le_one`), `∑ 1 = M`. Alternatively Jensen for the
  concave `x ↦ x^(1-1/r)` (`concaveOn_rpow`).
* `sel_b`: case `p ≤ 2q`: `p^(1-1/r) ≤ (2q)^(1-1/r) = 2^(1-1/r) q^(1-1/r) ≤ 2 q^(1-1/r)` (`Real.rpow_le_rpow`,
  `Real.mul_rpow`, `Real.rpow_le_self_of_one_le`-type bound `2^(1-1/r) ≤ 2`), and `min ≤` the second argument.
  Case `2q < p`: `min ≤ p < 2(p - q)`, and the first summand is `≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

/-- Case `r = 1` of GE Lemma 5.1 (a): the exponent is `0`, so every summand is `1`. -/
private lemma sel_a_one {M : ℕ} (p : Fin M → ℝ) :
    ∑ i, p i ^ (1 - 1 / (1 : ℝ)) ≤ (M : ℝ) ^ (1 / (1 : ℝ)) := by
  simp [Real.rpow_zero, Real.rpow_one]

/-- Case `r > 1` of GE Lemma 5.1 (a): Hölder with the exponents `P = r/(r-1)` and `r` applied to
`p^(1-1/r) · 1`. Since `(1-1/r) P = 1`, the first factor is `(∑ p)^(1/P) ≤ 1`, and the second is `M^(1/r)`. -/
private lemma sel_a_gt {M : ℕ} (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) {r : ℝ}
    (hr : 1 < r) :
    ∑ i, p i ^ (1 - 1 / r) ≤ (M : ℝ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hPQ : (r / (r - 1)).HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hr1]; linarith
    · field_simp
      ring
  have hinv : 1 / (r / (r - 1)) = 1 - 1 / r := by
    field_simp
  have hmul : (1 - 1 / r) * (r / (r - 1)) = 1 := by
    field_simp
  have hnn : ∀ i ∈ (univ : Finset (Fin M)), 0 ≤ p i ^ (1 - 1 / r) := fun i _ =>
    Real.rpow_nonneg (hp i) _
  have hnn1 : ∀ i ∈ (univ : Finset (Fin M)), (0 : ℝ) ≤ 1 := fun i _ => zero_le_one
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (Fin M)) hPQ hnn hnn1
  have hfpow : ∑ i, (p i ^ (1 - 1 / r)) ^ (r / (r - 1)) = ∑ i, p i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hp i), hmul, Real.rpow_one]
  have hgpow : ∑ i : Fin M, (1 : ℝ) ^ r = (M : ℝ) := by
    simp
  have hsum0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  have h1r : 0 ≤ 1 / r := by positivity
  have h1le : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
  have hexp0 : 0 ≤ 1 / (r / (r - 1)) := by rw [hinv]; linarith
  have hA : (∑ i, p i) ^ (1 / (r / (r - 1))) ≤ 1 := Real.rpow_le_one hsum0 hs hexp0
  have hB0 : 0 ≤ (M : ℝ) ^ (1 / r) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  simp only [mul_one] at hholder
  rw [hfpow, hgpow] at hholder
  calc ∑ i, p i ^ (1 - 1 / r) ≤ (∑ i, p i) ^ (1 / (r / (r - 1))) * (M : ℝ) ^ (1 / r) := hholder
    _ ≤ 1 * (M : ℝ) ^ (1 / r) := mul_le_mul_of_nonneg_right hA hB0
    _ = (M : ℝ) ^ (1 / r) := one_mul _

/-- GE Lemma 5.1 (a). -/
theorem sel_a {M : ℕ} (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i, p i ^ (1 - 1 / r) ≤ (M : ℝ) ^ (1 / r) := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h
    exact sel_a_one p
  · exact sel_a_gt p hp hs h

/-- GE Lemma 5.1 (b). -/
theorem sel_b {p q a r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 ≤ a)
    (hr : 1 ≤ r) :
    min p (p ^ (1 - 1 / r) * a) ≤ 2 * q ^ (1 - 1 / r) * a + 2 * max (p - q) 0 := by
  have hs0 : 0 ≤ 1 - 1 / r := by
    have : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
    linarith
  have hqa : 0 ≤ q ^ (1 - 1 / r) * a := mul_nonneg (Real.rpow_nonneg hq0 _) ha
  have hmax : 0 ≤ 2 * max (p - q) 0 := by positivity
  rcases le_total p (2 * q) with h | h
  · -- `p ≤ 2q`: the first argument of `min` is bounded by the second one, via `(2q)^s ≤ 2 q^s`.
    have hpow : p ^ (1 - 1 / r) ≤ 2 * q ^ (1 - 1 / r) := by
      have h1 : p ^ (1 - 1 / r) ≤ (2 * q) ^ (1 - 1 / r) := Real.rpow_le_rpow hp0 h hs0
      rw [Real.mul_rpow (by norm_num) hq0] at h1
      have h2 : (2 : ℝ) ^ (1 - 1 / r) ≤ 2 := by
        have h1r : 0 ≤ 1 / r := by positivity
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show 1 - 1 / r ≤ 1 by linarith)
        simpa using this
      have h3 : 0 ≤ q ^ (1 - 1 / r) := Real.rpow_nonneg hq0 _
      calc p ^ (1 - 1 / r) ≤ 2 ^ (1 - 1 / r) * q ^ (1 - 1 / r) := h1
        _ ≤ 2 * q ^ (1 - 1 / r) := mul_le_mul_of_nonneg_right h2 h3
    have hX : p ^ (1 - 1 / r) * a ≤ 2 * q ^ (1 - 1 / r) * a :=
      mul_le_mul_of_nonneg_right hpow ha
    have : min p (p ^ (1 - 1 / r) * a) ≤ p ^ (1 - 1 / r) * a := min_le_right _ _
    linarith [hmax]
  · -- `2q ≤ p`: then `p ≤ 2 (p - q)`, and the first summand is nonnegative.
    have hmaxeq : max (p - q) 0 = p - q := max_eq_left (by linarith)
    have hmin : min p (p ^ (1 - 1 / r) * a) ≤ p := min_le_left _ _
    rw [hmaxeq] at hmax ⊢
    linarith

end GwExponent.Algebra

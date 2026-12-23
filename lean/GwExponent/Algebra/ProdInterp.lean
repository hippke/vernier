-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# FACTORS Lemma 2.1 (d), interpolation step (package `ProdInterp`)

For every integer `k ≥ 1` and real `u` on a finite uniform label space:
  `(E|u|)^{2k-1} ≤ (E |u|^{1/k})^k · (E u²)^{k-1}`.
Source: FACTORS.md sect. 2, proof of Lemma 2.1 (d): `|u| = |u|^x |u|^{1-x}` with `x = 1/(2k-1)`, Hoelder with
exponents `P = (2k-1)/k`, `P' = (2k-1)/(k-1)`; `x P = 1/k`, `(1-x) P' = 2`. Checked numerically
(`prod_numerics/test_prod.py`, 3000 random cases, k ≤ 5).

Proof plan.
1. `k = 1`: the claim is `E|u| ≤ (E |u|^1)^1 · 1` (`Real.rpow_one`). Assume `k ≥ 2` below; `Θ = ∅` gives
   `0 ≤ 0 · …` (both sides are `0` or the left side is `0^{2k-1} = 0`).
2. Hoelder (`Real.inner_le_Lp_mul_Lq_of_nonneg` with `Real.HolderConjugate P P'`, `f θ = |u θ|^{1/(2k-1)}`,
   `g θ = |u θ|^{(2k-2)/(2k-1)}`, `f g = |u|` by `← Real.rpow_add'`):
   `∑ |u| ≤ (∑ |u|^{1/k})^{k/(2k-1)} (∑ u²)^{(k-1)/(2k-1)}` (`f^P = |u|^{1/k}`, `g^{P'} = |u|^2 = u²`
   via `Real.rpow_natCast`, `sq_abs`). Divide by `|Θ|` (the exponents sum to `1`, so the `|Θ|` factors match:
   `|Θ|^{k/(2k-1)} |Θ|^{(k-1)/(2k-1)} = |Θ|`).
3. Raise both sides (nonnegative) to the natural power `2k-1` (`pow_le_pow_left₀`, `← Real.rpow_natCast`,
   `← Real.rpow_mul`, `Real.mul_rpow`).
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ]

/-- Finite-sum Hölder step for `k ≥ 2`, with conjugate exponents `P = (2k-1)/k` and `P' = (2k-1)/(k-1)`:
`∑ a ≤ (∑ a^{1/k})^{k/(2k-1)} (∑ a^2)^{(k-1)/(2k-1)}` for nonnegative `a`. -/
private lemma holder_sum {k : ℕ} (hk : 2 ≤ k) (a : Θ → ℝ) (ha : ∀ θ, 0 ≤ a θ) :
    ∑ θ, a θ ≤ (∑ θ, a θ ^ (1 / (k : ℝ))) ^ ((k : ℝ) / (2 * k - 1)) *
      (∑ θ, a θ ^ (2 : ℝ)) ^ (((k : ℝ) - 1) / (2 * k - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0 : ℝ) < 2 * k - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hconj : Real.HolderConjugate ((2 * k - 1) / k) ((2 * k - 1) / (k - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hk0]; linarith
    · rw [inv_div, inv_div, ← add_div, div_eq_one_iff_eq ht.ne']
      ring
  have hf : ∀ θ ∈ (univ : Finset Θ), 0 ≤ a θ ^ (1 / (2 * (k : ℝ) - 1)) :=
    fun θ _ => Real.rpow_nonneg (ha θ) _
  have hg : ∀ θ ∈ (univ : Finset Θ), 0 ≤ a θ ^ (2 * ((k : ℝ) - 1) / (2 * k - 1)) :=
    fun θ _ => Real.rpow_nonneg (ha θ) _
  have key := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun θ => a θ ^ (1 / (2 * (k : ℝ) - 1)))
    (g := fun θ => a θ ^ (2 * ((k : ℝ) - 1) / (2 * k - 1))) univ hconj hf hg
  have h1 : ∀ θ, (a θ ^ (1 / (2 * (k : ℝ) - 1))) ^ ((2 * (k : ℝ) - 1) / k) = a θ ^ (1 / (k : ℝ)) := by
    intro θ
    rw [← Real.rpow_mul (ha θ)]
    congr 1
    field_simp
  have h2 : ∀ θ, (a θ ^ (2 * ((k : ℝ) - 1) / (2 * k - 1))) ^ ((2 * (k : ℝ) - 1) / (k - 1)) =
      a θ ^ (2 : ℝ) := by
    intro θ
    rw [← Real.rpow_mul (ha θ)]
    congr 1
    field_simp
  have h3 : ∀ θ, a θ ^ (1 / (2 * (k : ℝ) - 1)) * a θ ^ (2 * ((k : ℝ) - 1) / (2 * k - 1)) = a θ := by
    intro θ
    have hsum : 1 / (2 * (k : ℝ) - 1) + 2 * ((k : ℝ) - 1) / (2 * k - 1) = 1 := by
      rw [← add_div, div_eq_one_iff_eq ht.ne']
      ring
    rw [← Real.rpow_add' (ha θ) (by rw [hsum]; exact one_ne_zero), hsum, Real.rpow_one]
  simp only [h1, h2, h3, one_div_div] at key
  exact key

/-- Raising the Hölder bound to the power `2k-1`, in natural-power form:
`(∑ |u|)^{2k-1} ≤ (∑ |u|^{1/k})^k (∑ u²)^{k-1}` for `k ≥ 2`. -/
private lemma pow_holder_sum {k : ℕ} (hk : 2 ≤ k) (u : Θ → ℝ) :
    (∑ θ, |u θ|) ^ (2 * k - 1) ≤ (∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ k * (∑ θ, u θ ^ 2) ^ (k - 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0 : ℝ) < 2 * k - 1 := by linarith
  have hS : ∑ θ, |u θ| ≤ (∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ ((k : ℝ) / (2 * k - 1)) *
      (∑ θ, u θ ^ 2) ^ (((k : ℝ) - 1) / (2 * k - 1)) := by
    have := holder_sum hk (fun θ => |u θ|) (fun θ => abs_nonneg _)
    simpa only [Real.rpow_two, sq_abs] using this
  have hS0 : 0 ≤ ∑ θ, |u θ| := Finset.sum_nonneg fun θ _ => abs_nonneg _
  have hX0 : 0 ≤ ∑ θ, |u θ| ^ (1 / (k : ℝ)) :=
    Finset.sum_nonneg fun θ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hY0 : 0 ≤ ∑ θ, u θ ^ 2 := Finset.sum_nonneg fun θ _ => sq_nonneg _
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hYk : (∑ θ, u θ ^ 2) ^ ((k : ℝ) - 1) = (∑ θ, u θ ^ 2) ^ (k - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  calc (∑ θ, |u θ|) ^ (2 * k - 1)
      = (∑ θ, |u θ|) ^ (2 * (k : ℝ) - 1) := by
        rw [← hcast, Real.rpow_natCast]
    _ ≤ ((∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ ((k : ℝ) / (2 * k - 1)) *
          (∑ θ, u θ ^ 2) ^ (((k : ℝ) - 1) / (2 * k - 1))) ^ (2 * (k : ℝ) - 1) :=
        Real.rpow_le_rpow hS0 hS ht.le
    _ = ((∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ ((k : ℝ) / (2 * k - 1))) ^ (2 * (k : ℝ) - 1) *
          ((∑ θ, u θ ^ 2) ^ (((k : ℝ) - 1) / (2 * k - 1))) ^ (2 * (k : ℝ) - 1) :=
        Real.mul_rpow (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hY0 _)
    _ = (∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ (k : ℝ) * (∑ θ, u θ ^ 2) ^ ((k : ℝ) - 1) := by
        rw [← Real.rpow_mul hX0, ← Real.rpow_mul hY0, div_mul_cancel₀ _ ht.ne',
          div_mul_cancel₀ _ ht.ne']
    _ = (∑ θ, |u θ| ^ (1 / (k : ℝ))) ^ k * (∑ θ, u θ ^ 2) ^ (k - 1) := by
        rw [Real.rpow_natCast, hYk]

/-- **FACTORS Lemma 2.1 (d), interpolation step.** -/
theorem interp_holder {k : ℕ} (hk : 1 ≤ k) (u : Θ → ℝ) :
    eθ (fun θ => |u θ|) ^ (2 * k - 1) ≤
      qMass (1 / (k : ℝ)) u ^ k * eθ (fun θ => u θ ^ 2) ^ (k - 1) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp [qMass]
  · simp only [qMass, eθ]
    rcases eq_or_ne (Fintype.card Θ) 0 with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, div_zero, div_zero,
        zero_pow (by omega : 2 * k - 1 ≠ 0), zero_pow (by omega : k ≠ 0),
        zero_pow (by omega : k - 1 ≠ 0)]
      simp
    · have hNpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hpow := pow_holder_sum hk2 u
      rw [div_pow, div_pow, div_pow, div_mul_div_comm,
        div_le_div_iff₀ (pow_pos hNpos _) (by positivity)]
      have hNp : (Fintype.card Θ : ℝ) ^ k * (Fintype.card Θ : ℝ) ^ (k - 1) =
          (Fintype.card Θ : ℝ) ^ (2 * k - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hNp]
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hNpos.le _)

end GwExponent.Algebra

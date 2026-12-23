-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# A spread detector needs a large exceptional set (package `SpineSpread`, MLS Thm 4.3 proof, last paragraph)

If `f` is `(c, K)`-spread with `σ > 0`, `c, K > 0`, and the shift is small off a label set `E` in mean,
`E_θ[1_{E^c} |u(θ)|] ≤ 3cσ/8`, then `P(E) > 1/(4K)`.

Proof plan. By contradiction, `4 K P(E) ≤ 1`. Cauchy-Schwarz over `Θ` (`Finset.sum_mul_sq_le_sq_mul_sq` or
`inner_mul_le_norm_mul_norm` on `Θ → ℝ`): `E[1_E |u|] ≤ √(P(E)) √(E u²) ≤ √(P(E) K) Δ ≤ Δ/2` (spread: `E u² ≤ K Δ²`,
`Δ ≥ cσ > 0`). Then `Δ = E u ≤ E|u| = E[1_E|u|] + E[1_{E^c}|u|] ≤ Δ/2 + 3cσ/8`, so `Δ ≤ 3cσ/4 < cσ ≤ Δ`.
If `card Θ = 0`, `gap = 0` contradicts `cσ ≤ gap` with `c σ > 0`. (`eθ`, `gap`, `shift`, `Real.sqrt_le_sqrt`.)
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem spread_mass_lower (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hσ : 0 < nullVar f) (hs : IsSpread μ f c K) (E : Finset Θ)
    (hoff : eθ (fun θ => if θ ∈ E then 0 else |shift μ f θ|) ≤ 3 * c * Real.sqrt (nullVar f) / 8) :
    1 < 4 * K * ((E.card : ℝ) / Fintype.card Θ) := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hgap, hsq⟩ := hs
  have hσpos : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hcσ : 0 < c * Real.sqrt (nullVar f) := mul_pos hc hσpos
  have hΔpos : 0 < gap μ f := lt_of_lt_of_le hcσ hgap
  have hN : (0 : ℝ) < Fintype.card Θ := by
    by_contra h0
    have h0' : (Fintype.card Θ : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    have : gap μ f = 0 := by
      unfold gap eθ
      rw [h0', div_zero]
    linarith
  -- the three sums, in terms of the mean shift `Δ = gap μ f` and the cardinality `N`
  have hSN : ∑ θ, shift μ f θ = (Fintype.card Θ : ℝ) * gap μ f := by
    unfold gap eθ
    field_simp
  have hQ : ∑ θ, shift μ f θ ^ 2 ≤ K * gap μ f ^ 2 * (Fintype.card Θ : ℝ) := by
    unfold eθ at hsq
    rw [div_le_iff₀ hN] at hsq
    exact hsq
  have hG : ∑ θ, (if θ ∈ E then 0 else |shift μ f θ|)
      ≤ 3 * c * Real.sqrt (nullVar f) / 8 * (Fintype.card Θ : ℝ) := by
    unfold eθ at hoff
    rwa [div_le_iff₀ hN] at hoff
  -- pointwise `shift ≤ |shift| = (on E) + (off E)`
  have hSG : ∑ θ, shift μ f θ ≤
      ∑ θ, (if θ ∈ E then |shift μ f θ| else 0) + ∑ θ, (if θ ∈ E then 0 else |shift μ f θ|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro θ _
    split_ifs
    · simp [le_abs_self]
    · simp [le_abs_self]
  -- Cauchy-Schwarz on the label set E
  have hCS : (∑ θ, (if θ ∈ E then |shift μ f θ| else 0)) ^ 2
      ≤ (E.card : ℝ) * ∑ θ, shift μ f θ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Θ)
      (fun θ => if θ ∈ E then (1 : ℝ) else 0) (fun θ => if θ ∈ E then |shift μ f θ| else 0)
    have e1 : ∑ θ : Θ, (if θ ∈ E then (1 : ℝ) else 0) ^ 2 = E.card := by
      simp
    have e2 : ∑ θ : Θ, (if θ ∈ E then (1 : ℝ) else 0) * (if θ ∈ E then |shift μ f θ| else 0)
        = ∑ θ, (if θ ∈ E then |shift μ f θ| else 0) := by
      apply Finset.sum_congr rfl
      intro θ _
      split_ifs <;> simp
    have e3 : ∑ θ : Θ, (if θ ∈ E then |shift μ f θ| else 0) ^ 2 ≤ ∑ θ, shift μ f θ ^ 2 := by
      apply Finset.sum_le_sum
      intro θ _
      split_ifs <;> simp [sq_abs, sq_nonneg]
    rw [e1, e2] at h
    exact h.trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg _))
  set A := ∑ θ, (if θ ∈ E then |shift μ f θ| else 0) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun θ _ => by split_ifs <;> simp [abs_nonneg])
  -- from `4 K P(E) ≤ 1`: `4 K |E| ≤ N`
  have hE : 4 * K * (E.card : ℝ) ≤ Fintype.card Θ := by
    have h1 := mul_le_mul_of_nonneg_right hcon hN.le
    have e : 4 * K * ((E.card : ℝ) / Fintype.card Θ) * (Fintype.card Θ : ℝ)
        = 4 * K * (E.card : ℝ) := by
      field_simp
    linarith
  -- Cauchy-Schwarz bound: `4 A² ≤ (N Δ)²`
  have hA2 : 4 * A ^ 2 ≤ ((Fintype.card Θ : ℝ) * gap μ f) ^ 2 := by
    have h2 : A ^ 2 ≤ (E.card : ℝ) * (K * gap μ f ^ 2 * (Fintype.card Θ : ℝ)) :=
      hCS.trans (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _))
    have hpos : 0 ≤ gap μ f ^ 2 * (Fintype.card Θ : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hE hpos
    nlinarith
  -- so `2 A ≤ N Δ`
  have hA3 : 2 * A ≤ (Fintype.card Θ : ℝ) * gap μ f := by
    have hNΔ : 0 < (Fintype.card Θ : ℝ) * gap μ f := mul_pos hN hΔpos
    nlinarith
  -- conclude: N Δ ≤ A + G ≤ N Δ / 2 + 3 c σ N / 8, so Δ ≤ 3 c σ / 4 < c σ ≤ Δ
  have hfin : (c * Real.sqrt (nullVar f)) * (Fintype.card Θ : ℝ)
      ≤ gap μ f * (Fintype.card Θ : ℝ) := mul_le_mul_of_nonneg_right hgap hN.le
  have hcN : 0 < (c * Real.sqrt (nullVar f)) * (Fintype.card Θ : ℝ) := mul_pos hcσ hN
  nlinarith

end GwExponent.Algebra

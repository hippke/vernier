-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqCoord

/-!
# Part Xq: Thm CC (i) off the footprint, coordinate form (package `XqCoordFoot`)

Source: `CROSSCORR.md` Thm CC (i), Step 3. With `λ = Λ/ε`, `s⋆ = ε²/(HΛ)`:
if `∑ mᵢ² ≤ H`, `2ε ≤ H`, `0 < ε < Λ`, `e^{-Λ} ≤ p̂`, and the footprint condition fails
(`mᵢ² ≤ s⋆` on the big set and `φ ≤ ε`), then
  `P(η ≤ ∑ aᵢ (zᵢ + mᵢ)²) ≤ e^{5ε/2} p̂`.

Deviation from the note: the note assumes `p̂ ≤ e^{-ε}` and takes `Λ = ln(1/p̂)`; here `Λ` is any upper bound of
`ln(1/p̂)` with `Λ > ε` (the footprint is then defined with this `Λ`, which is what the search corollary needs).

Proof plan. `xq_coord_general` with `lam = Λ/ε > 1` (`one_lt_div`). On `xqBig`: `λ mᵢ² ≤ λ s⋆ = ε/H ≤ 1/2 < 1`
(`xqSStar`, `field_simp`). Exponent: each term `λ mᵢ⁴/(4(1 - λ mᵢ²)) ≤ λ mᵢ⁴/2 ≤ (λ s⋆/2) mᵢ²`
(`1 - λmᵢ² ≥ 1/2`, `mᵢ⁴ = mᵢ² mᵢ² ≤ s⋆ mᵢ²`), sum `≤ (ε/(2H)) ∑_{big} mᵢ² ≤ (ε/(2H)) H = ε/2`
(`Finset.sum_le_sum_of_subset_of_nonneg`, `H > 0` from `2ε ≤ H`). `e^{max φ 0} ≤ e^ε` (`φ ≤ ε`, `max_le`).
`p̂^{1 - 1/λ} ≤ e^ε p̂` by `xq_rpow_le`. Multiply (`mul_le_mul`, nonnegativity), `Real.exp_add`:
`e^ε · e^ε · e^{ε/2} = e^{5ε/2}`; `ENNReal.ofReal_le_ofReal`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ]

theorem xq_coord_bound (a m : κ → ℝ) {a0 t η ε H Λ : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ)
    (hp : Real.exp (-Λ) ≤ xqCProxy a a0 t η) (hm : ∑ i, m i ^ 2 ≤ H)
    (hfoot : ¬ xqCFoot a a0 t ε (xqSStar ε H Λ) m) :
    gNull κ {z | η ≤ ∑ i, a i * (z i + m i) ^ 2} ≤
      ENNReal.ofReal (Real.exp (5 * ε / 2) * xqCProxy a a0 t η) := by
  have hH : 0 < H := by linarith
  have hΛ : 0 < Λ := by linarith
  have hH' : H ≠ 0 := hH.ne'
  have hlam : 1 < Λ / ε := (one_lt_div hε).mpr hεΛ
  -- unpack the footprint negation: no big coordinate has `m_i² > s⋆`, and the tilt is at most `ε`
  obtain ⟨hbig, hφ⟩ : (∀ i ∈ xqBig a a0, m i ^ 2 ≤ xqSStar ε H Λ) ∧ xqPhi a a0 t m ≤ ε := by
    have h := hfoot
    unfold xqCFoot at h
    push_neg at h
    exact h
  have hs : Λ / ε * xqSStar ε H Λ = ε / H := by
    unfold xqSStar
    field_simp
  have hhalf : ε / H ≤ 1 / 2 := by
    rw [div_le_iff₀ hH]
    linarith
  -- `λ mᵢ² ≤ λ s⋆ = ε / H ≤ 1/2` on the big set
  have hlm : ∀ i ∈ xqBig a a0, Λ / ε * m i ^ 2 ≤ ε / H := by
    intro i hi
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (hbig i hi) (div_pos hΛ hε).le
  have hm1 : ∀ i ∈ xqBig a a0, Λ / ε * m i ^ 2 < 1 := fun i hi => by
    linarith [hlm i hi, hhalf]
  -- each big exponent term is at most `(ε / (2H)) mᵢ²`
  have hterm : ∀ i ∈ xqBig a a0,
      Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2)) ≤ ε / (2 * H) * m i ^ 2 := by
    intro i hi
    have hl : Λ / ε * m i ^ 2 ≤ ε / H := hlm i hi
    have hd : 2 ≤ 4 * (1 - Λ / ε * m i ^ 2) := by linarith [hhalf, hl]
    have hnum : 0 ≤ Λ / ε * m i ^ 4 := by positivity
    have h4 : m i ^ 4 = m i ^ 2 * m i ^ 2 := by ring
    have h5 := mul_le_mul_of_nonneg_right hl (sq_nonneg (m i))
    have h6 : ε / (2 * H) * m i ^ 2 = ε / H * m i ^ 2 / 2 := by
      field_simp
    calc Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2)) ≤ Λ / ε * m i ^ 4 / 2 :=
          div_le_div_of_nonneg_left hnum (by norm_num) hd
      _ = Λ / ε * m i ^ 2 * m i ^ 2 / 2 := by rw [h4]; ring
      _ ≤ ε / H * m i ^ 2 / 2 := by linarith
      _ = ε / (2 * H) * m i ^ 2 := h6.symm
  -- the exponent sum is at most `ε / 2`
  have hsum : ∑ i ∈ xqBig a a0, Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2)) ≤ ε / 2 := by
    calc ∑ i ∈ xqBig a a0, Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2))
        ≤ ∑ i ∈ xqBig a a0, ε / (2 * H) * m i ^ 2 := Finset.sum_le_sum hterm
      _ = ε / (2 * H) * ∑ i ∈ xqBig a a0, m i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ε / (2 * H) * H := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg (m i))).trans hm
      _ = ε / 2 := by field_simp
  -- the tilt factor: `e^{max φ 0} ≤ e^ε`
  have hc : Real.exp (max (xqPhi a a0 t m) 0) ≤ Real.exp ε :=
    Real.exp_le_exp.mpr (max_le hφ hε.le)
  have hgen := xq_coord_general (η := η) a m ha0 ht hta hlam hm1
  have hPpos : 0 < xqCProxy a a0 t η := lt_of_lt_of_le (Real.exp_pos _) hp
  have hrp := xq_rpow_le hε hεΛ hp
  have hE : Real.exp (∑ i ∈ xqBig a a0, Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2)))
      ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr hsum
  have hkey : Real.exp (max (xqPhi a a0 t m) 0) * xqCProxy a a0 t η ^ (1 - 1 / (Λ / ε)) *
      Real.exp (∑ i ∈ xqBig a a0, Λ / ε * m i ^ 4 / (4 * (1 - Λ / ε * m i ^ 2)))
      ≤ Real.exp (5 * ε / 2) * xqCProxy a a0 t η := by
    have e5 : Real.exp (5 * ε / 2) = Real.exp ε * Real.exp ε * Real.exp (ε / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e5]
    have h2 : 0 ≤ xqCProxy a a0 t η ^ (1 - 1 / (Λ / ε)) := Real.rpow_nonneg hPpos.le _
    have h3 : 0 ≤ Real.exp ε * (Real.exp ε * xqCProxy a a0 t η) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hPpos.le)
    calc _ ≤ Real.exp ε * (Real.exp ε * xqCProxy a a0 t η) * Real.exp (ε / 2) :=
          mul_le_mul (mul_le_mul hc hrp h2 (Real.exp_pos _).le) hE (Real.exp_pos _).le h3
      _ = _ := by ring
  exact hgen.trans (ENNReal.ofReal_le_ofReal hkey)

end GwExponent.Algebra

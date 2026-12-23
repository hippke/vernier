-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeShiftCS

/-!
# A detector must depend on many letters (package `XeEss`)

Statements (generic).
* `exists_shift_ge_gap`: if `0 < gap μ f` then some label has `gap μ f ≤ shift μ f θ` (and `Θ` is nonempty).
* `prod_one_add_sq_le_exp`: `∏_{i ∈ A} (1 + v_i²) ≤ exp(|A| M2)` when every `v_i² ≤ M2`.
* `log_one_add_sq_le_card`: if `f` depends only on `A`, `0 < nullVar f`, `c > 0`, `c √(nullVar f) ≤ gap μ f`
  (the first half of `IsSpread`) and every `μ_θ(i)² ≤ M2`, then `log(1 + c²) ≤ |A| · M2`.

Source: standard. For the chirp (`M2 = h²/n`) this says a `(c, ·)`-spread detector depends on at least
`n log(1 + c²)/h²` letters (`XeTrivial`).

Proof plan.
* `exists_shift_ge_gap`: `by_contra hne; push_neg at hne` (`∀ θ, shift < gap`). If `IsEmpty Θ` then
  `gap μ f = eθ _ = 0 / 0 = 0` (`unfold gap eθ`, `Finset.univ_eq_empty`, `sum_empty`, `div_zero`), contradicting
  `0 < gap`. Otherwise `∑_θ shift < ∑_θ gap = card • gap` (`Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty`), so
  `eθ (shift μ f) < gap μ f` (`div_lt_iff₀`, `Fintype.card_pos`), but `eθ (shift μ f) = gap μ f` by definition.
* `prod_one_add_sq_le_exp`: `Finset.prod_le_prod` (terms `0 ≤ 1 + v²`; `1 + v² ≤ exp (v²)` by `Real.add_one_le_exp`
  after `add_comm`) then `← Real.exp_sum`, `Real.exp_le_exp.2` with `∑_{i ∈ A} v_i² ≤ ∑_{i ∈ A} M2 = |A| M2`
  (`Finset.sum_le_sum`, `Finset.sum_const`, `nsmul_eq_mul`).
* `log_one_add_sq_le_card`: `s := √(nullVar f) > 0` (`Real.sqrt_pos`); `0 < gap` (`mul_pos hc`); get `θ` from
  `exists_shift_ge_gap`; `c s ≤ shift θ` so `c² nullVar = (c s)² ≤ shift θ²` (`pow_le_pow_left₀`, `mul_pow`,
  `Real.sq_sqrt`); with `shift_sq_le_of_depOn`, divide by `nullVar f > 0` (`le_of_mul_le_mul_left` after
  rearranging) to get `c² ≤ ∏ (1 + μ²) - 1`; then `1 + c² ≤ exp(|A| M2)` by `prod_one_add_sq_le_exp`;
  `Real.log_le_iff_le_exp (by positivity)` finishes.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The mean shift `gap` is an average of the shifts `shift μ f θ`, so some label has a shift at least `gap`.
If `Θ` is empty then `gap = 0`, which contradicts `0 < gap`. -/
theorem exists_shift_ge_gap (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hg : 0 < gap μ f) :
    ∃ θ : Θ, gap μ f ≤ shift μ f θ := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · have h0 : gap μ f = 0 := by
      unfold gap eθ
      simp
    linarith
  · have hsum : ∑ θ, shift μ f θ < ∑ _θ : Θ, gap μ f :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun θ _ => hne θ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
    have hdef : gap μ f = (∑ θ, shift μ f θ) / Fintype.card Θ := rfl
    have hmul : gap μ f * Fintype.card Θ = ∑ θ, shift μ f θ := by
      rw [hdef]
      field_simp
    nlinarith

/-- Product bound: `∏_{i∈A}(1 + vᵢ²) ≤ exp(|A| M2)` when `vᵢ² ≤ M2` for all `i`. Uses `1 + x ≤ eˣ`. -/
theorem prod_one_add_sq_le_exp (v : ι → ℝ) (A : Finset ι) {M2 : ℝ} (hM : ∀ i, v i ^ 2 ≤ M2) :
    ∏ i ∈ A, (1 + v i ^ 2) ≤ Real.exp ((A.card : ℝ) * M2) := by
  calc ∏ i ∈ A, (1 + v i ^ 2) ≤ ∏ i ∈ A, Real.exp (v i ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp (∑ i ∈ A, v i ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((A.card : ℝ) * M2) := by
        apply Real.exp_le_exp.2
        calc ∑ i ∈ A, v i ^ 2 ≤ ∑ _i ∈ A, M2 := Finset.sum_le_sum fun i _ => hM i
          _ = (A.card : ℝ) * M2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Essential-letter bound: if `f` depends only on `A`, `0 < nullVar f` and `c √(nullVar f) ≤ gap`, then
`log (1 + c²) ≤ |A| · M2` whenever every `μ_θ(i)² ≤ M2`. -/
theorem log_one_add_sq_le_card (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {A : Finset ι} (hA : DepOn A f)
    (hσ : 0 < nullVar f) {c M2 : ℝ} (hc : 0 < c) (hgap : c * Real.sqrt (nullVar f) ≤ gap μ f)
    (hM : ∀ θ i, μ θ i ^ 2 ≤ M2) :
    Real.log (1 + c ^ 2) ≤ (A.card : ℝ) * M2 := by
  set s := Real.sqrt (nullVar f) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hσ
  have hgpos : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc hs) hgap
  obtain ⟨θ, hθ⟩ := exists_shift_ge_gap μ f hgpos
  have hcs : c * s ≤ shift μ f θ := le_trans hgap hθ
  have hsq : (c * s) ^ 2 ≤ shift μ f θ ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
  have hcs2 : (c * s) ^ 2 = c ^ 2 * nullVar f := by
    rw [mul_pow, hs_def, Real.sq_sqrt hσ.le]
  have hcard := shift_sq_le_of_depOn μ f hA θ
  have hkey : nullVar f * c ^ 2 ≤ nullVar f * (∏ i ∈ A, (1 + μ θ i ^ 2) - 1) := by
    nlinarith
  have hP : c ^ 2 ≤ ∏ i ∈ A, (1 + μ θ i ^ 2) - 1 := le_of_mul_le_mul_left hkey hσ
  have hprod : ∏ i ∈ A, (1 + μ θ i ^ 2) ≤ Real.exp ((A.card : ℝ) * M2) :=
    prod_one_add_sq_le_exp (μ θ) A (hM θ)
  have hexp : 1 + c ^ 2 ≤ Real.exp ((A.card : ℝ) * M2) := by linarith
  exact (Real.log_le_iff_le_exp (by positivity)).2 hexp

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.ChirpOneSlot

/-!
# Low-degree spans respond at every label (package `AdtSpan`, ADT Prop 2.4)

Source: `ADT.md` Prop 2.4 (joint realized values; why gate spans cannot be charged at degree 1).

Statements.
* `span_response`: for means `μ0` and a non-empty coordinate set `S`, the largest response `⟨v, μ0⟩²` of a unit linear
  statistic `v` supported on `S` is exactly `∑_{i ∈ S} μ0_i²` (`IsGreatest`).
* `chirp_time_energy`: for the chirp, both quadratures of one time carry energy `h²/n`.
* `chirp_span_response`: the span of both quadratures of a non-empty set `T` of times responds with energy exactly
  `|T| h² / n` at **every** label; for `T` = all times (the `2n` inputs, zero gates) this is `h²`.
* `chirp_span_above`: if `τ² n ≤ |T| h²` then at every label some unit statistic in the span has `⟨v, μ_θ⟩² ≥ τ²`.

Proof plan.
* `span_response`: upper bound by Cauchy-Schwarz on `S` (`Finset.inner_mul_le_norm_mul_norm` or
  `Finset.sum_mul_sq_le_sq_mul_sq`, `v = 0` off `S`). Attained: if `∑_S μ0² > 0` take `v = μ0 1_S / √(∑_S μ0²)`
  (`Real.sq_sqrt`, `Real.sqrt_ne_zero'`); else any unit vector `e_i`, `i ∈ S`, gives `0` (all `μ0_i = 0` on `S`).
* `chirp_time_energy`: `chirpMean`, `cos² + sin² = 1` (`Real.cos_sq_add_sin_sq`), `(h/√n)² = h²/n` (`Real.sq_sqrt`).
* `chirp_span_response`: `span_response` with `S = T ×ˢ univ`, `Finset.sum_product`, `Fin.sum_univ_two`,
  `chirp_time_energy`, `Finset.sum_const`.
* `chirp_span_above`: the maximiser of `chirp_span_response` and `div_le_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum over a finset of an indicator-type expression equals the sum over that finset. -/
private lemma sum_ite_mem_eq (S : Finset ι) (f : ι → ℝ) :
    ∑ i, (if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Span response.** The largest response `⟨v, μ0⟩²` of a unit statistic supported on `S` is `∑_{S} μ0²`.
Upper bound by Cauchy-Schwarz on `S`; attained by the normalised restriction of `μ0` to `S`, or by a unit
coordinate vector when `μ0` vanishes on `S`. -/
theorem span_response (μ0 : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    IsGreatest {r : ℝ | ∃ v : ι → ℝ, (∀ i ∉ S, v i = 0) ∧ ∑ i, v i ^ 2 = 1 ∧ r = (∑ i, v i * μ0 i) ^ 2}
      (∑ i ∈ S, μ0 i ^ 2) := by
  obtain ⟨A, hAdef⟩ : ∃ A, ∑ i ∈ S, μ0 i ^ 2 = A := ⟨_, rfl⟩
  rw [hAdef]
  have hA0 : 0 ≤ A := by
    rw [← hAdef]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨?_, ?_⟩
  · -- membership: attained
    rcases hA0.lt_or_eq with hpos | hzero
    · have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
      have hsqrt : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      refine ⟨fun i => if i ∈ S then μ0 i / Real.sqrt A else 0, ?_, ?_, ?_⟩
      · intro i hi
        simp [hi]
      · have h2 : ∀ i, (if i ∈ S then μ0 i / Real.sqrt A else 0) ^ 2
            = if i ∈ S then μ0 i ^ 2 / A else 0 := by
          intro i
          split_ifs
          · rw [div_pow, hsq]
          · simp
        simp only [h2]
        rw [sum_ite_mem_eq, ← hAdef, ← Finset.sum_div, hAdef]
        exact div_self hpos.ne'
      · have h1 : ∀ i, (if i ∈ S then μ0 i / Real.sqrt A else 0) * μ0 i
            = if i ∈ S then μ0 i ^ 2 / Real.sqrt A else 0 := by
          intro i
          split_ifs <;> ring
        simp only [h1, sum_ite_mem_eq]
        rw [← Finset.sum_div, div_pow, hsq, hAdef, pow_two, mul_div_assoc, div_self hpos.ne', mul_one]
    · -- `μ0` vanishes on `S`: any unit coordinate vector in `S` attains `0 = A`
      obtain ⟨i0, hi0⟩ := hS
      have hle : μ0 i0 ^ 2 ≤ A := by
        rw [← hAdef]
        exact Finset.single_le_sum (f := fun i => μ0 i ^ 2) (fun i _ => sq_nonneg _) hi0
      have h0 : μ0 i0 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ i0 := fun h => hi (h ▸ hi0)
        simp [hne]
      · simp
      · simp [h0, ← hzero]
  · -- upper bound: Cauchy-Schwarz on `S`
    rintro a ⟨v, hv0, hv1, rfl⟩
    have hsub : ∑ i ∈ S, v i * μ0 i = ∑ i, v i * μ0 i :=
      Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hv0 i hi, zero_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S v μ0
    rw [hAdef] at hcs
    have hvS : ∑ i ∈ S, v i ^ 2 ≤ 1 := by
      rw [← hv1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
    calc (∑ i, v i * μ0 i) ^ 2 = (∑ i ∈ S, v i * μ0 i) ^ 2 := by rw [hsub]
      _ ≤ (∑ i ∈ S, v i ^ 2) * A := hcs
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hvS hA0
      _ = A := one_mul A

/-- **Chirp energy per time.** The two quadratures of one time carry `h²/n` together. -/
theorem chirp_time_energy (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (l : Fin (m ^ 3)) :
    chirpMean m h θ (l, 0) ^ 2 + chirpMean m h θ (l, 1) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hx : (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    rw [div_pow, Real.sq_sqrt hn.le]
  have hc := Real.cos_sq_add_sin_sq (cphase m θ l)
  simp [chirpMean]
  linear_combination (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * hc + hx

/-- **ADT Prop 2.4.** -/
theorem chirp_span_response (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (T : Finset (Fin (m ^ 3)))
    (hT : T.Nonempty) :
    IsGreatest {r : ℝ | ∃ v : CIdx m → ℝ, (∀ i ∉ T ×ˢ (univ : Finset (Fin 2)), v i = 0) ∧
        ∑ i, v i ^ 2 = 1 ∧ r = (∑ i, v i * chirpMean m h θ i) ^ 2}
      (T.card * h ^ 2 / (m : ℝ) ^ 3) := by
  have hsum : ∑ i ∈ T ×ˢ (univ : Finset (Fin 2)), chirpMean m h θ i ^ 2
      = (T.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by
    rw [Finset.sum_product]
    simp only [Fin.sum_univ_two, chirp_time_energy m hm h θ, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hcase := span_response (chirpMean m h θ) (T ×ˢ (univ : Finset (Fin 2)))
    (hT.product Finset.univ_nonempty)
  rw [hsum] at hcase
  exact hcase

/-- **Chirp span above threshold.** If the span of `T` has total energy `|T| h² / n ≥ τ²`, then at every label
some unit statistic of the span responds with `⟨v, μ_θ⟩² ≥ τ²`. -/
theorem chirp_span_above (m : ℕ) (hm : 1 ≤ m) {h τ : ℝ} (T : Finset (Fin (m ^ 3))) (hT : T.Nonempty)
    (hTτ : τ ^ 2 * (m : ℝ) ^ 3 ≤ T.card * h ^ 2) (θ : Label m) :
    ∃ v : CIdx m → ℝ, (∀ i ∉ T ×ˢ (univ : Finset (Fin 2)), v i = 0) ∧ ∑ i, v i ^ 2 = 1 ∧
      τ ^ 2 ≤ (∑ i, v i * chirpMean m h θ i) ^ 2 := by
  obtain ⟨v, hv0, hv1, hr⟩ := (chirp_span_response m hm h θ T hT).1
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  refine ⟨v, hv0, hv1, ?_⟩
  rw [← hr]
  exact (le_div_iff₀ hm3).2 hTτ

end GwExponent.Algebra

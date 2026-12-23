-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrMatrix
import GwExponent.Algebra.XrMarkov

/-!
# Footprint mass of a single test with the TRUE false-alarm probability (package `XrFootM`)

Source: G1CLASS_S.md sect. 4 (counts "by (F)") in the pair-response-moment form of the existing headline theorems
(`exponent_twelve`: `∀ gate g, ∫⁻ ofReal (response g (s l) ^ 6) dμ ≤ ofReal C`), generic in the order `2k`.

`xr_footprint_matrix`: labels `l` with law `μ` (any measure), measurable signal family `s : Λ → Sp d`, and
`∀ g : Gate d, ∫⁻ ofReal (response g (s l)^{2k}) dμ ≤ ofReal F`. For every real symmetric `A`, threshold `η` with
`p > 0`, `0 < ε ≤ 1`, `L = ln(1/p)`, `L' = L + ln(1/ε)`:
  `μ {l : P_{s l}(T) > e^ε · 9216 e^{80√L} · p} ≤ F · [ (8√L/ε²)^{2k} + (128 L' √L/ε⁴)^{2k} ]`.

Proof plan. By `xr_true_rate_matrix` (contrapositive) the set is contained in `{¬G1} ∪ {¬G2}`; `measure_mono`,
`measure_union_le`, `ENNReal.ofReal_add`, `mul_add`.
* `{¬G1}`: `ε² √F2 < 8 √L · sᵀA⁺s` (`F2 = frob2 (xrPosMat A hA)`). If `F2 = 0` or `L = 0` the set is empty
  (`qf (xrPosMat) s = xrD ≤ ...`: with `F2 = 0` all `(λᵢ)₊ = 0`, so `xrD = 0`; use `xr_posMat_qf`, `xr_posMat_frob2`,
  `Finset.sum_eq_zero_iff_of_nonneg`). Else the gate `g₁ := ⟨(1/√F2) • xrPosMat A hA, 0, psd, frob = 1, le_rfl⟩`
  (`xrSpecMat_smul`, `xrSpecMat_frob2`: `∑ (cᵢ/√F2)² = F2/F2 = 1`; `xrSpecMat_posSemidef` with nonnegative weights)
  has `response g₁ (s l) = qf (xrPosMat) (s l)/√F2` (`qf` is linear in the matrix: unfold `qf`, `Matrix.smul_apply`,
  `Finset.mul_sum`), and `{¬G1} ⊆ {τ₁ < response g₁ (s l)}` with `τ₁ = ε²/(8√L) > 0`. `xr_markov`
  (measurability: `response g₁ ∘ s` is continuous ∘ measurable; `qf` continuous: `continuous_finset_sum`) with
  `hmom g₁`: mass `≤ F/τ₁^{2k} = F (8√L/ε²)^{2k}` (`div_pow`, `one_div`, `inv_pow`).
* `{¬G2}`: the same with `xrPosSqMat`, `F4 = frob2 (xrPosSqMat A hA)`, `τ₂ = ε⁴/(128 L' √L)` (`L' ≥ L > 0`).
-/

open MeasureTheory

namespace GwExponent.Algebra

variable {d : ℕ}

/-- The squared Frobenius norm is nonnegative. -/
private lemma foot_frob2_nonneg (B : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frob2 B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A matrix with vanishing squared Frobenius norm has vanishing quadratic form. -/
private lemma foot_qf_eq_zero (B : Matrix (Fin d) (Fin d) ℝ) (h : frob2 B = 0) (x : Sp d) :
    qf B x = 0 := by
  unfold frob2 at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B i j))).1 h
  unfold qf
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (B i j))).1 (h1 i hi) j hj
  have : B i j = 0 := by simpa using h2
  simp [this]

/-- The quadratic form of a scalar multiple. -/
private lemma foot_qf_smul (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (x : Sp d) :
    qf (r • B) x = r * qf B x := by
  unfold qf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply]
  ring

/-- Squared Frobenius norm of a scalar multiple. -/
private lemma foot_frob2_smul (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    frob2 (r • B) = r ^ 2 * frob2 B := by
  unfold frob2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply]
  ring

/-- `qf B` is continuous on `Sp d`. -/
private lemma foot_qf_continuous (B : Matrix (Fin d) (Fin d) ℝ) : Continuous (qf B) := by
  unfold qf
  fun_prop

/-- Footprint mass for a PSD kernel `B`: the labels with `c ‖B‖_F < sᵀBs` have mass `≤ F / c^{2k}`. -/
private lemma foot_aux (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (k : ℕ) (F : ℝ)
    {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (s : Λ → Sp d) (hs : Measurable s)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal F)
    {c : ℝ} (hc : 0 < c) :
    μ {l | c * Real.sqrt (frob2 B) < qf B (s l)} ≤ ENNReal.ofReal (F / c ^ (2 * k)) := by
  by_cases h0 : frob2 B = 0
  · have : {l | c * Real.sqrt (frob2 B) < qf B (s l)} = ∅ := by
      ext l
      simp [h0, foot_qf_eq_zero B h0]
    rw [this]; simp
  · have hpos : 0 < frob2 B := lt_of_le_of_ne (foot_frob2_nonneg B) (Ne.symm h0)
    have hsq : 0 < Real.sqrt (frob2 B) := Real.sqrt_pos.2 hpos
    set g : Gate d :=
      ⟨(1 / Real.sqrt (frob2 B)) • B, 0, hB.smul (by positivity), by
        rw [foot_frob2_smul, one_div, inv_pow, Real.sq_sqrt hpos.le]; field_simp, le_rfl⟩ with hg
    have hresp : ∀ l, response g (s l) = qf B (s l) / Real.sqrt (frob2 B) := by
      intro l
      simp only [response, hg, foot_qf_smul]
      ring
    have hmeas : Measurable fun l => response g (s l) := by
      have : (fun l => response g (s l)) = fun l => qf g.A (s l) := rfl
      rw [this]
      exact (foot_qf_continuous g.A).measurable.comp hs
    refine le_trans (measure_mono ?_) (xr_markov μ _ hmeas k hc (hmom g))
    intro l hl
    simp only [Set.mem_ofPred_eq] at hl ⊢
    rw [hresp, lt_div_iff₀ hsq]
    exact hl

/-- If `ε² √F2 < 8 √L D` fails for `L ≤ 0`, and otherwise reduces to `foot_aux` with the scale
`τ = a⁻¹` (`a = 8 √L / ε²`). Generic form: constants `K, a ≥ 0` with `κ √F < K * D` (`K > 0`). -/
private lemma foot_scaled (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (k : ℕ) (F : ℝ)
    {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (s : Λ → Sp d) (hs : Measurable s)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal F)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    μ {l | κ * Real.sqrt (frob2 B) < K * qf B (s l)} ≤ ENNReal.ofReal (F * (K / κ) ^ (2 * k)) := by
  have hc : 0 < κ / K := div_pos hκ hK
  have := foot_aux B hB k F μ s hs hmom hc
  have e : F / (κ / K) ^ (2 * k) = F * (K / κ) ^ (2 * k) := by
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
  rw [e] at this
  refine le_trans (measure_mono ?_) this
  intro l hl
  simp only [Set.mem_ofPred_eq] at hl ⊢
  rw [div_mul_eq_mul_div, div_lt_iff₀ hK]
  linarith

theorem xr_footprint_matrix (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ) {eps : ℝ}
    (he0 : 0 < eps) (he1 : eps ≤ 1) (hp : 0 < xrNullTailM A η) (k : ℕ) (F : ℝ)
    {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (s : Λ → Sp d) (hs : Measurable s)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal F) :
    μ {l | Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η <
        xrSigTailM A η (s l)} ≤
      ENNReal.ofReal (F * ((8 * Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 2) ^ (2 * k) +
        (128 * (Real.log (1 / xrNullTailM A η) + Real.log (1 / eps)) *
          Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 4) ^ (2 * k))) := by
  set L := Real.log (1 / xrNullTailM A η) with hLdef
  set a₁ : ℝ := 8 * Real.sqrt L / eps ^ 2 with ha₁
  set a₂ : ℝ := 128 * (L + Real.log (1 / eps)) * Real.sqrt L / eps ^ 4 with ha₂
  have he2 : 0 < eps ^ 2 := by positivity
  have he4 : 0 < eps ^ 4 := by positivity
  have hlogε : 0 ≤ Real.log (1 / eps) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  have hsL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  -- the two bad sets
  set S₁ : Set Λ := {l | eps ^ 2 * Real.sqrt (frob2 (xrPosMat A hA)) <
    8 * Real.sqrt L * qf (xrPosMat A hA) (s l)} with hS₁
  set S₂ : Set Λ := {l | eps ^ 4 * Real.sqrt (frob2 (xrPosSqMat A hA)) <
    128 * (L + Real.log (1 / eps)) * Real.sqrt L * qf (xrPosSqMat A hA) (s l)} with hS₂
  have hS₁le : μ S₁ ≤ ENNReal.ofReal (F * a₁ ^ (2 * k)) := by
    by_cases hL : 0 < L
    · have hr : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
      exact foot_scaled _ (xr_posMat_psd A hA) k F μ s hs hmom (by positivity) he2
    · have : S₁ = ∅ := by
        ext l
        have : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hL)
        simp [hS₁, this, not_lt.2 (by positivity : (0:ℝ) ≤ eps ^ 2 * Real.sqrt (frob2 (xrPosMat A hA)))]
      rw [this]; simp
  have hS₂le : μ S₂ ≤ ENNReal.ofReal (F * a₂ ^ (2 * k)) := by
    by_cases hL : 0 < L
    · have hr : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
      have hL' : 0 < L + Real.log (1 / eps) := by linarith
      exact foot_scaled _ (xr_posSqMat_psd A hA) k F μ s hs hmom (by positivity) he4
    · have : S₂ = ∅ := by
        ext l
        have : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hL)
        simp [hS₂, this, not_lt.2 (by positivity : (0:ℝ) ≤ eps ^ 4 * Real.sqrt (frob2 (xrPosSqMat A hA)))]
      rw [this]; simp
  have hsub : {l | Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η <
        xrSigTailM A η (s l)} ⊆ S₁ ∪ S₂ := by
    intro l hl
    simp only [Set.mem_ofPred_eq] at hl
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, hS₁, hS₂] at hn
    exact absurd (xr_true_rate_matrix A hA η (s l) he0 he1 hp hn.1 hn.2) (not_le.2 hl)
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
  refine le_trans (add_le_add hS₁le hS₂le) ?_
  rw [mul_add]
  have ha₁0 : 0 ≤ a₁ ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ha₂0 : 0 ≤ a₂ ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  by_cases hF : 0 ≤ F
  · rw [ENNReal.ofReal_add (mul_nonneg hF ha₁0) (mul_nonneg hF ha₂0)]
  · have hF' : F < 0 := not_le.1 hF
    have h1 : F * a₁ ^ (2 * k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hF'.le ha₁0
    have h2 : F * a₂ ^ (2 * k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hF'.le ha₂0
    rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2]
    simp

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussStream
import GwExponent.Algebra.GaussPinsker
import GwExponent.Algebra.GaussCor43Alg

/-!
# Noisy arithmetic followed by streaming (package `GaussCor43`, GE Thm 4.2 + Cor. 4.3, generic form)

Source: GE.md Cor. 4.3. The stage-2 procedure after the two TV replacements of Thm 4.2 is, for each value `v` of the
advice/offset/coins (finite type `V`, weights `π`), a streaming machine `M v` with `p_max` passes (deterministic after
truncation) on the **amplified** experiment `Ỹ = G + s_θ/√c`; its signal family is `sA`. Named hypotheses:
* `hWB : WeakBlockGauss μ sA` (PIPE2 Lemma 3.1 for the amplified family),
* `hequiv : GaussShiftEquiv ι` (proved in `GaussEquiv`), `hint` (integrability of the per-advice divergences),
* `h42`: Thm 4.2's inequality for the truncated pipeline, `3Δ/4 ≤ η_N + √(c Q) + δ` with `δ` the advice-averaged
  advantage of the machines in the amplified experiment (the left side `3Δ/4` comes from `trunc_gap`).
The (GE) bounds for `sA` at `β_A` are hypotheses here (the sampled-model version in `GaussMain` derives them from
`GaussSepThm` with `κ` replaced by `κ/c`).

Conclusion: `p_max log₂|St'| ≥ ζ²/(16 ln2 C β_A² Γ_A (ζ + 204 N Nt β_A⁴))`, `ζ = Δ²/8`.

Proof plan.
1. Per advice `v`: `event_adv_le` (with `accSet_meas`) bounds the advantage by `√(avgKL_v/2)`; `stream_cert` bounds
   `avgKL_v ≤ F` with the same `F` for all `v` (`ℓ` from `stream_ell`); `avgKL_le_total` bounds `avgKL_v ≤ Nt β_A²/2`.
2. Average: `δ ≤ ∑ π_v √(avgKL_v/2) ≤ √(∑ π_v avgKL_v / 2)` (`wsum_sqrt_le`, `Finset.sum_le_sum`, `Real.sqrt_le_sqrt`).
3. `cor43_delta` gives `δ ≥ Δ/4`; first with the bound `Nt β_A²/2` (so `ζ ≤ Nt β_A²/2`, needed by `stream_ell`), then
   with `F`: `cor43_zeta` gives `ζ ≤ F`.
4. `stream_of_cert` with `q = p_max log₂|St'|` (`Real.log = log 2 · logb 2`).
-/

open MeasureTheory Finset

namespace GwExponent.Algebra

/-! ### Local helpers (copies of the `GaussPinsker` private facts, which are not exported) -/

private instance gcx_null_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gNull ι) := by
  unfold gNull; infer_instance

private instance gcx_shift_prob {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    IsProbabilityMeasure (gShift v) := by
  unfold gShift
  infer_instance

/-- Probabilities of events lie in `[0, 1]`. -/
private lemma gcx_gProb_bounds {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    (E : Set (ι → ℝ)) : 0 ≤ gProb P E ∧ gProb P E ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : P E ≤ 1)
  simpa [gProb] using h

/-- Complement rule for the real-valued probability `gProb`. -/
private lemma gcx_gProb_compl {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) : gProb P Eᶜ = 1 - gProb P E := by
  have h := congrArg ENNReal.toReal (prob_add_prob_compl (μ := P) hE)
  rw [ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ), ENNReal.toReal_one] at h
  unfold gProb
  linarith

/-- A probability is zero (as a real number) iff the event is null. -/
private lemma gcx_gProb_eq_zero {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    (E : Set (ι → ℝ)) : gProb P E = 0 ↔ P E = 0 := by
  unfold gProb
  simp [ENNReal.toReal_eq_zero_iff, measure_ne_top P E]

/-- Null events of the planted law are null under `N(0, I)`. -/
private lemma gcx_zero_of {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (h : gProb (gShift v) E = 0) :
    gProb (gNull ι) E = 0 := by
  rw [gcx_gProb_eq_zero] at h ⊢
  exact (hequiv v E hE).mpr h

/-- Events of probability one under the planted law have probability one under `N(0, I)`. -/
private lemma gcx_one_of {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (h : gProb (gShift v) E = 1) :
    gProb (gNull ι) E = 1 := by
  have hc : gProb (gShift v) Eᶜ = 0 := by
    rw [gcx_gProb_compl hE]; linarith
  have h2 := gcx_zero_of hequiv v Eᶜ hE.compl hc
  rw [gcx_gProb_compl hE] at h2
  linarith

/-- The pointwise binary divergence `kl(P₀(E) ‖ P_v(E))` is nonnegative under `GaussShiftEquiv`. -/
private lemma gcx_klBin_nonneg {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) :
    0 ≤ klBin (gProb (gNull ι) E) (gProb (gShift v) E) := by
  obtain ⟨ha0, ha1⟩ := gcx_gProb_bounds (P := gNull ι) E
  obtain ⟨hb0, hb1⟩ := gcx_gProb_bounds (P := gShift v) E
  have h := klBin_ge_sq' ha0 ha1 hb0 hb1 (gcx_zero_of hequiv v E hE) (gcx_one_of hequiv v E hE)
  linarith [sq_nonneg (gProb (gShift v) E - gProb (gNull ι) E)]

/-- Averaged Pinsker-type bound on the advice-weighted advantage: if every `avgKL_v ≤ F`, then
`∑ π_v ∫ (P_θ(acc_v) - P₀(acc_v)) ≤ √(F/2)`. -/
private lemma gcx_delta_le {Θ ι V : Type*} [MeasurableSpace Θ] [Fintype ι] [Fintype V]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (s : Θ → ι → ℝ) (hequiv : GaussShiftEquiv ι)
    (π : V → ℝ) (hπ : IsProb π) (E : V → Set (ι → ℝ)) (hE : ∀ v, MeasurableSet (E v))
    (hint : ∀ v, Integrable (fun θ => klBin (gProb (gNull ι) (E v)) (gProb (gShift (s θ)) (E v))) μ)
    {F : ℝ} (hF : ∀ v, avgKL μ s (E v) ≤ F) :
    ∑ v, π v * ∫ θ, (gProb (gShift (s θ)) (E v) - gProb (gNull ι) (E v)) ∂μ ≤ Real.sqrt (F / 2) := by
  have hx : ∀ v, 0 ≤ avgKL μ s (E v) := fun v =>
    integral_nonneg (fun θ => gcx_klBin_nonneg hequiv (s θ) (E v) (hE v))
  calc ∑ v, π v * ∫ θ, (gProb (gShift (s θ)) (E v) - gProb (gNull ι) (E v)) ∂μ
      ≤ ∑ v, π v * Real.sqrt (avgKL μ s (E v) / 2) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (event_adv_le μ s hequiv (E v) (hE v) (hint v)) (hπ.1 v)
    _ ≤ Real.sqrt ((∑ v, π v * avgKL μ s (E v)) / 2) :=
        wsum_sqrt_le π hπ (fun v => avgKL μ s (E v)) hx
    _ ≤ Real.sqrt (F / 2) := by
        apply Real.sqrt_le_sqrt
        have hsum : ∑ v, π v * avgKL μ s (E v) ≤ F := by
          calc ∑ v, π v * avgKL μ s (E v) ≤ ∑ v, π v * F :=
                Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hF v) (hπ.1 v)
            _ = F := by rw [← Finset.sum_mul, hπ.2, one_mul]
        linarith

theorem gauss_rn_to_s {Θ ι V : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] [Fintype V]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (sA : Θ → ι → ℝ) (hWB : WeakBlockGauss μ sA)
    (hequiv : GaussShiftEquiv ι)
    {Δ ηN Q c ζ βA C B l3 Nt w : ℝ} (hΔ : 0 < Δ) (hQ : 0 < Q) (hc : c = Δ ^ 2 / (16 * Q))
    (hζ : ζ = Δ ^ 2 / 8) (hβA : 0 < βA) (hC : 0 < C) (hB : 0 < B) (hl3 : 0 < l3) (hNt : 0 < Nt)
    (hw : w = ζ / (6 * B * βA ^ 2)) (R : Finset ι) (hρ : rhoG μ sA R ≤ (2 * B * w + 1) * βA ^ 2)
    (hΛ : SepConst μ sA R (C * βA ^ 2 * (1 + 12 * B / (l3 * w ^ 2))))
    (hcoord : ∀ θ j, sA θ j ^ 2 ≤ βA ^ 2) (htot : ∀ θ, ∑ j, sA θ j ^ 2 ≤ Nt * βA ^ 2)
    (hβζ : βA ^ 2 ≤ ζ / 3) (h102 : 102 * Nt * βA ^ 4 ≤ ζ)
    (π : V → ℝ) (hπ : IsProb π) {St : Type} [Fintype St] [DecidableEq St] (M : V → GMachine ι ℝ St)
    (hM : ∀ v, (M v).MeasSteps) (order : V → List ι) (hnd : ∀ v, (order v).Nodup)
    (hcov : ∀ v j, j ∈ order v) (pmax : ℕ)
    (hint : ∀ v, Integrable (fun θ => klBin (gProb (gNull ι) ((M v).accSet (order v) pmax))
      (gProb (gShift (sA θ)) ((M v).accSet (order v) pmax))) μ)
    (hη : ηN ≤ Δ / 4)
    (h42 : 3 * Δ / 4 ≤ ηN + Real.sqrt (c * Q) + ∑ v, π v * ∫ θ,
      (gProb (gShift (sA θ)) ((M v).accSet (order v) pmax) -
        gProb (gNull ι) ((M v).accSet (order v) pmax)) ∂μ) :
    ζ ^ 2 / (16 * Real.log 2 * C * βA ^ 2 * (1 + 432 * B ^ 3 * βA ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * (Fintype.card ι : ℝ) * Nt * βA ^ 4)) ≤ pmax * Real.logb 2 (Fintype.card St) := by
  -- Step 0: the scale ζ = Δ²/8 is positive, and the block length ℓ = ⌊ζ/(102 Nt βA⁴)⌋₊.
  have hζpos : 0 < ζ := by
    rw [hζ]
    exact div_pos (pow_pos hΔ 2) (by norm_num)
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = ⌊ζ / (102 * Nt * βA ^ 4)⌋₊ := ⟨_, rfl⟩
  -- Step 1: Thm 4.2 gives δ ≥ Δ/4; the uniform bound avgKL_v ≤ Nt βA²/2 gives δ ≤ √(Nt βA²/4),
  -- hence ζ ≤ Nt βA²/2 (this is the hypothesis `htotζ` of the streaming lemmas).
  have hδ_lo := cor43_delta hΔ hQ hc hη h42
  have hδ0 := gcx_delta_le μ sA hequiv π hπ (fun v => (M v).accSet (order v) pmax)
    (fun v => accSet_meas (M v) (hM v) (order v) pmax) hint
    (F := Nt * βA ^ 2 / 2) (fun v => avgKL_le_total μ sA hWB htot _ (accSet_meas (M v) (hM v) (order v) pmax))
  have hz0 := cor43_zeta hΔ hδ_lo hδ0
  have htotζ : ζ ≤ Nt * βA ^ 2 / 2 := by
    rw [hζ]
    exact hz0
  obtain ⟨hℓ1, -, -, hℓ4⟩ := stream_ell hζpos hβA hNt h102 htotζ hℓdef
  -- Step 2: the nonnegative separation constant Λ of the amplified family.
  have hΛ0 : 0 ≤ C * βA ^ 2 * (1 + 12 * B / (l3 * w ^ 2)) :=
    mul_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (add_nonneg zero_le_one (div_nonneg (by linarith) (mul_nonneg hl3.le (sq_nonneg _))))
  -- Step 3: log of the state count in base 2.
  have hlog : Real.log (Fintype.card St : ℝ) = Real.log 2 * Real.logb 2 (Fintype.card St : ℝ) := by
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [Real.logb]
    field_simp
  -- Step 4: per advice value, the certificate of stream_cert in the base-2 form.
  have hcertv : ∀ v, avgKL μ sA ((M v).accSet (order v) pmax) ≤
      rhoG μ sA R / 2 + 8 * (C * βA ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
        (pmax * Real.logb 2 (Fintype.card St) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log 2) +
        17 * ((ℓ : ℝ) * βA ^ 2) * (Nt * βA ^ 2) := by
    intro v
    have key := stream_cert μ sA hWB hcoord htot R hΛ0 hΛ (M v) (hM v) (order v) (hnd v) (hcov v) pmax
      hℓ1 hℓ4
    rw [hlog] at key
    refine le_trans key (le_of_eq ?_)
    ring
  -- Step 5: uniform certificate F, then Δ/4 ≤ δ ≤ √(F/2) gives ζ ≤ F.
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = rhoG μ sA R / 2 +
      8 * (C * βA ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
        (pmax * Real.logb 2 (Fintype.card St) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log 2) +
        17 * ((ℓ : ℝ) * βA ^ 2) * (Nt * βA ^ 2) := ⟨_, rfl⟩
  have hcertF : ∀ v, avgKL μ sA ((M v).accSet (order v) pmax) ≤ F := fun v => by
    rw [hFdef]
    exact hcertv v
  have hδ1 := gcx_delta_le μ sA hequiv π hπ (fun v => (M v).accSet (order v) pmax)
    (fun v => accSet_meas (M v) (hM v) (order v) pmax) hint hcertF
  have hz1 := cor43_zeta hΔ hδ_lo hδ1
  have hcert : ζ ≤ F := by
    rw [hζ]
    exact hz1
  rw [hFdef] at hcert
  -- Step 6: the streaming algebra (stream_of_cert) gives the claim with q = pmax · log₂|St|.
  exact stream_of_cert hζpos hβA hC hB hl3 hNt (Nat.cast_nonneg (Fintype.card ι)) hw hβζ h102 htotζ
    hℓdef hρ hcert

end GwExponent.Algebra

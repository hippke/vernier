-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussStreamAlg
import GwExponent.Algebra.GaussRuns
import GwExponent.Algebra.GaussSim
import GwExponent.Algebra.GaussMeas
import GwExponent.Algebra.GaussDP

/-!
# The Gaussian streaming theorem, generic in the signal family (package `GaussStream`)

Source: GE.md Lemma 3.1' and Thm 3.3. Signal family `s : Θ → ι → ℝ` under a label probability `μ`, named hypothesis
`WeakBlockGauss μ s` (PIPE2 Lemma 3.1), and the (GE) bounds as hypotheses (discharged for the sampled model by
`GaussSepThm` / `GaussFejerCont`). Deterministic number of passes `p`; `S = log₂ |St|` bits of state.

* `stream_cert` (Lemma 3.1' with `H₀ ≤ ln2 · S · K · p`): any measurable-step machine, any scan order (a permutation
  of the coordinates), `p` passes, blocks of `ℓ` consecutive coordinates with `ℓ β² ≤ 1`:
  `E_θ kl(P₀(A) ‖ P_θ(A)) ≤ ρ(R)/2 + 8Λ p (1 + N/ℓ) log|St| + 17 (ℓβ²)(Nt β²)`.
* `stream_ell`: the block length `ℓ = ⌊ζ/(102 Nt β⁴)⌋₊` has the four properties used.
* `stream_of_cert`: the algebra from a certificate to the bound (L5 wrapper).
* `gauss_streaming` (Thm 3.3): `ζ ≤ E_θ kl(P₀(A) ‖ P_θ(A))`, `β² ≤ ζ/3`, `102 Nt β⁴ ≤ ζ` and the (GE) bounds at
  `w = ζ/(6Bβ²)` give `p log₂|St| ≥ ζ²/(16 ln2 C β² Γ (ζ + 204 N Nt β⁴))`.

Proof plan.
* `stream_cert`: `gstream_transcript M order (runBlk order ℓ) p` gives `H`, `g`; event `A' = {t | M.accept (g t)}`,
  `M.accSet order p = H ⁻¹' A'`. Apply `hWB R _ (runBlk order ℓ) _ H A'` with: fibres measurable
  (`transcript_fiber_meas`), `RectRel` (from `gstream_transcript`), block energy
  `∑_{j ∈ Rᶜ, blk j = b} s² ≤ card · β² ≤ ℓ β² ≤ 1` (`runBlk_card_le`, `hcoord`, `Finset.card_le_card` of the filter
  of `Rᶜ` into the filter of `univ`). Then bound the three terms: `log |T| = p (sw + 1) log|St|`
  (`Fintype.card_fun`, `Fintype.card_fin`, `Real.log_pow`) `≤ p (1 + N/ℓ) log|St|` (`runBlk_switches`,
  `order_length_eq_card`, `Real.log_nonneg` since `|St| ≥ 1`), multiplied by `8Λ ≥ 0`;
  `V4G ≤ ℓβ² · Nt β²` pointwise (`∑_b x_b² ≤ (max_b x_b) ∑_b x_b`, `∑_b ∑_{j∈Rᶜ, blk=b} s² ≤ ∑_j s²`
  by `Finset.sum_fiberwise`), integrated (`integral_mono_of_nonneg`, constant).
* `stream_ell`: `x = ζ/(102 Nt β⁴) ≥ 1`; `⌊x⌋₊ ≥ 1` (`Nat.one_le_floor_iff`), `⌊x⌋₊ ≥ x/2` (`Nat.lt_floor_add_one`,
  `x ≥ 1`), `⌊x⌋₊ ≤ x` (`Nat.floor_le`) gives `17 ℓ Nt β⁴ ≤ 17ζ/102 = ζ/6` and `ℓβ² ≤ ζ/(102 Nt β²) ≤ 1/204` via `htotζ`.
* `stream_of_cert`: `stream_alg` with `pS = q`, `H = q (1 + N/ℓ) log 2`, after rewriting `ρ ≤ (2Bw+1)β²`.
* `gauss_streaming`: `avgKL_le_total` (with `htot`) and `accSet_meas` give `ζ ≤ Nt β²/2`; `stream_ell`; `stream_cert`
  with `Λ = Cβ²(1 + 12B/(l3 w²))`; `Real.log (card St) = Real.log 2 * Real.logb 2 (card St)`
  (`Real.log_div_log`, `Real.logb`); `stream_of_cert`.
-/

open MeasureTheory Finset

namespace GwExponent.Algebra

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] (μ : Measure Θ)
  [IsProbabilityMeasure μ] (s : Θ → ι → ℝ)

/-- A nonnegative `x ≤ c` satisfies `x² ≤ c x`. -/
private lemma sq_le_mul_of_le_of_nonneg {x c : ℝ} (h0 : 0 ≤ x) (h : x ≤ c) : x ^ 2 ≤ c * x := by
  nlinarith

/-- GE Lemma 3.1' with the transcript-size bound of the simulation. -/
theorem stream_cert (hWB : WeakBlockGauss μ s) {β Nt : ℝ} (hcoord : ∀ θ j, s θ j ^ 2 ≤ β ^ 2)
    (htot : ∀ θ, ∑ j, s θ j ^ 2 ≤ Nt * β ^ 2) (R : Finset ι) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : SepConst μ s R Λ) {St : Type} [Fintype St] [DecidableEq St] (M : GMachine ι ℝ St)
    (hM : M.MeasSteps) (order : List ι) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) (p : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓβ : (ℓ : ℝ) * β ^ 2 ≤ 1) :
    avgKL μ s (M.accSet order p) ≤ rhoG μ s R / 2 +
      8 * Λ * (p * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log (Fintype.card St)) +
      17 * ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) := by
  classical
  obtain ⟨H, hRect, hH, g, hg⟩ := gstream_transcript M order (runBlk order ℓ) p
  -- every run block carries energy at most `ℓ β² ≤ 1`
  have hblock : ∀ θ (b : Fin (order.length + 1)),
      ∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2 ≤ (ℓ : ℝ) * β ^ 2 := by
    intro θ b
    have hsum := Finset.sum_le_card_nsmul (Rᶜ.filter (fun j => runBlk order ℓ j = b))
      (fun j => s θ j ^ 2) (β ^ 2) (fun j _ => hcoord θ j)
    rw [nsmul_eq_mul] at hsum
    have hc := runBlk_card_le order hnd hcov hℓ b
    have hsub : (Rᶜ.filter (fun j => runBlk order ℓ j = b)).card ≤
        (Finset.univ.filter (fun j => runBlk order ℓ j = b)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hcard : ((Rᶜ.filter (fun j => runBlk order ℓ j = b)).card : ℝ) ≤ ℓ := by
      exact_mod_cast hsub.trans hc
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg β))
  have hbl : ∀ θ (b : Fin (order.length + 1)),
      ∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2 ≤ 1 :=
    fun θ b => (hblock θ b).trans hℓβ
  -- the transcript bound of the weak-block hypothesis
  have key := hWB R (Fin (order.length + 1)) (runBlk order ℓ) _ H {t | M.accept (g t) = true}
    (fun t => transcript_fiber_meas M hM H hH t) (hRect R) hbl Λ hΛ0 hΛ
  have hset : M.accSet order p = H ⁻¹' {t | M.accept (g t) = true} := by
    ext x
    simp only [GMachine.accSet, Set.mem_ofPred_eq, Set.mem_preimage, hg]
  rw [← hset] at key
  -- the log of the transcript size
  have hcardT : Real.log ((Fintype.card (Fin (p * (GwExponent.Streaming.switches (runBlk order ℓ) order + 1)) →
      St) : ℕ) : ℝ) = ((p * (GwExponent.Streaming.switches (runBlk order ℓ) order + 1) : ℕ) : ℝ) *
        Real.log ((Fintype.card St : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hsw : ((GwExponent.Streaming.switches (runBlk order ℓ) order : ℕ) : ℝ) ≤
      (Fintype.card ι : ℝ) / ℓ := by
    have h := runBlk_switches order hnd hℓ
    have hl : ((order.length : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
      rw [order_length_eq_card order hnd hcov]
    exact h.trans (le_of_eq (by rw [hl]))
  have hSt : (1 : ℝ) ≤ ((Fintype.card St : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨M.init⟩)
  have hlogSt : 0 ≤ Real.log ((Fintype.card St : ℕ) : ℝ) := Real.log_nonneg hSt
  have hlogbound : ((p * (GwExponent.Streaming.switches (runBlk order ℓ) order + 1) : ℕ) : ℝ) *
      Real.log ((Fintype.card St : ℕ) : ℝ) ≤
      (p : ℝ) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log ((Fintype.card St : ℕ) : ℝ) := by
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hcast : ((p * (GwExponent.Streaming.switches (runBlk order ℓ) order + 1) : ℕ) : ℝ) =
        (p : ℝ) * ((GwExponent.Streaming.switches (runBlk order ℓ) order : ℝ) + 1) := by
      push_cast
      ring
    rw [hcast]
    have h1 : ((GwExponent.Streaming.switches (runBlk order ℓ) order : ℕ) : ℝ) + 1 ≤
        1 + (Fintype.card ι : ℝ) / ℓ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) hlogSt
  have hlog8 : 8 * Λ * (((p * (GwExponent.Streaming.switches (runBlk order ℓ) order + 1) : ℕ) : ℝ) *
      Real.log ((Fintype.card St : ℕ) : ℝ)) ≤
      8 * Λ * ((p : ℝ) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log ((Fintype.card St : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogbound (by positivity)
  -- the energy term `V₄`
  have hV4 : V4G μ s R (runBlk order ℓ) ≤ ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) := by
    unfold V4G
    have hpt : ∀ θ, ∑ b, (∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2) ^ 2 ≤
        ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) := by
      intro θ
      have hsum : ∑ b, ∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2 =
          ∑ j ∈ Rᶜ, s θ j ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ _) _
      have hle : ∑ j ∈ Rᶜ, s θ j ^ 2 ≤ Nt * β ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg (s θ j))).trans (htot θ)
      calc ∑ b, (∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2) ^ 2
          ≤ ∑ b, ((ℓ : ℝ) * β ^ 2) * ∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2 :=
            Finset.sum_le_sum fun b _ =>
              sq_le_mul_of_le_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (hblock θ b)
        _ = ((ℓ : ℝ) * β ^ 2) * ∑ b, ∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2 := by
            rw [Finset.mul_sum]
        _ = ((ℓ : ℝ) * β ^ 2) * ∑ j ∈ Rᶜ, s θ j ^ 2 := by rw [hsum]
        _ ≤ ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    calc ∫ θ, ∑ b, (∑ j ∈ Rᶜ.filter (fun j => runBlk order ℓ j = b), s θ j ^ 2) ^ 2 ∂μ
        ≤ ∫ _θ, ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ =>
            Finset.sum_nonneg fun b _ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) := by simp
  have h17 : 17 * V4G μ s R (runBlk order ℓ) ≤ 17 * (((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2)) :=
    mul_le_mul_of_nonneg_left hV4 (by norm_num)
  rw [hcardT] at key
  linarith [key, hlog8, h17]

theorem stream_ell {ζ β Nt : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hNt : 0 < Nt)
    (h102 : 102 * Nt * β ^ 4 ≤ ζ) (htotζ : ζ ≤ Nt * β ^ 2 / 2) {ℓ : ℕ}
    (hℓdef : ℓ = ⌊ζ / (102 * Nt * β ^ 4)⌋₊) :
    1 ≤ ℓ ∧ ζ / (204 * Nt * β ^ 4) ≤ ℓ ∧ 17 * (ℓ : ℝ) * Nt * β ^ 4 ≤ ζ / 6 ∧ (ℓ : ℝ) * β ^ 2 ≤ 1 := by
  -- `x = ζ / (102 Nt β⁴) ≥ 1` and `ℓ = ⌊x⌋₊`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ζ / (102 * Nt * β ^ 4) := ⟨_, rfl⟩
  have hden : 0 < 102 * Nt * β ^ 4 := by positivity
  have hxmul : x * (102 * Nt * β ^ 4) = ζ := by
    rw [hx]
    exact div_mul_cancel₀ ζ hden.ne'
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact (one_le_div hden).mpr h102
  rw [← hx] at hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    exact (Nat.one_le_floor_iff x).mpr hx1
  have hℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓx : (ℓ : ℝ) ≤ x := by
    rw [hℓdef]
    exact Nat.floor_le (by linarith)
  have hxℓ : x < (ℓ : ℝ) + 1 := by
    rw [hℓdef]
    exact Nat.lt_floor_add_one x
  have hA : ζ / (204 * Nt * β ^ 4) = x / 2 := by
    rw [hx, div_div, show (204 : ℝ) * Nt * β ^ 4 = 102 * Nt * β ^ 4 * 2 by ring]
  refine ⟨hℓ1, ?_, ?_, ?_⟩
  · rw [hA]
    linarith
  · have h1 : (ℓ : ℝ) * (Nt * β ^ 4) ≤ x * (Nt * β ^ 4) :=
      mul_le_mul_of_nonneg_right hℓx (by positivity)
    linarith [h1, hxmul]
  · -- `x β² · 102 Nt β² = ζ ≤ Nt β² / 2` gives `x β² ≤ 1/204`
    have hNβ : 0 < Nt * β ^ 2 := by positivity
    have h2 : x * β ^ 2 * 102 * (Nt * β ^ 2) = ζ := by
      calc x * β ^ 2 * 102 * (Nt * β ^ 2) = x * (102 * Nt * β ^ 4) := by ring
        _ = ζ := hxmul
    have h3 : x * β ^ 2 * 102 * (Nt * β ^ 2) ≤ 1 / 2 * (Nt * β ^ 2) := by
      linarith [h2, htotζ]
    have h4 : x * β ^ 2 * 102 ≤ 1 / 2 := le_of_mul_le_mul_right h3 hNβ
    have h5 : (ℓ : ℝ) * β ^ 2 ≤ x * β ^ 2 := mul_le_mul_of_nonneg_right hℓx (sq_nonneg β)
    linarith [h4, h5]

theorem stream_of_cert {ζ β C B l3 Nt N w ρ q : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hC : 0 < C)
    (hB : 0 < B) (hl3 : 0 < l3) (hNt : 0 < Nt) (hN : 0 ≤ N) (hw : w = ζ / (6 * B * β ^ 2))
    (hβζ : β ^ 2 ≤ ζ / 3) (h102 : 102 * Nt * β ^ 4 ≤ ζ) (htotζ : ζ ≤ Nt * β ^ 2 / 2) {ℓ : ℕ}
    (hℓdef : ℓ = ⌊ζ / (102 * Nt * β ^ 4)⌋₊) (hρ : ρ ≤ (2 * B * w + 1) * β ^ 2)
    (hcert : ζ ≤ ρ / 2 + 8 * (C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
      (q * (1 + N / ℓ) * Real.log 2) + 17 * ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2)) :
    ζ ^ 2 / (16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * N * Nt * β ^ 4)) ≤ q := by
  obtain ⟨hℓ1, hlo, hhi, hβℓ⟩ := stream_ell hζ hβ hNt h102 htotζ hℓdef
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have h17 : 17 * ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) = 17 * (ℓ : ℝ) * Nt * β ^ 4 := by ring
  -- the certificate in the form of `stream_alg`, with `ρ` replaced by its bound
  have hcert' : ζ ≤ (2 * B * (ζ / (6 * B * β ^ 2)) + 1) * β ^ 2 / 2 +
      8 * (C * β ^ 2 * (1 + 12 * B / (l3 * (ζ / (6 * B * β ^ 2)) ^ 2))) *
        (q * (1 + N / ℓ) * Real.log 2) + 17 * (ℓ : ℝ) * Nt * β ^ 4 := by
    subst hw
    linarith [hcert, hρ, h17]
  have hH : q * (1 + N / ℓ) * Real.log 2 ≤ Real.log 2 * q * (1 + N / ℓ) := le_of_eq (by ring)
  exact stream_alg (H := q * (1 + N / ℓ) * Real.log 2) (pS := q) (ℓ := (ℓ : ℝ)) hζ hβ hC hB hl3 hNt hN
    hℓpos hβζ (by linarith [hcert']) hlo hhi hH

/-- **GE Thm 3.3 (Gaussian streaming theorem), generic form.** -/
theorem gauss_streaming (hWB : WeakBlockGauss μ s) {ζ β C B l3 Nt w : ℝ} (hζ : 0 < ζ) (hβ : 0 < β)
    (hC : 0 < C) (hB : 0 < B) (hl3 : 0 < l3) (hNt : 0 < Nt) (hw : w = ζ / (6 * B * β ^ 2))
    (R : Finset ι) (hρ : rhoG μ s R ≤ (2 * B * w + 1) * β ^ 2)
    (hΛ : SepConst μ s R (C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))))
    (hcoord : ∀ θ j, s θ j ^ 2 ≤ β ^ 2) (htot : ∀ θ, ∑ j, s θ j ^ 2 ≤ Nt * β ^ 2)
    (hβζ : β ^ 2 ≤ ζ / 3) (h102 : 102 * Nt * β ^ 4 ≤ ζ)
    {St : Type} [Fintype St] [DecidableEq St] (M : GMachine ι ℝ St) (hM : M.MeasSteps)
    (order : List ι) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) (p : ℕ)
    (hζA : ζ ≤ avgKL μ s (M.accSet order p)) :
    ζ ^ 2 / (16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * (Fintype.card ι : ℝ) * Nt * β ^ 4)) ≤ p * Real.logb 2 (Fintype.card St) := by
  -- data processing (`avgKL_le_total`) bounds `ζ ≤ avgKL ≤ Nt β²/2`
  have htotζ : ζ ≤ Nt * β ^ 2 / 2 := hζA.trans (avgKL_le_total μ s hWB htot _ (accSet_meas M hM order p))
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = ⌊ζ / (102 * Nt * β ^ 4)⌋₊ := ⟨_, rfl⟩
  obtain ⟨hℓ1, -, -, hβℓ⟩ := stream_ell hζ hβ hNt h102 htotζ hℓdef
  have hΛ0 : 0 ≤ C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2)) := by positivity
  have hcert := stream_cert μ s hWB hcoord htot R hΛ0 hΛ M hM order hnd hcov p hℓ1 hβℓ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogSt : Real.log ((Fintype.card St : ℕ) : ℝ) =
      Real.log 2 * Real.logb 2 ((Fintype.card St : ℕ) : ℝ) := by
    rw [Real.logb]
    field_simp
  have e : 8 * (C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
      ((p : ℝ) * Real.logb 2 ((Fintype.card St : ℕ) : ℝ) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log 2) =
      8 * (C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
        ((p : ℝ) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log ((Fintype.card St : ℕ) : ℝ)) := by
    rw [hlogSt]
    ring
  have hcert_full : ζ ≤ rhoG μ s R / 2 +
      8 * (C * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) *
        (((p : ℝ) * Real.logb 2 ((Fintype.card St : ℕ) : ℝ)) * (1 + (Fintype.card ι : ℝ) / ℓ) * Real.log 2) +
      17 * ((ℓ : ℝ) * β ^ 2) * (Nt * β ^ 2) := by
    linarith [hζA, hcert, e]
  exact stream_of_cert hζ hβ hC hB hl3 hNt (Nat.cast_nonneg _) hw hβζ h102 htotζ hℓdef hρ hcert_full

end GwExponent.Algebra

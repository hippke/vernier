-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeChernoff
import GwExponent.Algebra.Unconditional

/-!
# Matched-filter threshold tests are footprinted (package `PipeMFFoot`)

Source: COMPOSE.md Prop. 2.8 (b), `ROUTING.md` "Actual matched-filter counts": a test `⟨w, X⟩ ≥ t` with
`‖w‖ = 1`; exceptional set `|⟨w, μ_θ⟩| > τ` (ROUTING: `τ = 1/log n`) of mass `≤ C h¹⁶ L¹⁶ / n²` via the frame bound on
`w^{⊗8}`; off it, Hoeffding gives pass probability `≤ (1 + o(1)) exp(-t²/2)`.

Statements.
* `mf_mass`: `FrameBound μ 8 K₈`, `‖w‖² ≤ 1`, `τ > 0` ⟹ `|{θ : τ < |⟨w, μ_θ⟩|}| / |Θ| ≤ K₈ / τ¹⁶`.
* `mf_isFootprint`: with `|μ| ≤ 1` and `τ ≤ t`, the test is footprinted at rate `q = exp(-t²/2)` with
  `ε = exp(t τ) - 1`, `ξ = 0`, exceptional set as above.
* `chirp_mf_isFootprint`: chirp instance, `K₈ = 729 Cbox8 h¹⁶/m⁶` (`chirp_frame_uncond`), `|chirpMean| ≤ 1` from
  `h² ≤ m³` (`chirp_abs_le`). No hypothesis on the chirp.
Deviation: the rate is `exp(-t²/2)`, not the null pass probability `p` (as the notes say); the matched filter
needs no lift or rank assumption. The relative error `ε = e^{tτ} - 1` is `o(1)` for `t ≤ C √L`, `τ = 1/L`.

Proof plan.
* `mf_mass`: `FrameBound` with `c v = ∏_t w (v t)` (`v : Fin 8 → ι`): `∑_v c v ∏_t μ θ (v t) = ⟨w, μ_θ⟩⁸`
  (`Finset.prod_univ_sum` read backwards, `Finset.prod_mul_distrib`, `Finset.prod_const`), `∑_v c v² = ‖w‖¹⁶ ≤ 1`
  (same identity with `w²`). So `E_θ ⟨w, μ_θ⟩¹⁶ ≤ K₈`. Markov: `1[τ < |x|] ≤ x¹⁶/τ¹⁶` (`pow_le_pow_left₀`,
  `|x|¹⁶ = x¹⁶` by `Even.pow_abs`); `Finset.card_filter`, `Finset.sum_boole`.
* `mf_isFootprint`: for `θ ∉ E`, `⟨w, μ_θ⟩ ≤ |⟨w, μ_θ⟩| ≤ τ ≤ t`; `prodLaw_lin_tail` gives
  `≤ exp(-(t - ⟨w,μ⟩)²/2) ≤ exp(-(t - τ)²/2)` (`t - ⟨w,μ⟩ ≥ t - τ ≥ 0`, `pow_le_pow_left₀`)
  `= exp(-t²/2) exp(tτ - τ²/2) ≤ exp(tτ) exp(-t²/2)`. Sum with weights `1/|Θ|` over `θ ∉ E`: at most `#(θ∉E)/|Θ| ≤ 1`
  times that (`Finset.sum_le_card_nsmul`); `1 + (e^{tτ} - 1) = e^{tτ}`.
* `chirp_mf_isFootprint`: `mf_isFootprint` with `chirp_frame_uncond m hm h 8 le_rfl` (`2 * 8 = 16`), `Cbox8 ≥ 0`,
  `|chirpMean| ≤ |h|/√(m³) ≤ 1` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq_eq_abs`, `div_le_one`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Exceptional set of a matched filter. -/
noncomputable def mfBad (μ : Θ → ι → ℝ) (w : ι → ℝ) (τ : ℝ) : Finset Θ :=
  univ.filter (fun θ => τ < |∑ i, w i * μ θ i|)

/-- The matched-filter threshold test `⟨w, sgn x⟩ ≥ t`. -/
noncomputable def mfTest (w : ι → ℝ) (t : ℝ) (x : ι → Bool) : Bool := decide (t ≤ ∑ i, w i * sgn (x i))

/-- Tensor power of a linear form: `∑_{v : Fin j → ι} (∏_t w (v t)) ∏_t μ (v t) = (⟨w, μ⟩)^j`. -/
private lemma mf_tensor_sum (μ : Θ → ι → ℝ) (w : ι → ℝ) (θ : Θ) (j : ℕ) :
    ∑ v : Fin j → ι, (∏ t, w (v t)) * ∏ t, μ θ (v t) = (∑ i, w i * μ θ i) ^ j := by
  have h1 : (∑ i, w i * μ θ i) ^ j = ∏ _t : Fin j, ∑ i, w i * μ θ i := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [h1, Fintype.prod_sum (fun (_ : Fin j) (i : ι) => w i * μ θ i)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.prod_mul_distrib]

/-- Squared tensor weights: `∑_{v : Fin j → ι} (∏_t w (v t))² = (‖w‖²)^j`. -/
private lemma mf_tensor_sq_sum (w : ι → ℝ) (j : ℕ) :
    ∑ v : Fin j → ι, (∏ t, w (v t)) ^ 2 = (∑ i, w i ^ 2) ^ j := by
  have h1 : (∑ i, w i ^ 2) ^ j = ∏ _t : Fin j, ∑ i, w i ^ 2 := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [h1, Fintype.prod_sum (fun (_ : Fin j) (i : ι) => w i ^ 2)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.prod_pow]

/-- Mass of the exceptional set, Markov on the eighth-order moment: `E_θ ⟨w, μ_θ⟩¹⁶ ≤ K₈`. -/
private lemma mf_moment16 (μ : Θ → ι → ℝ) {K8 : ℝ} (hF8 : FrameBound μ 8 K8) (hK8 : 0 ≤ K8)
    (w : ι → ℝ) (hw : ∑ i, w i ^ 2 ≤ 1) :
    eθ (fun θ => (∑ i, w i * μ θ i) ^ 16) ≤ K8 := by
  have h : eθ (fun θ => (∑ v : Fin 8 → ι, (fun v : Fin 8 → ι => ∏ t, w (v t)) v * ∏ t, μ θ (v t)) ^ 2) ≤
      K8 * ∑ v : Fin 8 → ι, (fun v : Fin 8 → ι => ∏ t, w (v t)) v ^ 2 := hF8 (fun v => ∏ t, w (v t))
  have e1 : eθ (fun θ => (∑ i, w i * μ θ i) ^ 16) =
      eθ (fun θ => (∑ v : Fin 8 → ι, (∏ t, w (v t)) * ∏ t, μ θ (v t)) ^ 2) := by
    unfold eθ
    congr 1
    exact Finset.sum_congr rfl (fun θ _ => by
      show (∑ i, w i * μ θ i) ^ 16 = (∑ v : Fin 8 → ι, (∏ t, w (v t)) * ∏ t, μ θ (v t)) ^ 2
      rw [mf_tensor_sum]
      ring)
  have hsq : ∑ v : Fin 8 → ι, (∏ t, w (v t)) ^ 2 ≤ 1 := by
    rw [mf_tensor_sq_sum]
    exact pow_le_one₀ (Finset.sum_nonneg (fun i _ => sq_nonneg (w i))) hw
  rw [e1]
  calc _ ≤ K8 * ∑ v : Fin 8 → ι, (∏ t, w (v t)) ^ 2 := h
    _ ≤ K8 * 1 := mul_le_mul_of_nonneg_left hsq hK8
    _ = K8 := mul_one K8

theorem mf_mass (μ : Θ → ι → ℝ) {K8 : ℝ} (hF8 : FrameBound μ 8 K8) (hK8 : 0 ≤ K8)
    (w : ι → ℝ) (hw : ∑ i, w i ^ 2 ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    mass (uniformPrior Θ) (mfBad μ w τ) ≤ K8 / τ ^ 16 := by
  have hτ16 : 0 < τ ^ 16 := pow_pos hτ 16
  have hρeq : ∀ θ : Θ, uniformPrior Θ θ = 1 / (Fintype.card Θ : ℝ) := fun θ => rfl
  have hρ : ∀ θ : Θ, 0 ≤ uniformPrior Θ θ := fun θ => by
    rw [hρeq]; positivity
  -- pointwise: the indicator of the exceptional set is at most the 16th moment over τ¹⁶
  have hpt : ∀ θ : Θ, (if τ < |∑ i, w i * μ θ i| then uniformPrior Θ θ else 0) ≤
      ((∑ i, w i * μ θ i) ^ 16 / τ ^ 16) * uniformPrior Θ θ := by
    intro θ
    split_ifs with h
    · apply le_mul_of_one_le_left (hρ θ)
      rw [le_div_iff₀ hτ16, one_mul]
      have h16 : τ ^ 16 ≤ |∑ i, w i * μ θ i| ^ 16 := pow_le_pow_left₀ hτ.le h.le 16
      rwa [Even.pow_abs (by decide : Even 16)] at h16
    · exact mul_nonneg (div_nonneg (by positivity) hτ16.le) (hρ θ)
  have hE := mf_moment16 μ hF8 hK8 w hw
  have hρsum : ∑ θ : Θ, (∑ i, w i * μ θ i) ^ 16 * uniformPrior Θ θ =
      eθ (fun θ => (∑ i, w i * μ θ i) ^ 16) := by
    simp only [hρeq, eθ]
    rw [← Finset.sum_mul, mul_one_div]
  unfold mass mfBad
  rw [Finset.sum_filter]
  calc ∑ θ : Θ, (if τ < |∑ i, w i * μ θ i| then uniformPrior Θ θ else 0)
      ≤ ∑ θ : Θ, ((∑ i, w i * μ θ i) ^ 16 / τ ^ 16) * uniformPrior Θ θ :=
        Finset.sum_le_sum (fun θ _ => hpt θ)
    _ = (∑ θ : Θ, (∑ i, w i * μ θ i) ^ 16 * uniformPrior Θ θ) / τ ^ 16 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun θ _ => by ring)
    _ = eθ (fun θ => (∑ i, w i * μ θ i) ^ 16) / τ ^ 16 := by rw [hρsum]
    _ ≤ K8 / τ ^ 16 := by gcongr

theorem mf_isFootprint (μ : Θ → ι → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) (w : ι → ℝ)
    (hw : ∑ i, w i ^ 2 ≤ 1) {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) (mfTest w t) (mfBad μ w τ)
      (Real.exp (-t ^ 2 / 2)) (Real.exp (t * τ) - 1) 0 := by
  have hρ : ∀ θ : Θ, 0 ≤ uniformPrior Θ θ := fun θ => by
    show (0 : ℝ) ≤ 1 / (Fintype.card Θ : ℝ)
    positivity
  have hsumρ : ∑ θ : Θ, uniformPrior Θ θ ≤ 1 := by
    show ∑ _θ : Θ, (1 / (Fintype.card Θ : ℝ)) ≤ 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hc : (Fintype.card Θ : ℝ) = 0
    · simp [hc]
    · rw [mul_one_div_cancel hc]
  have hB0 : 0 ≤ Real.exp (t * τ) * Real.exp (-t ^ 2 / 2) := by positivity
  -- pointwise off the exceptional set: the planted pass probability is at most `e^{tτ} e^{-t²/2}`
  have hterm : ∀ θ ∈ univ.filter (fun θ => θ ∉ mfBad μ w τ),
      uniformPrior Θ θ * evProb (prodLaw (μ θ)) (mfTest w t) ≤
        uniformPrior Θ θ * (Real.exp (t * τ) * Real.exp (-t ^ 2 / 2)) := by
    intro θ hθ
    have hnot : ¬ τ < |∑ i, w i * μ θ i| := fun h =>
      (Finset.mem_filter.mp hθ).2 (by unfold mfBad; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hSτ : ∑ i, w i * μ θ i ≤ τ := (le_abs_self _).trans (not_lt.mp hnot)
    have hSt : ∑ i, w i * μ θ i ≤ t := hSτ.trans hτt
    have hT : evProb (prodLaw (μ θ)) (mfTest w t) ≤ Real.exp (-(t - ∑ i, w i * μ θ i) ^ 2 / 2) :=
      prodLaw_lin_tail (μ θ) w (hμ θ) hw t hSt
    have hexp : Real.exp (-(t - ∑ i, w i * μ θ i) ^ 2 / 2) ≤ Real.exp (t * τ) * Real.exp (-t ^ 2 / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hSτ) (by linarith : (0 : ℝ) ≤ 2 * t - ∑ i, w i * μ θ i - τ),
        sq_nonneg τ]
    exact mul_le_mul_of_nonneg_left (hT.trans hexp) (hρ θ)
  have hsum1 : ∑ θ ∈ univ.filter (fun θ => θ ∉ mfBad μ w τ), uniformPrior Θ θ * evProb (prodLaw (μ θ)) (mfTest w t)
      ≤ ∑ θ ∈ univ.filter (fun θ => θ ∉ mfBad μ w τ), uniformPrior Θ θ * (Real.exp (t * τ) * Real.exp (-t ^ 2 / 2)) :=
    Finset.sum_le_sum hterm
  have hsum2 : ∑ θ ∈ univ.filter (fun θ => θ ∉ mfBad μ w τ), uniformPrior Θ θ * (Real.exp (t * τ) * Real.exp (-t ^ 2 / 2))
      ≤ ∑ θ : Θ, uniformPrior Θ θ * (Real.exp (t * τ) * Real.exp (-t ^ 2 / 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun θ _ _ => mul_nonneg (hρ θ) hB0)
  have hsum3 : ∑ θ : Θ, uniformPrior Θ θ * (Real.exp (t * τ) * Real.exp (-t ^ 2 / 2)) ≤
      Real.exp (t * τ) * Real.exp (-t ^ 2 / 2) := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hB0 hsumρ
  unfold IsFootprint
  have e : (1 + (Real.exp (t * τ) - 1)) * Real.exp (-t ^ 2 / 2) + 0 =
      Real.exp (t * τ) * Real.exp (-t ^ 2 / 2) := by ring
  rw [e]
  exact hsum1.trans (hsum2.trans hsum3)

theorem chirp_mf_isFootprint (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3)
    (w : CIdx m → ℝ) (hw : ∑ i, w i ^ 2 ≤ 1) {τ t : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t) :
    mass (uniformPrior (Label m)) (mfBad (chirpMean m h) w τ) ≤
        729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 / τ ^ 16 ∧
      IsFootprint (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) (mfTest w t)
        (mfBad (chirpMean m h) w τ) (Real.exp (-t ^ 2 / 2)) (Real.exp (t * τ) - 1) 0 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- eighth-order frame bound of the chirp (`2 * 8 = 16`)
  have hF8 : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  have hK8 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  -- chirp means are at most one in absolute value, from `h² ≤ m³`
  have hμ : ∀ θ i, |chirpMean m h θ i| ≤ 1 := by
    intro θ i
    refine (chirp_abs_le m hm h θ i).trans ?_
    have hs : 0 < Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hh
  exact ⟨mf_mass (chirpMean m h) hF8 hK8 w hw hτ,
    mf_isFootprint (chirpMean m h) hμ w hw hτ.le hτt⟩

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBMain

/-!
# Relative footprints of ordered-lift and ROABP tests, no hypothesis (package `BBPipeFoot`, part BB)

Source: COMPOSE.md Prop. 2.8 (a), ROUTING.md (individual test estimate). Upgrades `PipeFootInst.roabp_isFootprint`
and `chirp_roabp_isFootprint` (additive error `c √p`) to the notes' **relative** form, with `LevelBound`
discharged by `levelBound_indicator`:
* `roabp_isFootprint_hc`: footprint at rate `p = P₀(T)` with `ε = hcEps Klow L τ s` and
  `ξ = ε τ + 16 (max 1 √H)⁷ η^{⌊s/8⌋} √p`, exceptional mass `≤ K₈ (#V + 1)/η²`; any `L ≥ 1`, `τ > 0`.
* `chirp_roabp_isFootprint_hc`: the chirp instance (no hypothesis on the chirp), `Klow j = 260 h²/m · (h²)^{j-1}`,
  `K₈ = 729 Cbox8 h¹⁶/m⁶`, `H = h²`.

Proof plan.
* `roabp_isFootprint_hc`: follow the proof of `roabp_isFootprint` (PipeFootInst plan), but call
  `lift_isFootprint_rel` instead of `lift_isFootprint`, with `A j = L^{j/2} τ^{-1/(L+1)}` and
  `hlev := levelBound_indicator hL hτ T s`. Instantiation: `g = sortedLift P.pos P.cubeFun`, `D = card ι`, `k0 = 1`
  (`ROABP.pos_injective`, `sortedLift_supported`, `sortedLift_isLift` with `hT` rewriting `cubeFun` as `1[T]`),
  `G = √p` (`scaleLen 1 g = g` by `funext`/`one_pow`/`div_one`; `normSqUpTo = nullVar` by `sortedLift_normSq`;
  `nullVar f ≤ E₀ f² = E₀ f = p` since `f² = f`), mass via `ROABP.hankelRank_le` (`hankelRank g ≤ #V + 1`,
  `div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_left`), `1 ^ 16 = 1`, `max 1 (1 * √H) = max 1 √H`.
  The error terms match `hcEps` by `unfold hcEps` (`rfl` up to beta).
  NOTE: if `roabp_isFootprint` has been proved, copy its proof and change the two lines above.
* `chirp_roabp_isFootprint_hc`: `roabp_isFootprint_hc` with `K₈` from `chirp_frame_uncond m hm h 8`
  (`2 * 8 = 16`), `Klow` from `frame_of_oneSlot (chirp_oneSlot m hm h) (fun θ => (chirp_normSq m hm h θ).le)`
  (as in `chirp_roabp_isFootprint`), `H = h²` (`chirp_normSq`), `√(h²) = h` (`Real.sqrt_sq hh`), `div_div`
  rearrangement of the mass bound as in `chirp_roabp_isFootprint`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- An event's probability is the expectation of its indicator (copy of the `PipeFootInst` helper). -/
private lemma bbpf_evProb_eq_expect (P : (ι → Bool) → ℝ) (T : (ι → Bool) → Bool) :
    evProb P T = GwExponent.Streaming.expect P (fun x => if T x then (1 : ℝ) else 0) := by
  unfold evProb GwExponent.Streaming.expect
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : T x = true <;> simp [hx]

/-- The null variance of a Boolean indicator is at most its null pass probability (`f² = f`). -/
private lemma bbpf_nullVar_le (T : (ι → Bool) → Bool) :
    nullVar (fun x => if T x then (1 : ℝ) else 0) ≤ evProb nullLaw T := by
  have hE : GwExponent.Streaming.expect nullLaw (fun x => if T x then (1 : ℝ) else 0) =
      evProb nullLaw T :=
    (bbpf_evProb_eq_expect nullLaw T).symm
  have h2 : GwExponent.Streaming.expect nullLaw (fun x => (if T x then (1 : ℝ) else 0) ^ 2) =
      evProb nullLaw T := by
    rw [← hE]
    unfold GwExponent.Streaming.expect
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T x = true <;> simp [hx]
  simp only [nullVar]
  rw [h2, hE]
  linarith [sq_nonneg (evProb nullLaw T)]

theorem roabp_isFootprint_hc {V : Type*} [Fintype V] [DecidableEq V] (μ : Θ → ι → ℝ)
    (T : (ι → Bool) → Bool) (P : ROABP ι V) (hP : P.WF)
    (hT : ∀ x, P.cubeFun x = if T x then (1 : ℝ) else 0) {H K8 η : ℝ}
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j))
    {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ E : Finset Θ, mass (uniformPrior Θ) E ≤ K8 * ((Fintype.card V : ℝ) + 1) / η ^ 2 ∧
      IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) T E (evProb nullLaw T)
        (hcEps Klow L τ s)
        (hcEps Klow L τ s * τ +
          16 * (max 1 (Real.sqrt H)) ^ 7 * η ^ (s / 8) * Real.sqrt (evProb nullLaw T)) := by
  have hpos := ROABP.pos_injective P hP
  have hc : P.cubeFun = fun x => if T x then (1 : ℝ) else 0 := funext hT
  have hlift : IsLift (fun x => if T x then (1 : ℝ) else 0) (sortedLift P.pos P.cubeFun) :=
    Eq.mp (congrArg (fun F => IsLift F (sortedLift P.pos P.cubeFun)) hc)
      (sortedLift_isLift P.pos hpos P.cubeFun)
  have hscale : scaleLen 1 (sortedLift P.pos P.cubeFun) = sortedLift P.pos P.cubeFun := by
    funext I
    simp [scaleLen]
  have hG : Real.sqrt (normSqUpTo (scaleLen 1 (sortedLift P.pos P.cubeFun)) (Fintype.card ι)) ≤
      Real.sqrt (evProb nullLaw T) := by
    rw [hscale, sortedLift_normSq P.pos hpos, hc]
    exact Real.sqrt_le_sqrt (bbpf_nullVar_le T)
  obtain ⟨E, hmass, hfoot⟩ := lift_isFootprint_rel μ T
    (sortedLift P.pos P.cubeFun) (Fintype.card ι) (sortedLift_supported P.pos P.cubeFun) hlift
    (k0 := 1) zero_lt_one hH hH0 hK8 hF8 hG hη0 hη s Klow hlow
    (fun j : ℕ => L ^ ((j : ℝ) / 2) * τ ^ (-(L + 1)⁻¹)) τ (levelBound_indicator hL hτ T s)
  refine ⟨E, ?_, ?_⟩
  · have hr : (hankelRank (sortedLift P.pos P.cubeFun) : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
      exact_mod_cast ROABP.hankelRank_le P hP
    refine hmass.trans ?_
    rw [one_pow, one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK8) (sq_nonneg η)
  · simp only [one_mul] at hfoot
    unfold hcEps
    exact hfoot

theorem chirp_roabp_isFootprint_hc (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : (CIdx m → Bool) → Bool) (P : ROABP (CIdx m) V) (hP : P.WF)
    (hT : ∀ x, P.cubeFun x = if T x then (1 : ℝ) else 0) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ E : Finset (Label m),
      mass (uniformPrior (Label m)) E ≤
        729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card V : ℝ) + 1) / η ^ 2 ∧
      IsFootprint (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) T E
        (evProb nullLaw T)
        (hcEps (fun j => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) L τ s)
        (hcEps (fun j => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) L τ s * τ +
          16 * (max 1 h) ^ 7 * η ^ (s / 8) * Real.sqrt (evProb nullLaw T)) := by
  have hK8 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF8 : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
    have h8 := chirp_frame_uncond m hm h 8 le_rfl
    rw [show 2 * 8 = 16 from rfl] at h8
    exact h8
  have hlow : ∀ j, 1 ≤ j → j < s →
      FrameBound (chirpMean m h) j (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) :=
    fun j hj _ => frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
      (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj
  have hH : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  obtain ⟨E, hmass, hfoot⟩ := roabp_isFootprint_hc (chirpMean m h) T P hP hT hH (sq_nonneg h) hK8 hF8
    hη0 hη s (fun j : ℕ => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) hlow hL hτ
  refine ⟨E, hmass, ?_⟩
  have hsq : Real.sqrt (h ^ 2) = h := Real.sqrt_sq hh
  rw [hsq] at hfoot
  exact hfoot

end GwExponent.Algebra

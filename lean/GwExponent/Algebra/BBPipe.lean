-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBPipeFoot
import GwExponent.Algebra.PipeMain

/-!
# Pipe theorems with the hypercontractive step discharged (part BB, headline)

Source: COMPOSE.md Prop. 2.8 (a), sect. 4.3, Thm 2.1; ROUTING.md. The Pipe skeleton left `LevelBound` as the only
named hypothesis (`PipeFootInst.lift_isFootprint_rel`); `BBMain.levelBound_holds` proves it. No hypothesis remains:
* `lift_isFootprint_hc`: `lift_isFootprint_rel` with `A j = L^{j/2} τ^{-1/(L+1)}`, any `L ≥ 1`, `τ > 0`.
* `chirp_roabp_bank_linear_hc` (sect. 4.3, relative form): for a bank of ROABP tests on the chirp with null pass
  probabilities `α_j`,
  `π - (1 + ε) ∑ α_j - |J| ε τ - c ∑ √α_j ≤ 729 Cbox8 h¹⁶/(m⁶ η²) ∑ (#V_j + 1)`,
  `ε = hcEps (260 h²/m · (h²)^{j-1}) L τ s`, `c = 16 (max 1 h)⁷ η^{⌊s/8⌋}` (the high-degree tail; it carries the
  factor `η^{⌊s/8⌋}`, which is made smaller than any power of `n` by the choice of `s`, as in ROUTING).
* `chirp_stream_roabp_pipeline_hc` (Thm 2.1 + Prop. 2.3 + Prop. 2.8 (a), relative form): streaming front end routing
  a bank of ROABP tests on the same data:
  `P₁(alarm) ≤ (1 + ε) ∑ α_j + |J| ε τ + c ∑ √α_j + streamBound + Γ₀`.

Proof plan.
* `lift_isFootprint_hc`: `lift_isFootprint_rel ... _ _ (levelBound_indicator hL hτ T s)`; the error terms are
  `hcEps Klow L τ s` by `rfl` (`unfold hcEps`).
* `chirp_roabp_bank_linear_hc`: as `chirp_roabp_bank_linear` (PipeAdvantage plan): `choose` the sets from
  `chirp_roabp_isFootprint_hc` for each `j`, `bank_union` with `ε = hcEps …`, `q j = α_j`,
  `ξ j = ε τ + c √α_j`; probability facts `uniformPrior_isProb`, `prodLaw_isProb` (`|chirpMean| ≤ 1` from
  `h² ≤ m³`, `chirp_abs_le`), `nullLaw_isProb`; `∑_j (ε τ + c √α_j) = |J| ε τ + c ∑ √α_j`
  (`Finset.sum_add_distrib`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`, `Finset.mul_sum`);
  mass sum: `Finset.sum_le_sum` and `Finset.mul_sum`, `div_div`; close with `linarith`.
* `chirp_stream_roabp_pipeline_hc`: as `chirp_stream_roabp_pipeline` (PipeMain plan): `pipeline_bound` with the
  footprints of `chirp_roabp_isFootprint_hc` (common `ε`), `hδ` from the mass bounds (`div_div`/`mul_div_assoc`
  rearrangement), `decoupDist ≤ streamBound` from `stream_chirp_decoupled`, and the `ξ`-sum as above.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lift_isFootprint_hc {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (μ : Θ → ι → ℝ) (T : (ι → Bool) → Bool) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift (fun x => if T x then (1 : ℝ) else 0) g)
    {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j))
    {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ E : Finset Θ, mass (uniformPrior Θ) E ≤ k0 ^ 16 * K8 * hankelRank g / η ^ 2 ∧
      IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) T E (evProb nullLaw T)
        (hcEps Klow L τ s)
        (hcEps Klow L τ s * τ + 16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G) := by
  -- the level bound of the indicator supplies `A j = L^{j/2} τ^{-1/(L+1)}`; the error terms are `hcEps` by `rfl`
  exact lift_isFootprint_rel μ T g D hsupp hlift hk0 hH hH0 hK8 hF8 hG hη0 hη s Klow hlow
    (fun j => L ^ ((j : ℝ) / 2) * τ ^ (-(L + 1)⁻¹)) τ (levelBound_indicator hL hτ T s)

/-- **COMPOSE sect. 4.3, relative form**: banks of read-once branching-program tests on the chirp. -/
theorem chirp_roabp_bank_linear_hc (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h) (hh : h ^ 2 ≤ (m : ℝ) ^ 3)
    {J : Type*} [Fintype J] {V : J → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : J → (CIdx m → Bool) → Bool) (Pr : ∀ j, ROABP (CIdx m) (V j)) (hPr : ∀ j, (Pr j).WF)
    (hT : ∀ j x, (Pr j).cubeFun x = if T j x then (1 : ℝ) else 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ) {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ)
    (alarm : (CIdx m → Bool) → Bool) (hor : ∀ x, alarm x = true → ∃ j, T j x = true) :
    plantedProb (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) alarm -
        (1 + hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s) *
          ∑ j, evProb nullLaw (T j) -
        (Fintype.card J : ℝ) * (hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s * τ) -
        16 * (max 1 h) ^ 7 * η ^ (s / 8) * ∑ j, Real.sqrt (evProb nullLaw (T j)) ≤
      729 * (Cbox8 : ℝ) * h ^ 16 / ((m : ℝ) ^ 6 * η ^ 2) * ∑ j, ((Fintype.card (V j) : ℝ) + 1) := by
  have hm0 : 0 < m := hm
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have : Nonempty (Label m) :=
    ⟨((⟨0, hm0⟩ : Fin m), (⟨0, pow_pos hm0 2⟩ : Fin (m ^ 2)), (⟨0, pow_pos hm0 3⟩ : Fin (m ^ 3)))⟩
  -- every chirp coordinate is at most one in absolute value, so the chirp laws are probability vectors
  have hμ : ∀ θ : Label m, ∀ i : CIdx m, |chirpMean m h θ i| ≤ 1 := by
    intro θ i
    refine (chirp_abs_le m hm h θ i).trans ?_
    rw [div_le_one (Real.sqrt_pos.mpr (pow_pos hm' 3))]
    exact Real.abs_le_sqrt hh
  have hPprob : ∀ θ : Label m, IsProb (prodLaw (chirpMean m h θ)) :=
    fun θ => prodLaw_isProb _ (hμ θ)
  -- relative footprints of the bank members, one exceptional set each
  choose E hE hfoot using fun j =>
    chirp_roabp_isFootprint_hc m hm hh0 (T j) (Pr j) (hPr j) (hT j) hη0 hη s hL hτ
  set ε := hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s with hε
  set c : ℝ := 16 * (max 1 h) ^ 7 * η ^ (s / 8) with hc
  have key := bank_union (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ))
    (uniformPrior_isProb (Label m)) hPprob T E (fun j => evProb nullLaw (T j))
    (fun j => ε * τ + c * Real.sqrt (evProb nullLaw (T j))) ε hfoot alarm hor
  have hξ : ∑ j, (ε * τ + c * Real.sqrt (evProb nullLaw (T j))) =
      (Fintype.card J : ℝ) * (ε * τ) + c * ∑ j, Real.sqrt (evProb nullLaw (T j)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hmass : ∑ j, mass (uniformPrior (Label m)) (E j) ≤
      729 * (Cbox8 : ℝ) * h ^ 16 / ((m : ℝ) ^ 6 * η ^ 2) * ∑ j, ((Fintype.card (V j) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    refine (hE j).trans (le_of_eq ?_)
    ring
  beta_reduce at key
  linarith [key, hξ, hmass]

/-- Streaming front end + routed bank of read-once branching-program tests on the chirp problem, same data,
**relative** footprint error (hypercontractivity proved). -/
theorem chirp_stream_roabp_pipeline_hc (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ^ 2 ≤ (m : ℝ) ^ 3 / 4)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ)
    (hblk : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1)
    {St : Type*} [Fintype St] [DecidableEq St] (M : Machine (CIdx m) St) (order : List (CIdx m))
    (p : ℕ) {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)]
    (T : J → (CIdx m → Bool) → Bool) (Pr : ∀ j, ROABP (CIdx m) (V j)) (hPr : ∀ j, (Pr j).WF)
    (hT : ∀ j x, (Pr j).cubeFun x = if T j x then (1 : ℝ) else 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ) {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ)
    (R : St → List Bool → Option J) (N : ℕ)
    (alarm : (CIdx m → Bool) → Bool)
    (hpos : ∀ x, alarm x = true → anyPass R T (M.run order p x) x N = true) :
    plantedProb (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) alarm ≤
      (1 + hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s) *
          ∑ j, evProb nullLaw (T j) +
        (Fintype.card J : ℝ) * (hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s * τ) +
        16 * (max 1 h) ^ 7 * η ^ (s / 8) * ∑ j, Real.sqrt (evProb nullLaw (T j)) +
        streamBound m h w blk order p (Fintype.card St) +
        gamma0 nullLaw (M.run order p) R
          (fun j => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card (V j) : ℝ) + 1) / η ^ 2) N := by
  classical
  have : Nonempty (Label m) :=
    ⟨((⟨0, by omega⟩ : Fin m), (⟨0, pow_pos (by omega) 2⟩ : Fin (m ^ 2)),
      (⟨0, pow_pos (by omega) 3⟩ : Fin (m ^ 3)))⟩
  have hh' : h ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- every chirp coordinate is at most one in absolute value, so the chirp laws are probability vectors
  have hμ : ∀ θ : Label m, ∀ i : CIdx m, |chirpMean m h θ i| ≤ 1 := by
    intro θ i
    refine (chirp_abs_le m hm h θ i).trans ?_
    rw [div_le_one (Real.sqrt_pos.mpr (pow_pos hm' 3))]
    exact Real.abs_le_sqrt hh'
  -- relative footprints of the bank members, one exceptional set each, with the common error `ε`
  choose E hEmass hEfoot using fun j =>
    chirp_roabp_isFootprint_hc m hm hh0 (T j) (Pr j) (hPr j) (hT j) hη0 hη s hL hτ
  set ε := hcEps (fun i => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1)) L τ s with hε
  set c : ℝ := 16 * (max 1 h) ^ 7 * η ^ (s / 8) with hc
  have key := pipeline_bound (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) nullLaw
    (uniformPrior_isProb _) (fun θ => prodLaw_isProb _ (hμ θ)) nullLaw_isProb (M.run order p) T R N E
    (fun j => evProb nullLaw (T j)) (fun j => ε * τ + c * Real.sqrt (evProb nullLaw (T j)))
    (fun j => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card (V j) : ℝ) + 1) / η ^ 2)
    ε (fun j => hEfoot j) (fun j => hEmass j) alarm hpos
  have hdec := stream_chirp_decoupled m hm hh hw hw1 blk hblk M order p
  have hξ : ∑ j, (ε * τ + c * Real.sqrt (evProb nullLaw (T j))) =
      (Fintype.card J : ℝ) * (ε * τ) + c * ∑ j, Real.sqrt (evProb nullLaw (T j)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  beta_reduce at key
  linarith [key, hξ, hdec]

end GwExponent.Algebra

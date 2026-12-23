-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeCost
import GwExponent.Algebra.PipeKLForm
import GwExponent.Algebra.PipeNoChain
import GwExponent.Algebra.PipeMFFoot
import GwExponent.Algebra.PipeStreamDecoup
import GwExponent.Algebra.PipeAdvantage

/-!
# Pipelines of excluded stages: headline theorems (part Pipe)

Source: `COMPOSE.md` sect. 1-2 and 4.3.

* `pipeline_bound` (Thm 2.1): decoupled front end + adaptively routed footprinted bank re-reading the same data:
  `P₁(alarm) ≤ (1 + ε) ∑ q + ∑ ξ + η(F) + E₀[min(1, ∑_{J0(F)} δ)]`.
* `pipeline_cost` (Cor. 2.2 (a)), `pipeline_kl` (Cor. 2.2 (b)).
* `decoupling_does_not_chain` (Prop. 2.7, finite form).
* `chirp_stream_mf_pipeline`: any `p`-pass streaming machine on the chirp problem whose final state routes a bank
  of matched-filter threshold tests (common threshold `t ≥ τ > 0`) on the **same** data:
  `P₁(alarm) ≤ e^{tτ} |J| e^{-t²/2} + streamBound + E₀[min(1, ∑_{J0} 729 Cbox8 h¹⁶/(m⁶ τ¹⁶))]`.
  No hypothesis on the chirp.
* `chirp_stream_roabp_pipeline`: the same with a bank of read-once oblivious branching-program tests
  (additive footprint error, see `PipeFootInst`).
* `chirp_roabp_bank_linear'` (sect. 4.3): restated from `PipeAdvantage`.

Proof plan for the two chirp pipelines: `compose_bound` with `ρ = uniformPrior (Label m)`, `P θ = prodLaw (chirpMean m h θ)`,
`P0 = nullLaw`, `F = M.run order p`; probability facts `uniformPrior_isProb` (`Label m` nonempty since `m ≥ 1`),
`prodLaw_isProb` (`|chirpMean| ≤ |h|/√(m³) ≤ 1`, `chirp_abs_le`, `h² ≤ m³/4`), `nullLaw_isProb`; footprints from
`chirp_mf_isFootprint` (resp. `chirp_roabp_isFootprint`, sets chosen with `choose`); `decoupDist ≤ streamBound` from
`stream_chirp_decoupled`; for the MF case `1 + (e^{tτ} - 1) = e^{tτ}` and `∑_j e^{-t²/2}` is the rate sum.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {Θ Ω O J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

/-- **COMPOSE Thm 2.1.** -/
theorem pipeline_bound (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm ≤
      (1 + ε) * ∑ j, q j + ∑ j, ξ j + decoupDist ρ P P0 F + gamma0 P0 F R δ N := by
  exact compose_bound ρ P P0 hρ hP hP0 F T R N E q ξ δ ε hfoot hδ alarm hpos

/-- **COMPOSE Cor. 2.2 (a).** -/
theorem pipeline_cost (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ c : J → ℝ) (ε φ : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (hδ0 : ∀ j, 0 ≤ δ j) (hδc : ∀ j, δ j ≤ φ * c j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j - decoupDist ρ P P0 F -
        evProb P0 (fun ω => anyPass R T (F ω) ω N) ≤
      φ * ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => c p.1)).sum := by
  exact compose_cost ρ P P0 hρ hP hP0 F T R N E q ξ δ c ε φ hfoot hδ hδ0 hδc alarm hpos

/-- **COMPOSE Cor. 2.2 (b).** -/
theorem pipeline_kl (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true)
    (habs : ∀ a, jointPlanted ρ P F a = 0 → jointNull ρ P0 F a = 0)
    (hsmall : gamma0 P0 F R δ N ≤ (plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j) / 20) :
    4 / 5 * (plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j) ≤ decoupKL ρ P P0 F := by
  exact compose_kl ρ P P0 hρ hP hP0 F T R N E q ξ δ ε hfoot hδ alarm hpos habs hsmall

end Generic

/-- **COMPOSE Prop. 2.7** (finite form). -/
theorem decoupling_does_not_chain (Φ : ℝ → ℝ → ℝ) (hΦ : Φ 0 0 < 1 / 2) :
    ¬ (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull (fun y => (ncF1 y, ncF2 y)) ≤
        Φ (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull ncF1)
          (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull ncF2)) := by
  exact no_chain Φ hΦ

/-- The chirp label space is nonempty for `m ≥ 1`. -/
private lemma pipeMain_label_nonempty (m : ℕ) (hm : 1 ≤ m) : Nonempty (Label m) := by
  have hm0 : 0 < m := by omega
  exact ⟨(⟨0, hm0⟩, ⟨0, pow_pos hm0 2⟩, ⟨0, pow_pos hm0 3⟩)⟩

/-- Chirp means are bounded by one: `|chirpMean| ≤ |h|/√(m³) ≤ 1` when `h² ≤ m³`. -/
private lemma pipeMain_chirpMean_abs_le_one (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3)
    (θ : Label m) (i : CIdx m) : |chirpMean m h θ i| ≤ 1 :=
  (chirp_abs_le m hm h θ i).trans (div_le_one_of_le₀ (Real.abs_le_sqrt hh) (Real.sqrt_nonneg _))

/-- Streaming front end + routed matched-filter bank on the chirp problem, same data. -/
theorem chirp_stream_mf_pipeline (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3 / 4)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ)
    (hblk : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1)
    {St : Type*} [Fintype St] [DecidableEq St] (M : Machine (CIdx m) St) (order : List (CIdx m))
    (p : ℕ) {J : Type*} [Fintype J] [DecidableEq J] (wt : J → CIdx m → ℝ)
    (hwt : ∀ j, ∑ i, wt j i ^ 2 ≤ 1) {τ t : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t)
    (R : St → List Bool → Option J) (N : ℕ)
    (alarm : (CIdx m → Bool) → Bool)
    (hpos : ∀ x, alarm x = true →
      anyPass R (fun j => mfTest (wt j) t) (M.run order p x) x N = true) :
    plantedProb (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) alarm ≤
      Real.exp (t * τ) * ∑ _j : J, Real.exp (-t ^ 2 / 2) +
        streamBound m h w blk order p (Fintype.card St) +
        gamma0 nullLaw (M.run order p) R
          (fun _ => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 / τ ^ 16) N := by
  classical
  have := pipeMain_label_nonempty m hm
  have hh' : h ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have key := compose_bound (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) nullLaw
    (uniformPrior_isProb _) (fun θ => prodLaw_isProb _ (pipeMain_chirpMean_abs_le_one m hm hh' θ))
    nullLaw_isProb (M.run order p) (fun j => mfTest (wt j) t) R N
    (fun j => mfBad (chirpMean m h) (wt j) τ) (fun _ => Real.exp (-t ^ 2 / 2)) (fun _ => 0)
    (fun _ => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 / τ ^ 16) (Real.exp (t * τ) - 1)
    (fun j => (chirp_mf_isFootprint m hm hh' (wt j) (hwt j) hτ hτt).2)
    (fun j => (chirp_mf_isFootprint m hm hh' (wt j) (hwt j) hτ hτt).1) alarm hpos
  have hdec := stream_chirp_decoupled m hm hh hw hw1 blk hblk M order p
  have hone : (1 + (Real.exp (t * τ) - 1)) = Real.exp (t * τ) := by ring
  simp only [Finset.sum_const_zero, add_zero] at key
  rw [hone] at key
  linarith [hdec]

/-- Streaming front end + routed bank of read-once branching-program tests on the chirp problem, same data. -/
theorem chirp_stream_roabp_pipeline (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ^ 2 ≤ (m : ℝ) ^ 3 / 4)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ)
    (hblk : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1)
    {St : Type*} [Fintype St] [DecidableEq St] (M : Machine (CIdx m) St) (order : List (CIdx m))
    (p : ℕ) {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)]
    (T : J → (CIdx m → Bool) → Bool) (Pr : ∀ j, ROABP (CIdx m) (V j)) (hPr : ∀ j, (Pr j).WF)
    (hT : ∀ j x, (Pr j).cubeFun x = if T j x then (1 : ℝ) else 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ)
    (R : St → List Bool → Option J) (N : ℕ)
    (alarm : (CIdx m → Bool) → Bool)
    (hpos : ∀ x, alarm x = true → anyPass R T (M.run order p x) x N = true) :
    plantedProb (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) alarm ≤
      ∑ j, evProb nullLaw (T j) +
        (∑ i ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1) / (i.factorial : ℝ)) +
            16 * (max 1 h) ^ 7 * η ^ (s / 8)) * ∑ j, Real.sqrt (evProb nullLaw (T j)) +
        streamBound m h w blk order p (Fintype.card St) +
        gamma0 nullLaw (M.run order p) R
          (fun j => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card (V j) : ℝ) + 1) / η ^ 2) N := by
  classical
  have := pipeMain_label_nonempty m hm
  have hh' : h ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  choose E hEmass hEfoot using fun j =>
    chirp_roabp_isFootprint m hm hh0 (T j) (Pr j) (hPr j) (hT j) hη0 hη s
  have key := compose_bound (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) nullLaw
    (uniformPrior_isProb _) (fun θ => prodLaw_isProb _ (pipeMain_chirpMean_abs_le_one m hm hh' θ))
    nullLaw_isProb (M.run order p) T R N E (fun j => evProb nullLaw (T j))
    (fun j => (∑ i ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1) / (i.factorial : ℝ)) +
        16 * (max 1 h) ^ 7 * η ^ (s / 8)) * Real.sqrt (evProb nullLaw (T j)))
    (fun j => 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card (V j) : ℝ) + 1) / η ^ 2)
    0 (fun j => hEfoot j) (fun j => hEmass j) alarm hpos
  have hdec := stream_chirp_decoupled m hm hh hw hw1 blk hblk M order p
  simp only [add_zero, one_mul] at key
  rw [← Finset.mul_sum] at key
  linarith [hdec]

end GwExponent.Algebra

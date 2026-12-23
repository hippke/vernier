-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeTV
import GwExponent.Algebra.PipeFootInst

/-!
# Advantage linear in Δ for banks of footprinted tests (package `PipeAdvantage`)

Source: COMPOSE.md sect. 4.3 ("From Def. 1.3: E_θ E_θ f ≤ p (1 + n^{-1/12}) + n^{-K} + ρ(E). So
π - (1 + n^{-1/12}) α - n^{-K} ≤ C L^C r / n². No Cauchy-Schwarz is used: on E the response is bounded by 1"), and the
bank version (sect. 4.8, "many cheap passes combined by OR").

Statements.
* `footprint_single`: `P₁(T) ≤ (1 + ε) q + ξ + mass ρ E`.
* `bank_union`: an alarm contained in the OR of a bank: `P₁(alarm) ≤ (1 + ε) ∑ q + ∑ ξ + ∑_j mass ρ (E_j)`
  (no front end, any adaptive use of the bank: the union bound is over the whole bank).
* `chirp_roabp_bank_linear` (sect. 4.3 for read-once oblivious branching programs, chirp, no hypothesis on the chirp):
  `π - ∑_j α_j - c ∑_j √α_j ≤ (729 Cbox8 h¹⁶ / (m⁶ η²)) ∑_j (#V_j + 1)`, with
  `c = ∑_{1≤i<s} √(260 h² (h²)^{i-1}/(m i!)) + 16 (max 1 h)⁷ η^{⌊s/8⌋}`.
  Deviation: the notes' error term is relative (`α n^{-1/12} + n^{-K}`); with the proved Lean footprint
  (`PipeFootInst`) it is the additive `c ∑ √α_j` (see there; the relative form follows from
  `lift_isFootprint_rel` under the named hypothesis `LevelBound`). For a single test at fixed α this is still linear
  in `Δ = π - α` above the additive floor `c √α`.

Proof plan.
* `footprint_single`: split `∑_θ = ∑_{θ ∉ E} + ∑_{θ ∈ E}` (`Finset.sum_filter_add_sum_filter_not`); on `E`,
  `evProb (P θ) T ≤ 1` (probability vector) so `∑_{θ∈E} ρ_θ evProb ≤ mass ρ E`.
* `bank_union`: pointwise `1[alarm ω] ≤ ∑_j 1[T j ω]` (`Finset.single_le_sum`), so
  `P₁(alarm) ≤ ∑_j P₁(T j)`, then `footprint_single` for each `j`; `Finset.sum_add_distrib`, `Finset.mul_sum`.
* `chirp_roabp_bank_linear`: `chirp_roabp_isFootprint` for each `j` (`choose` the sets), `bank_union` with `ε = 0`,
  the probability facts `uniformPrior_isProb`, `prodLaw_isProb` (`|chirpMean| ≤ 1` from `h² ≤ m³`, `chirp_abs_le`),
  `Finset.sum_mul`, `Finset.mul_sum`; rearrange with `linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {Θ Ω J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [Fintype J]

/-- The probability of an event under a probability vector is at most `1`. -/
private lemma evProb_le_one' {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsProb p) (A : α → Bool) :
    evProb p A ≤ 1 := by
  unfold evProb
  rw [← hp.2]
  apply Finset.sum_le_sum
  intro a _
  split_ifs
  · exact le_rfl
  · exact hp.1 a

/-- For nonnegative weights, the probability of an alarm is at most the sum of the probabilities of the
bank members, because the alarm is contained in their union. -/
private lemma evProb_alarm_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (T : J → Ω → Bool) (alarm : Ω → Bool)
    (hor : ∀ ω, alarm ω = true → ∃ j, T j ω = true) :
    evProb p alarm ≤ ∑ j, evProb p (T j) := by
  unfold evProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : alarm ω = true
  · obtain ⟨j, hj⟩ := hor ω ha
    rw [if_pos ha]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => if T k ω = true then p ω else 0)
      (fun k _ => by split_ifs <;> simp [hp ω]) (Finset.mem_univ j))
    simp [hj]
  · rw [if_neg ha]
    exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hp ω])

theorem footprint_single (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (hρ : IsProb ρ) (hP : ∀ θ, IsProb (P θ))
    (T : Ω → Bool) (E : Finset Θ) (q ε ξ : ℝ) (hfoot : IsFootprint ρ P T E q ε ξ) :
    plantedProb ρ P T ≤ (1 + ε) * q + ξ + mass ρ E := by
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun θ => θ ∈ E)
    (fun θ => ρ θ * evProb (P θ) T)
  have hfilt : univ.filter (fun θ => θ ∈ E) = E := by
    ext θ
    simp
  rw [hfilt] at hsplit
  have hE : ∑ θ ∈ E, ρ θ * evProb (P θ) T ≤ mass ρ E := by
    unfold mass
    exact Finset.sum_le_sum (fun θ _ =>
      mul_le_of_le_one_right (hρ.1 θ) (evProb_le_one' (P θ) (hP θ) T))
  unfold IsFootprint at hfoot
  unfold plantedProb
  rw [← hsplit]
  linarith

theorem bank_union (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (hρ : IsProb ρ) (hP : ∀ θ, IsProb (P θ))
    (T : J → Ω → Bool) (E : J → Finset Θ) (q ξ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j))
    (alarm : Ω → Bool) (hor : ∀ ω, alarm ω = true → ∃ j, T j ω = true) :
    plantedProb ρ P alarm ≤ (1 + ε) * ∑ j, q j + ∑ j, ξ j + ∑ j, mass ρ (E j) := by
  have h1 : plantedProb ρ P alarm ≤ ∑ j, plantedProb ρ P (T j) := by
    unfold plantedProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro θ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (evProb_alarm_le (P θ) (hP θ).1 T alarm hor) (hρ.1 θ)
  have h2 : ∑ j, plantedProb ρ P (T j) ≤ ∑ j, ((1 + ε) * q j + ξ j + mass ρ (E j)) :=
    Finset.sum_le_sum (fun j _ => footprint_single ρ P hρ hP (T j) (E j) (q j) ε (ξ j) (hfoot j))
  have h3 : ∑ j, ((1 + ε) * q j + ξ j + mass ρ (E j)) =
      (1 + ε) * ∑ j, q j + ∑ j, ξ j + ∑ j, mass ρ (E j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

end Generic

/-- **COMPOSE sect. 4.3**, linear-in-Δ bound for banks of read-once branching-program tests on the chirp. -/
theorem chirp_roabp_bank_linear (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h) (hh : h ^ 2 ≤ (m : ℝ) ^ 3)
    {J : Type*} [Fintype J] {V : J → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : J → (CIdx m → Bool) → Bool) (Pr : ∀ j, ROABP (CIdx m) (V j)) (hPr : ∀ j, (Pr j).WF)
    (hT : ∀ j x, (Pr j).cubeFun x = if T j x then (1 : ℝ) else 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ)
    (alarm : (CIdx m → Bool) → Bool) (hor : ∀ x, alarm x = true → ∃ j, T j x = true) :
    plantedProb (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) alarm -
        ∑ j, evProb nullLaw (T j) -
        (∑ i ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1) / (i.factorial : ℝ)) +
            16 * (max 1 h) ^ 7 * η ^ (s / 8)) * ∑ j, Real.sqrt (evProb nullLaw (T j)) ≤
      729 * (Cbox8 : ℝ) * h ^ 16 / ((m : ℝ) ^ 6 * η ^ 2) * ∑ j, ((Fintype.card (V j) : ℝ) + 1) := by
  have hm0 : 0 < m := hm
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have : Nonempty (Label m) :=
    ⟨((⟨0, hm0⟩ : Fin m), (⟨0, pow_pos hm0 2⟩ : Fin (m ^ 2)), (⟨0, pow_pos hm0 3⟩ : Fin (m ^ 3)))⟩
  -- every chirp coordinate is bounded by 1, so the chirp laws are probability vectors
  have hμ : ∀ θ : Label m, ∀ i : CIdx m, |chirpMean m h θ i| ≤ 1 := by
    intro θ i
    refine (chirp_abs_le m hm h θ i).trans ?_
    rw [div_le_one (Real.sqrt_pos.mpr (pow_pos hm' 3))]
    exact Real.abs_le_sqrt hh
  have hPprob : ∀ θ : Label m, IsProb (prodLaw (chirpMean m h θ)) :=
    fun θ => prodLaw_isProb _ (hμ θ)
  -- footprints of the bank members (one exceptional set per member)
  choose E hE hfoot using fun j =>
    chirp_roabp_isFootprint m hm hh0 (T j) (Pr j) (hPr j) (hT j) hη0 hη s
  have key := bank_union (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ))
    (uniformPrior_isProb (Label m)) hPprob T E (fun j => evProb nullLaw (T j))
    (fun j => (∑ i ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1) / (i.factorial : ℝ)) +
            16 * (max 1 h) ^ 7 * η ^ (s / 8)) * Real.sqrt (evProb nullLaw (T j)))
    0 hfoot alarm hor
  set A : ℝ := (∑ i ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (i - 1) / (i.factorial : ℝ)) +
            16 * (max 1 h) ^ 7 * η ^ (s / 8)) with hA
  have hξ : ∑ j, A * Real.sqrt (evProb nullLaw (T j)) = A * ∑ j, Real.sqrt (evProb nullLaw (T j)) :=
    (Finset.mul_sum _ _ _).symm
  have hmass : ∑ j, mass (uniformPrior (Label m)) (E j) ≤
      729 * (Cbox8 : ℝ) * h ^ 16 / ((m : ℝ) ^ 6 * η ^ 2) * ∑ j, ((Fintype.card (V j) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    refine (hE j).trans (le_of_eq ?_)
    ring
  linarith

end GwExponent.Algebra

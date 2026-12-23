-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineONZ
import GwExponent.Algebra.SpineMatrix
import GwExponent.Algebra.SpineTail
import GwExponent.Algebra.SpineTrainRep
import GwExponent.Algebra.SpineMarkov

/-!
# Train level sets (MLS Lemma 4.1, generator form) (package `SpineTrain`)

Blocks of lengths `ℓ 0, …, ℓ D` (contracted, each with a frame bound `K t`), then a free block of length `b`.
Generators `G t : Fin s → (words of length pl ℓ t) → ℝ` with nesting
`G (t+1) g (u ++ v) = ∑_{g'} G t g' u · R(v)` (arbitrary relative pieces `R`, no norm control). Then there is one
exceptional set `E` with `|E| ≤ |Θ| ∑_{t ≤ D} s K_t / τ_t` such that for every `θ ∉ E`, every `b` and every `T` in
`span(G D) ⊗ (words of length b)`: `|⟨T, μ_θ^{⊗}⟩| ≤ ‖T‖ h^b ∏_{t ≤ D} √τ_t`.
This is MLS Lemma 4.1 (i), (iii), (iv) with `r_t ≤ s`: each level is charged by its bond dimension through the
isometric (left-canonical) core, not by the span of the relative pieces.

Proof plan.
1. `ψ t := Classical.choose (onz_exists (G t))` for every `t` (ONZ, same span as `G t`).
2. For `t < D`: `rep_of_nest` (with `hG t`) gives the representation of `ψ (t+1)` over `ψ t`.
3. `E := (univ.filter (τ 0 < nsq (bvec (ψ 0) (μ θ)))) ∪ ⋃_{t < D} univ.filter (τ (t+1) < frob (coreM (ψ t) (ψ (t+1)) (μ θ)))`.
   Mass: `markov_card` with `frame_bvec` (level 0, `K 0 * s`) and `frame_coreM` (`K (t+1) * s`), `card_union_le`,
   `card_biUnion_le_real`; `Finset.sum_range_succ'` to collect `∑_{t ∈ range (D+1)} s K_t / τ_t`.
4. Off `E`, by induction on `t ≤ D`: `nsq (bvec (ψ t) (μ θ)) ≤ ∏_{u ∈ range (t+1)} τ u` (`nsq_bvec_step`,
   `Finset.prod_range_succ`; all factors nonnegative).
5. Final block: `rep_of_gen` (span of `G D` = span of `ψ D`), `tail_bound` with `hμ θ`, then
   `Real.sqrt_le_sqrt` and `Real.sqrt` of a product (`Real.sqrt_prod`-style induction or `Finset.prod_pow`-free
   argument: `√(∏ τ) = ∏ √τ`, `Real.sqrt_mul`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- Markov's inequality with a bound on the mean: `#{θ : τ < X θ} ≤ |Θ| · (c / τ)` if `E_θ X ≤ c`. -/
private theorem train_markov {X : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) {c τ : ℝ} (hτ : 0 < τ) (hc : eθ X ≤ c) :
    ((univ.filter (fun θ => τ < X θ)).card : ℝ) ≤ Fintype.card Θ * (c / τ) := by
  refine (markov_card X hX hτ).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hτ.le) (Nat.cast_nonneg _)

/-- The squared norm `nsq` is nonnegative. -/
private theorem train_nsq_nonneg {r : ℕ} (x : Fin r → ℝ) : 0 ≤ nsq x := by
  unfold nsq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared Frobenius norm `frob` is nonnegative. -/
private theorem train_frob_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ frob A := by
  unfold frob
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem train_level (μ : Θ → ι → ℝ) {h : ℝ} (hh : 0 ≤ h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    {s D : ℕ} (ℓ : ℕ → ℕ) (K τ : ℕ → ℝ) (hF : ∀ t ≤ D, FrameBound μ (ℓ t) (K t))
    (hK0 : ∀ t ≤ D, 0 ≤ K t) (hτ : ∀ t ≤ D, 0 < τ t)
    (G : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (hG : ∀ t < D, ∀ g, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, G (t + 1) g (Fin.append u v) = ∑ g', G t g' u * R g' v) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ∑ t ∈ range (D + 1), s * K t / τ t ∧
      ∀ θ ∉ E, ∀ (b : ℕ) (T : (Fin (pl ℓ D + b) → ι) → ℝ),
        (∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ g, G D g u * Q g v) →
        |tEval T (μ θ)| ≤ Real.sqrt (tNormSq T) * h ^ b * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by
  -- 1. ONZ bases `ψ t` spanning the same spaces as `G t`
  choose ψ hON hA hB using fun t => onz_exists (G t)
  -- 2. nesting: the level `t + 1` basis is represented over the level `t` basis
  have hrep : ∀ t < D, ∀ k' : Fin s, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ (u : Fin (pl ℓ t) → ι) (v : Fin (ℓ (t + 1)) → ι),
        ψ (t + 1) k' (Fin.append u v) = ∑ k, ψ t k u * R k v :=
    fun t ht => rep_of_nest (a := pl ℓ t) (b := ℓ (t + 1)) (hA t) (hB (t + 1)) (hG t ht)
  -- 3. the exceptional set: Markov at level 0 and at every level `t + 1`
  refine ⟨univ.filter (fun θ => τ 0 < nsq (bvec (ψ 0) (μ θ)))
      ∪ (range D).biUnion (fun t => univ.filter
          (fun θ => τ (t + 1) < frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ)))), ?_, ?_⟩
  · have hE0 : ((univ.filter (fun θ => τ 0 < nsq (bvec (ψ 0) (μ θ)))).card : ℝ)
        ≤ Fintype.card Θ * (s * K 0 / τ 0) :=
      train_markov (X := fun θ => nsq (bvec (ψ 0) (μ θ))) (fun θ => train_nsq_nonneg _) (hτ 0 (Nat.zero_le _))
        (le_of_le_of_eq (frame_bvec μ (hF 0 (Nat.zero_le _)) (hK0 0 (Nat.zero_le _)) (hON 0))
          (mul_comm _ _))
    have hEt : ∀ t ∈ range D,
        ((univ.filter (fun θ => τ (t + 1) < frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ)))).card : ℝ)
          ≤ Fintype.card Θ * (s * K (t + 1) / τ (t + 1)) := by
      intro t ht
      have ht' : t < D := Finset.mem_range.mp ht
      exact train_markov (X := fun θ => frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ)))
        (fun θ => train_frob_nonneg _) (hτ (t + 1) ht')
        (le_of_le_of_eq
          (frame_coreM (a := pl ℓ t) (b := ℓ (t + 1)) μ (hF (t + 1) ht') (hK0 (t + 1) ht') (hON t) (hON (t + 1)))
          (mul_comm _ _))
    have hBU : (((range D).biUnion (fun t => univ.filter
          (fun θ => τ (t + 1) < frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ))))).card : ℝ)
        ≤ ∑ t ∈ range D, Fintype.card Θ * (s * K (t + 1) / τ (t + 1)) :=
      card_biUnion_le_real (range D) _ _ hEt
    have hUn : ((univ.filter (fun θ => τ 0 < nsq (bvec (ψ 0) (μ θ)))
        ∪ (range D).biUnion (fun t => univ.filter
          (fun θ => τ (t + 1) < frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ))))).card : ℝ)
        ≤ ((univ.filter (fun θ => τ 0 < nsq (bvec (ψ 0) (μ θ)))).card : ℝ)
          + (((range D).biUnion (fun t => univ.filter
          (fun θ => τ (t + 1) < frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ))))).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hsum : ∑ t ∈ range (D + 1), (s : ℝ) * K t / τ t
        = s * K 0 / τ 0 + ∑ t ∈ range D, (s : ℝ) * K (t + 1) / τ (t + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hmul : ∑ t ∈ range D, (Fintype.card Θ : ℝ) * (s * K (t + 1) / τ (t + 1))
        = Fintype.card Θ * ∑ t ∈ range D, (s : ℝ) * K (t + 1) / τ (t + 1) := by
      rw [Finset.mul_sum]
    calc _ ≤ _ := hUn
      _ ≤ Fintype.card Θ * (s * K 0 / τ 0) + ∑ t ∈ range D, (Fintype.card Θ : ℝ) * (s * K (t + 1) / τ (t + 1)) :=
          add_le_add hE0 hBU
      _ = Fintype.card Θ * ∑ t ∈ range (D + 1), (s : ℝ) * K t / τ t := by
          rw [hsum, mul_add, hmul]
  · -- 4. off the exceptional set, the level bound by induction on `t ≤ D`
    intro θ hθ b T hT
    have hθ0 : nsq (bvec (ψ 0) (μ θ)) ≤ τ 0 := by
      by_contra hc
      exact hθ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hc⟩))
    have hθt : ∀ t < D, frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ)) ≤ τ (t + 1) := by
      intro t ht
      by_contra hc
      exact hθ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hc⟩⟩))
    have hlev : ∀ t, t ≤ D → nsq (bvec (ψ t) (μ θ)) ≤ ∏ u ∈ range (t + 1), τ u := by
      intro t
      induction t with
      | zero => intro _; simpa using hθ0
      | succ t ih =>
        intro ht
        have h1 := ih (Nat.le_of_succ_le ht)
        have h2 := nsq_bvec_step (a := pl ℓ t) (b := ℓ (t + 1)) (hON t) (ψ (t + 1))
          (hrep t (Nat.lt_of_succ_le ht)) (μ θ)
        rw [Finset.prod_range_succ]
        calc nsq (bvec (ψ (t + 1)) (μ θ))
            ≤ frob (coreM (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (μ θ)) * nsq (bvec (ψ t) (μ θ)) := h2
          _ ≤ τ (t + 1) * ∏ u ∈ range (t + 1), τ u :=
              mul_le_mul (hθt t (Nat.lt_of_succ_le ht)) h1 (train_nsq_nonneg _) (hτ (t + 1) ht).le
          _ = (∏ u ∈ range (t + 1), τ u) * τ (t + 1) := mul_comm _ _
    -- 5. the free block: represent `T` over the top basis, then the tail bound
    have hR : ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψ D k u * R k v :=
      rep_of_gen (hA D) T hT
    have htail := tail_bound (hON D) T hR hh (hμ θ)
    have hsq : Real.sqrt (nsq (bvec (ψ D) (μ θ))) ≤ ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by
      calc Real.sqrt (nsq (bvec (ψ D) (μ θ)))
          ≤ Real.sqrt (∏ u ∈ range (D + 1), τ u) := Real.sqrt_le_sqrt (hlev D le_rfl)
        _ = ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by
          refine Real.sqrt_prod _ fun u hu => ?_
          exact (hτ u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))).le
    calc |tEval T (μ θ)|
        ≤ Real.sqrt (nsq (bvec (ψ D) (μ θ))) * Real.sqrt (tNormSq T) * h ^ b := htail
      _ ≤ (∏ t ∈ range (D + 1), Real.sqrt (τ t)) * Real.sqrt (tNormSq T) * h ^ b := by gcongr
      _ = Real.sqrt (tNormSq T) * h ^ b * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by ring

end GwExponent.Algebra

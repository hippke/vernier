-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineTrain
import GwExponent.Algebra.SpineBridge
import GwExponent.Algebra.SpineBlocks
import GwExponent.Algebra.SpineChainSpan

/-!
# The level set of one chain shape (package `SpineShape`, MLS Thm 4.2 proof, one shape)

For a realised shape (the shape of some `c ∈ Ch_d(j)`, `8 · 3^d ≤ j`) the initial-segment chain `c0` of that shape
has an exceptional set of mass `≤ d s C0 / τ` off which `|⟨T_{c0}, μ_θ^{⊗j}⟩| ≤ ‖T_{c0}‖ h^j τ^{d/2}`.
Generic in the labels: frame bound `C0 h^{2ℓ}` at every length `ℓ ≥ 8`, `∑_i μ_i² ≤ h²`.

Proof plan. If `ι` is empty, `tEval` is `0` (no words, `j ≥ 8`): take `E = ∅`. Otherwise fix `i0 : ι`.
Let `σ = shapeOf c`, `ℓ = blk σ`, `D = d - 1`, `K t = C0 h^{2 ℓ t}`, `τ t = τ h^{2 ℓ t}` (`> 0` since `h > 0`), and
`G t g a := bondGen C (iseg j (pl ℓ t)) (canonChain j (σ.drop (d - t))) g (extW i0 a)` (`g : Fin C.size`).
* frame: `blk_ge_eight` and `hF`;
* nesting (`t < D`): `bondGen_inSpan` (sets have `≥ 2` rows: `chain_sets_two` on `canonChain_mem`), `pl_blk`,
  `prefix_rep` with `U h = bondGen C (iseg j (pl ℓ t)) … h` (`bondGen_rowsDep`; the canonical chain set at level `t` is
  `iseg j (pl ℓ t)` by `pl_blk` and `canonChain`), and `List.drop` bookkeeping (`List.drop_eq_getElem_cons`);
* `train_level` gives `E`; mass `∑_{t ≤ D} s K_t/τ_t = d s C0/τ` (`mul_div_mul_right`, `Finset.sum_const`, `card_range`);
* final block: `b = j - pl ℓ D` (`pl ℓ D = σ_1 ≤ j`), `T w := chainTerm C c0 (extW i0 w)`; its representation from
  `chainTerm_inSpan` and `prefix_rep` (with `a + b = j`); `tEval_extW`, `tNormSq_extW` (`n = pl ℓ D + b = j`);
  the product `h^b ∏_{t ≤ D} √(τ h^{2ℓ_t}) = h^j √τ^d` (`Real.sqrt_mul`, `Real.sqrt_sq`, `Finset.prod_mul_distrib`,
  `Finset.prod_pow_eq_pow_sum`, `∑_{t ≤ D} ℓ t = pl ℓ D` by induction).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `pl ℓ t` is the sum `ℓ 0 + ⋯ + ℓ t`. -/
private theorem shp_pl_eq_sum (ℓ : ℕ → ℕ) (t : ℕ) : pl ℓ t = ∑ u ∈ range (t + 1), ℓ u := by
  induction t with
  | zero => simp [pl]
  | succ t ih => rw [sum_range_succ, ← ih]; rfl

/-- The product of the square roots of the scaled blocks: `∏_{t ≤ D} √(τ h^{2 ℓ t}) = √τ^{D+1} h^{pl ℓ D}`. -/
private theorem shp_prod_sqrt {h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (ℓ : ℕ → ℕ) (D : ℕ) :
    ∏ t ∈ range (D + 1), Real.sqrt (τ * h ^ (2 * ℓ t)) = Real.sqrt τ ^ (D + 1) * h ^ pl ℓ D := by
  have hfac : ∀ t, Real.sqrt (τ * h ^ (2 * ℓ t)) = Real.sqrt τ * h ^ ℓ t := by
    intro t
    have hsq : h ^ (2 * ℓ t) = (h ^ ℓ t) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq, Real.sqrt_mul hτ, Real.sqrt_sq (pow_nonneg hh _)]
  rw [Finset.prod_congr rfl (fun t _ => hfac t), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_pow_eq_pow_sum, shp_pl_eq_sum]

/-- The initial-segment chain of shape `shapeOf c` is `S_t :: rest_t` at every level `t < d`, where
`S_t = iseg j (pl (blk σ) t)` and the lower chain is `canonChain j (σ.drop (d - 1 - t))`. -/
private theorem shp_canon_drop {j d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) (ht : t < d) :
    canonChain j ((shapeOf c).drop (d - 1 - t)) =
      iseg j (pl (blk (shapeOf c)) t) :: canonChain j ((shapeOf c).drop (d - t)) := by
  have hlen : (shapeOf c).length = d := by simp [shapeOf, chains_length hc]
  have hlt : d - 1 - t < (shapeOf c).length := by omega
  rw [pl_blk hc t ht, show d - t = d - 1 - t + 1 by omega, List.drop_eq_getElem_cons hlt,
    List.getD_eq_getElem _ _ hlt]
  rfl

/-- Level-`t` generator of the initial-segment chain of shape `σ` at depth `d`: the bond space of the set
`iseg j (pl (blk σ) t)` with lower chain `canonChain j (σ.drop (d - t))`, at the extension of a prefix word. -/
private noncomputable def shpLvl (j : ℕ) (C : Circuit ι) (i0 : ι) (σ : List ℕ) (d t : ℕ) (g : Fin C.size)
    (a : Fin (pl (blk σ) t) → ι) : ℝ :=
  bondGen C (iseg j (pl (blk σ) t)) (canonChain j (σ.drop (d - t))) g.val (extW (j := j) i0 a)

/-- Nesting of the level generators (MLS Lemma 3.1 (c) through `prefix_rep`). -/
private theorem shp_lvl_nest {j d : ℕ} (C : Circuit ι) (i0 : ι) (σ : List ℕ) (t : ℕ)
    (hrest : canonChain j (σ.drop (d - (t + 1))) = iseg j (pl (blk σ) t) :: canonChain j (σ.drop (d - t)))
    (hab : pl (blk σ) t + blk σ (t + 1) ≤ j) (hS : 2 ≤ (iseg j (pl (blk σ) t)).card) (g : Fin C.size) :
    ∃ R : Fin C.size → (Fin (blk σ (t + 1)) → ι) → ℝ, ∀ u v,
      shpLvl j C i0 σ d (t + 1) g (Fin.append u v) = ∑ g', shpLvl j C i0 σ d t g' u * R g' v := by
  obtain ⟨R, hR⟩ := prefix_rep (j := j) (a := pl (blk σ) t) (b := blk σ (t + 1)) (s := C.size) hab i0
    (fun h => bondGen C (iseg j (pl (blk σ) t)) (canonChain j (σ.drop (d - t))) h)
    (bondGen C (iseg j (pl (blk σ) (t + 1))) (canonChain j (σ.drop (d - (t + 1)))) g.val)
    (fun h => bondGen_rowsDep C _ _ h)
    (by rw [hrest]; exact bondGen_inSpan C _ hS _ g.val)
  exact ⟨R, fun u v => hR u v⟩

theorem shape_level (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ)
    (C : Circuit ι) {j d : ℕ} (hd : 1 ≤ d) (hj : 8 * 3 ^ d ≤ j) (c : List (Finset (Fin j)))
    (hc : c ∈ chains j d) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (d * C.size * C0 / τ) ∧
      ∀ θ ∉ E, |tEval (chainTerm C (canonChain j (shapeOf c))) (μ θ)| ≤
        tNorm (chainTerm C (canonChain j (shapeOf c))) * h ^ j * Real.sqrt τ ^ d := by
  have hlen : (shapeOf c).length = d := by simp [shapeOf, chains_length hc]
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hj2 : 2 * 3 ^ d ≤ j := by omega
  have hcan : canonChain j (shapeOf c) ∈ chains j d := canonChain_mem hc
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · -- no letters: every word sum is empty
    have : Nonempty (Fin j) := ⟨⟨0, by omega⟩⟩
    refine ⟨∅, ?_, fun θ _ => ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC0) hτ.le)
    · have hT : tEval (chainTerm C (canonChain j (shapeOf c))) (μ θ) = 0 := by
        unfold tEval
        exact Finset.sum_eq_zero (fun w _ => (IsEmpty.false w).elim)
      have hN : tNorm (chainTerm C (canonChain j (shapeOf c))) = 0 := by
        unfold tNorm tNormSq
        simp
      rw [hT, hN]
      simp
  · have hpl_le : ∀ t, t < d → pl (blk (shapeOf c)) t ≤ j := fun t ht => by
      rw [pl_blk hc t ht]
      exact shape_le hc _
    have hS_mem : ∀ t, t < d → iseg j (pl (blk (shapeOf c)) t) ∈ canonChain j (shapeOf c) := by
      intro t ht
      have hlt : d - 1 - t < (shapeOf c).length := by omega
      rw [pl_blk hc t ht]
      have hmem : (shapeOf c).getD (d - 1 - t) 0 ∈ shapeOf c := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem _
      exact List.mem_map_of_mem (f := iseg j) hmem
    have hS_two : ∀ t, t < d → 2 ≤ (iseg j (pl (blk (shapeOf c)) t)).card :=
      fun t ht => chain_sets_two hcan hj2 _ (hS_mem t ht)
    have hF' : ∀ t ≤ d - 1, FrameBound μ (blk (shapeOf c) t) (C0 * h ^ (2 * blk (shapeOf c) t)) :=
      fun t ht => hF _ (blk_ge_eight hc hj t (by omega))
    -- nesting of the levels t < d - 1
    have hG : ∀ t < d - 1, ∀ g : Fin C.size, ∃ R : Fin C.size → (Fin (blk (shapeOf c) (t + 1)) → ι) → ℝ,
        ∀ u v, shpLvl j C i0 (shapeOf c) d (t + 1) g (Fin.append u v) =
          ∑ g', shpLvl j C i0 (shapeOf c) d t g' u * R g' v := by
      intro t ht g
      have hr : canonChain j ((shapeOf c).drop (d - (t + 1))) =
          iseg j (pl (blk (shapeOf c)) t) :: canonChain j ((shapeOf c).drop (d - t)) := by
        rw [show d - (t + 1) = d - 1 - t by omega]
        exact shp_canon_drop hc t (by omega)
      exact shp_lvl_nest C i0 (shapeOf c) t hr (hpl_le (t + 1) (by omega)) (hS_two t (by omega)) g
    obtain ⟨E, hEcard, hE⟩ := train_level μ hh.le hμ (s := C.size) (D := d - 1) (blk (shapeOf c))
      (fun t => C0 * h ^ (2 * blk (shapeOf c) t)) (fun t => τ * h ^ (2 * blk (shapeOf c) t))
      hF' (fun t _ => mul_nonneg hC0 (pow_nonneg hh.le _)) (fun t _ => mul_pos hτ (pow_pos hh _))
      (shpLvl j C i0 (shapeOf c) d) hG
    -- the initial-segment chain is S_{d-1} :: rest_{d-1}
    have hc0 : canonChain j (shapeOf c) = iseg j (pl (blk (shapeOf c)) (d - 1)) ::
        canonChain j ((shapeOf c).drop (d - (d - 1))) := by
      have h0 := shp_canon_drop hc (d - 1) (by omega)
      rwa [show d - 1 - (d - 1) = 0 by omega, List.drop_zero] at h0
    have hspanT : InSpan (fun h _ => bondGen C (iseg j (pl (blk (shapeOf c)) (d - 1)))
        (canonChain j ((shapeOf c).drop (d - (d - 1)))) h) C.size
        (iseg j (pl (blk (shapeOf c)) (d - 1))) (chainTerm C (canonChain j (shapeOf c))) := by
      rw [hc0]
      exact chainTerm_inSpan C (hS_two (d - 1) (by omega)) _
    obtain ⟨b, hb⟩ : ∃ b, b = j - pl (blk (shapeOf c)) (d - 1) := ⟨_, rfl⟩
    have hpl := hpl_le (d - 1) (by omega)
    have hn : pl (blk (shapeOf c)) (d - 1) + b = j := by omega
    obtain ⟨Q, hQ⟩ := prefix_rep (j := j) (a := pl (blk (shapeOf c)) (d - 1)) (b := b) (s := C.size)
      (by omega) i0 (fun h => bondGen C (iseg j (pl (blk (shapeOf c)) (d - 1)))
        (canonChain j ((shapeOf c).drop (d - (d - 1)))) h)
      (chainTerm C (canonChain j (shapeOf c))) (fun h => bondGen_rowsDep C _ _ h) hspanT
    refine ⟨E, ?_, fun θ hθ => ?_⟩
    · -- mass: each level contributes s C0 / τ
      have hX : ∀ t : ℕ, (C.size : ℝ) * (C0 * h ^ (2 * blk (shapeOf c) t)) /
          (τ * h ^ (2 * blk (shapeOf c) t)) = C.size * C0 / τ := by
        intro t
        rw [← mul_assoc, mul_div_mul_right _ _ (pow_pos hh _).ne']
      have hsum : ∑ t ∈ range (d - 1 + 1), (C.size : ℝ) * (C0 * h ^ (2 * blk (shapeOf c) t)) /
          (τ * h ^ (2 * blk (shapeOf c) t)) = d * C.size * C0 / τ := by
        simp only [hX, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show d - 1 + 1 = d by omega]
        ring
      have hEc : (E.card : ℝ) ≤ Fintype.card Θ * ∑ t ∈ range (d - 1 + 1),
          (C.size : ℝ) * (C0 * h ^ (2 * blk (shapeOf c) t)) / (τ * h ^ (2 * blk (shapeOf c) t)) := hEcard
      rw [hsum] at hEc
      exact hEc
    · -- off E: the final free block of length b, then the product of the block bounds
      have hT := hE θ hθ b (fun w => chainTerm C (canonChain j (shapeOf c)) (extW (j := j) i0 w))
        ⟨Q, fun u v => hQ u v⟩
      rw [tEval_extW hn i0 (chainTerm C (canonChain j (shapeOf c))) (μ θ),
        tNormSq_extW hn i0 (chainTerm C (canonChain j (shapeOf c))),
        shp_prod_sqrt hh.le hτ.le (blk (shapeOf c)) (d - 1), show d - 1 + 1 = d by omega] at hT
      have hpow : h ^ j = h ^ b * h ^ pl (blk (shapeOf c)) (d - 1) := by
        rw [← pow_add]
        congr 1
        omega
      unfold tNorm
      rw [hpow]
      exact le_of_le_of_eq hT (by ring)

end GwExponent.Algebra

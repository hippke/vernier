-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuFrameMem
import GwExponent.Algebra.SpineTrain

/-!
# The level set of one train frame, uniform over its permutation orbit (package `NuFrameLevel`)

Source: NORMN.md Thm 3 proof ("one Lemma 4.1 set `E_F` per orbit representative ... `E_{πF} = E_F`") and Thm 1
"(Level set.)": MLS Lemma 4.1 (iii)/(iv) for a frame with `D + 1` levels, blocks `≥ 8`, level
`τ_t = τ h^{2|X_t|}`. The exceptional set is chosen before the tensor, so it serves every element of `V_{π_* F}`
for every `π`.

Statement `nu_frame_level`: labels with `∑ μ² ≤ h²`, `h > 0`, frame bound `C0 h^{2ℓ}` at every `ℓ ≥ 8`, `τ > 0`,
a valid frame `F` with bond `r`: there is `E` with `|E| ≤ |Θ| (D+1) r C0/τ` such that off `E`, for every `π` and every
`T ∈ V_{π_* F}`: `|⟨T, μ_θ^{⊗j}⟩| ≤ ‖T‖ h^j √τ^{D+1}`.

Proof plan. `train_level μ hh.le hμ F.ℓ K τ' hF' hK0 hτ' F.G hnest` (SpineTrain) with `D = F.D`, `s = r`,
`K t = C0 h^{2 ℓ t}`, `τ' t = τ h^{2 ℓ t}` (positive: `pow_pos`), frame from `F.Valid.1` and `hF`, nesting `F.Valid.2`.
Mass: `∑_{t ≤ D} r K t/τ' t = ∑_{t ≤ D} r C0/τ = (D+1) r C0/τ` (`mul_div_mul_right` with `h^{2ℓ} ≠ 0`,
`Finset.sum_const`, `card_range`). Off `E`, given `π`, `T`, `hT : (F.perm π).Mem T`: put `e' = (F.perm π).e` and
`T' w = T (fun c => w (e'.symm c))` on `Fin (pl ℓ D + b)`; `hT` is literally the representation that `train_level`
asks for (with `b = F.b`, `Q` from `hT`). Then `tEval T' = tEval T` (`nu_tEval_reindex`),
`tNormSq T' = tNormSq T` (`nu_tNormSq_reindex`), `tNorm = √tNormSq`. Product:
`h^b ∏_{t≤D} √(τ h^{2ℓ_t}) = h^b √τ^{D+1} h^{∑_{t ≤ D} ℓ_t}` (`Real.sqrt_mul`, `Real.sqrt_sq` for `h^{ℓ} ≥ 0`
after `pow_mul`, `Finset.prod_mul_distrib`, `Finset.prod_pow_eq_pow_sum`, `Finset.prod_const`), and
`∑_{t ≤ D} ℓ t = pl ℓ D` (induction on `D`, `Finset.sum_range_succ`, `pl`), `pl ℓ D + b = j` from
`Fintype.card_congr e'` (`Fintype.card_fin`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {j r : ℕ}

/-- The prefix length `pl ℓ D` is the sum of the block lengths `ℓ 0, …, ℓ D`. -/
private theorem nu_fl_pl_eq_sum (ℓ : ℕ → ℕ) (D : ℕ) : pl ℓ D = ∑ t ∈ range (D + 1), ℓ t := by
  induction D with
  | zero => simp [pl]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The level scales `√(τ h^{2ℓ_t})` multiply to `√τ^{D+1} h^{∑ ℓ_t}` (for `h > 0`, `τ ≥ 0`). -/
private theorem nu_fl_prod_sqrt (τ h : ℝ) (hτ : 0 < τ) (hh : 0 < h) (ℓ : ℕ → ℕ) (D : ℕ) :
    ∏ t ∈ range (D + 1), Real.sqrt (τ * h ^ (2 * ℓ t)) =
      Real.sqrt τ ^ (D + 1) * h ^ (∑ t ∈ range (D + 1), ℓ t) := by
  have hterm : ∀ t, Real.sqrt (τ * h ^ (2 * ℓ t)) = Real.sqrt τ * h ^ ℓ t := by
    intro t
    have hsq : h ^ (2 * ℓ t) = (h ^ ℓ t) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq, Real.sqrt_mul hτ.le, Real.sqrt_sq (pow_nonneg hh.le _)]
  rw [Finset.prod_congr rfl (fun t _ => hterm t), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_pow_eq_pow_sum]

/-- Each level contributes the same mass `r C0 / τ`: the factor `h^{2ℓ_t}` cancels. -/
private theorem nu_fl_mass_term (r C0 τ h : ℝ) (hh : 0 < h) (n : ℕ) :
    r * (C0 * h ^ (2 * n)) / (τ * h ^ (2 * n)) = r * C0 / τ := by
  rw [← mul_assoc, mul_div_mul_right _ _ (pow_pos hh _).ne']

theorem nu_frame_level (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ)
    (F : TFrame ι j r) (hval : F.Valid) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ((F.D + 1 : ℕ) * r * C0 / τ) ∧
      ∀ θ ∉ E, ∀ (π : Equiv.Perm (Fin j)) (T : (Fin j → ι) → ℝ), (F.perm π).Mem T →
        |tEval T (μ θ)| ≤ tNorm T * h ^ j * Real.sqrt τ ^ (F.D + 1) := by
  obtain ⟨hl, hG⟩ := hval
  -- level data: blocks `ℓ t`, frame bound `C0 h^{2ℓ t}`, level `τ h^{2ℓ t}`
  have hτ' : ∀ t ≤ F.D, 0 < τ * h ^ (2 * F.ℓ t) := fun t _ => mul_pos hτ (pow_pos hh _)
  have hK0 : ∀ t ≤ F.D, 0 ≤ C0 * h ^ (2 * F.ℓ t) := fun t _ => mul_nonneg hC0 (pow_nonneg hh.le _)
  have hFr : ∀ t ≤ F.D, FrameBound μ (F.ℓ t) (C0 * h ^ (2 * F.ℓ t)) :=
    fun t ht => hF _ (hl t ht)
  obtain ⟨E, hEcard, hE⟩ := train_level μ hh.le hμ (s := r) (D := F.D) F.ℓ
    (fun t => C0 * h ^ (2 * F.ℓ t)) (fun t => τ * h ^ (2 * F.ℓ t)) hFr hK0 hτ' F.G hG
  -- the exact number of rows: `pl ℓ D + b = j`
  have hcard : pl F.ℓ F.D + F.b = j := by
    have := Fintype.card_congr F.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  have hsum : ∑ t ∈ range (F.D + 1), F.ℓ t + F.b = j := by
    rw [← nu_fl_pl_eq_sum]
    exact hcard
  have hexp : h ^ F.b * h ^ (∑ t ∈ range (F.D + 1), F.ℓ t) = h ^ j := by
    rw [← pow_add, add_comm, hsum]
  refine ⟨E, ?_, ?_⟩
  · -- the mass of the exceptional set
    refine hEcard.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
    rw [Finset.sum_congr rfl (fun t _ => nu_fl_mass_term r C0 τ h hh (F.ℓ t)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · intro θ hθ π T hT
    obtain ⟨Q, hQ⟩ := hT
    -- read `T` through the placement `(F.perm π).e`; the reindexed tensor is a `train_level` tensor
    have hT' : ∃ Q' : Fin r → (Fin F.b → ι) → ℝ,
        ∀ u v, (fun w : Fin (pl F.ℓ F.D + F.b) → ι => T (fun c => w ((F.perm π).e.symm c)))
          (Fin.append u v) = ∑ g, F.G F.D g u * Q' g v :=
      ⟨Q, fun u v => hQ u v⟩
    have key := hE θ hθ F.b
      (fun w : Fin (pl F.ℓ F.D + F.b) → ι => T (fun c => w ((F.perm π).e.symm c))) hT'
    have h1 : tEval (fun w : Fin (pl F.ℓ F.D + F.b) → ι => T (fun c => w ((F.perm π).e.symm c)))
        (μ θ) = tEval T (μ θ) := nu_tEval_reindex (F.perm π).e T (μ θ)
    have h2 : tNormSq (fun w : Fin (pl F.ℓ F.D + F.b) → ι => T (fun c => w ((F.perm π).e.symm c)))
        = tNormSq T := nu_tNormSq_reindex (F.perm π).e T
    rw [h1, h2] at key
    rw [nu_fl_prod_sqrt τ h hτ hh F.ℓ F.D] at key
    calc |tEval T (μ θ)| ≤ Real.sqrt (tNormSq T) * h ^ F.b *
            (Real.sqrt τ ^ (F.D + 1) * h ^ (∑ t ∈ range (F.D + 1), F.ℓ t)) := key
      _ = tNorm T * h ^ j * Real.sqrt τ ^ (F.D + 1) := by
          unfold tNorm
          rw [← hexp]
          ring

end GwExponent.Algebra

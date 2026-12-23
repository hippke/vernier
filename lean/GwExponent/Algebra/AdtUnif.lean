-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.NuOwnFrame
import GwExponent.Algebra.NuFrameLevel
import GwExponent.Algebra.NuSymT
import GwExponent.Algebra.NuTauMono

/-!
# One exceptional label set for all nodes of a circuit at one degree (package `AdtUnif`, ADT Lemma 3.2 core)

Source: `ADT.md` Lemma 3.2; NORMN Thm 1 (part `Nu`), MLS Lemma 4.1 (part `Spine`).

Statement (`own_level_unif`). Generic labels (`∑ μ² ≤ h²`, frame constants `C0 h^{2ℓ}` for `ℓ ≥ 8`), `τ > 0`, a gate list
`gs`, `j ≥ 24`, `d = dSp j`. There is `E ⊆ Θ` with `|E| ≤ |Θ| (j+1)^d d |gs| C0 / τ`, **chosen before the output**, such
that for every `θ ∉ E`, every output operand `o`, every tensor `P` and every `N` with `OwnDecomp ⟨gs, o⟩ j d P N`
(NORMN (N_opt) in the circuit's own spaces): `|⟨P, μ_θ^{⊗j}⟩| ≤ N h^j τ^{d/2}`.
The own spaces `ownSpace ⟨gs, o⟩ c` do not depend on `o` (`bondGen` and `size` read only `gs`), which is the whole point:
one set for all nodes (MLS / ADT "E_j depends on Γ and τ' only, not on g").

Proof plan.
* For each `σ ∈ shapes j d` choose `c σ ∈ chains j d` with `shapeOf (c σ) = σ` (`Finset.mem_image`, `Classical.choose`;
  for `σ ∉ shapes` anything). `dSp_spec hj : 1 ≤ d ∧ 8·3^d ≤ j`.
* `nu_own_frame ⟨gs, Opd.const 0⟩ hd hj (hc σ)`: frame `F σ` with `r = |gs|`, `Valid`, `D + 1 = d`, and
  `ownSpace ⟨gs, const 0⟩ (canonChain j σ) T → Mem T`. Note `ownSpace ⟨gs, o⟩ = ownSpace ⟨gs, const 0⟩` by `rfl`.
* `nu_frame_level μ … (F σ) hval`: `E σ` with `|E σ| ≤ |Θ| (d |gs| C0 / τ)`, and off `E σ` for `π = 1`
  (`TFrame.perm F 1 = F`: `Equiv.trans_refl`) `|tEval T| ≤ tNorm T h^j √τ^d` for `T ∈ F σ`.
* `E = (shapes j d).biUnion E`: `card_biUnion_le`, `nu_card_shapes_le : |shapes| ≤ (j+1)^d`, `spineMass`.
* Off `E`: from `OwnDecomp`: `P = symT (∑_σ t σ)`; `nu_tEval_symT`, `nu_tEval_finsum`, triangle inequality
  (`Finset.abs_sum_le_sum_abs`), the per-shape bound, `∑ tNorm (t σ) ≤ N` times `h^j √τ^d ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- **ADT Lemma 3.2, one degree.** -/
theorem own_level_unif (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ)
    (gs : List (Gate ι)) {j : ℕ} (hj : 24 ≤ j) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * spineMass j (dSp j) gs.length C0 τ ∧
      ∀ θ ∉ E, ∀ (o : Opd ι) (P : (Fin j → ι) → ℝ) (N : ℝ), OwnDecomp (⟨gs, o⟩ : Circuit ι) j (dSp j) P N →
        |tEval P (μ θ)| ≤ N * h ^ j * Real.sqrt τ ^ dSp j := by
  obtain ⟨hd, hj8⟩ := dSp_spec hj
  set d := dSp j
  set r := gs.length
  -- one circuit-own frame per shape (for shapes outside the window the frame is irrelevant)
  have hfr : ∀ σ : List ℕ, ∃ F : TFrame ι j r, σ ∈ shapes j d → (F.Valid ∧ F.D + 1 = d ∧
      ∀ T : (Fin j → ι) → ℝ, ownSpace (⟨gs, Opd.const 0⟩ : Circuit ι) (canonChain j σ) T → F.Mem T) := by
    intro σ
    by_cases hσ : σ ∈ shapes j d
    · obtain ⟨c, hc, hcs⟩ := Finset.mem_image.1 hσ
      obtain ⟨F, hV, hDF, hFm⟩ := nu_own_frame (⟨gs, Opd.const 0⟩ : Circuit ι) hd hj8 hc
      refine ⟨F, fun _ => ⟨hV, hDF, fun T hT => hFm T ?_⟩⟩
      rw [hcs]
      exact hT
    · exact ⟨⟨0, fun _ => 0, j, finCongr (by simp [pl]), fun _ _ _ => 0⟩, fun h => absurd h hσ⟩
  choose F hFr using hfr
  -- the exceptional set of each shape
  have hE : ∀ σ : List ℕ, ∃ E : Finset Θ, σ ∈ shapes j d →
      ((E.card : ℝ) ≤ Fintype.card Θ * ((d : ℝ) * r * C0 / τ) ∧
        ∀ θ ∉ E, ∀ (π : Equiv.Perm (Fin j)) (T : (Fin j → ι) → ℝ), ((F σ).perm π).Mem T →
          |tEval T (μ θ)| ≤ tNorm T * h ^ j * Real.sqrt τ ^ d) := by
    intro σ
    by_cases hσ : σ ∈ shapes j d
    · obtain ⟨hV, hDF, -⟩ := hFr σ hσ
      obtain ⟨E, hcard, hoff⟩ := nu_frame_level μ hh hμ hC0 hF hτ (F σ) hV
      rw [hDF] at hcard hoff
      exact ⟨E, fun _ => ⟨hcard, hoff⟩⟩
    · exact ⟨∅, fun h => absurd h hσ⟩
  choose Ex hEx using hE
  refine ⟨(shapes j d).biUnion Ex, ?_, ?_⟩
  · -- counting: at most `(j+1)^d` shapes, each with `|Θ| d r C0 / τ` exceptional points
    have hcs : ((shapes j d).card : ℝ) ≤ ((j : ℝ) + 1) ^ d := by
      have := nu_card_shapes_le j d
      exact_mod_cast (by simpa using this)
    have hnn : 0 ≤ (Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC0) hτ.le)
    calc (((shapes j d).biUnion Ex).card : ℝ)
        ≤ ∑ σ ∈ shapes j d, ((Ex σ).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ σ ∈ shapes j d, (Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ) :=
          Finset.sum_le_sum fun σ hσ => (hEx σ hσ).1
      _ = ((shapes j d).card : ℝ) * ((Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((j : ℝ) + 1) ^ d * ((Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ)) :=
          mul_le_mul_of_nonneg_right hcs hnn
      _ = Fintype.card Θ * spineMass j d r C0 τ := by unfold spineMass; ring
  · -- off the exceptional set: split the decomposition over shapes
    intro θ hθ o P N hP
    have hθσ : ∀ σ ∈ shapes j d, θ ∉ Ex σ := fun σ hσ h => hθ (Finset.mem_biUnion.2 ⟨σ, hσ, h⟩)
    obtain ⟨t, ht, hsym, hsum⟩ := hP
    have hPeq : P = symT (fun w' => ∑ σ ∈ shapes j d, t σ w') := funext hsym
    have hPe : tEval P (μ θ) = ∑ σ ∈ shapes j d, tEval (t σ) (μ θ) := by
      rw [hPeq, nu_tEval_symT, nu_tEval_finsum]
    have hnn : 0 ≤ h ^ j * Real.sqrt τ ^ d := mul_nonneg (pow_nonneg hh.le _) (pow_nonneg (Real.sqrt_nonneg _) _)
    calc |tEval P (μ θ)| = |∑ σ ∈ shapes j d, tEval (t σ) (μ θ)| := by rw [hPe]
      _ ≤ ∑ σ ∈ shapes j d, |tEval (t σ) (μ θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ shapes j d, tNorm (t σ) * h ^ j * Real.sqrt τ ^ d := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hperm : (F σ).perm 1 = F σ := by
            unfold TFrame.perm
            congr 1
          have hmem : ((F σ).perm 1).Mem (t σ) := by
            rw [hperm]
            exact (hFr σ hσ).2.2 (t σ) (ht σ hσ)
          exact (hEx σ hσ).2 θ (hθσ σ hσ) 1 (t σ) hmem
      _ = (∑ σ ∈ shapes j d, tNorm (t σ)) * (h ^ j * Real.sqrt τ ^ d) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ N * (h ^ j * Real.sqrt τ ^ d) := mul_le_mul_of_nonneg_right hsum hnn
      _ = N * h ^ j * Real.sqrt τ ^ d := by ring

end GwExponent.Algebra

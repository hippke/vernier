-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuFrameLevel
import GwExponent.Algebra.SpineMarkov

/-!
# One degree under the existence hypothesis (N*) (package `NuDegree`)

Source: NORMN.md Thm 3 and Thm 4 proofs (one degree `j`): exceptional set = union over the `|Ω|` orbit
representatives; off it, by `Sym`-invariance of `μ^{⊗j}`, `|⟨Sym(∑ t_F), μ^{⊗j}⟩| ≤ ∑ ‖t_F‖ h^j τ^{d/2}`.

Statement `nu_degree_level`: frames `Fr : Ω → TFrame ι j r`, all valid with `D + 1 = d`; a decomposition
`NuDecomp P Fr N ε`. Then there are an error tensor `Er` with `‖Er‖ ≤ ε` and `E` with
`|E| ≤ |Θ| |Ω| d r C0/τ` such that off `E`: `|⟨P, μ_θ^{⊗j}⟩ - ⟨Er, μ_θ^{⊗j}⟩| ≤ N h^j √τ^d`.

Proof plan. `obtain ⟨t, Er, hmem, hP, hcost, hEr⟩ := hdec`. For each `ρ` choose `E ρ` by `nu_frame_level`
(`choose` on `fun ρ => nu_frame_level μ hh hμ hC0 hF hτ (Fr ρ) (hval ρ).1`); rewrite `(Fr ρ).D + 1 = d`.
`E := univ.biUnion E`, mass by `card_biUnion_le_real` (SpineMarkov) and `Finset.sum_const`, `card_univ`.
Off `E` (so `θ ∉ E ρ` for all `ρ`, `Finset.mem_biUnion`): `tEval P = tEval (symT X) + tEval Er`
(`funext` from `hP`, `nu_tEval_add`), `tEval (symT X) = tEval X = ∑_ρ ∑_π tEval (t ρ π)` (`nu_tEval_symT`,
`nu_tEval_finsum` twice), `|∑| ≤ ∑ |·|` (`Finset.abs_sum_le_sum_abs`), each term `≤ ‖t ρ π‖ h^j √τ^d`, sum
`≤ N h^j √τ^d` by `hcost` (`Finset.sum_mul`, `mul_le_mul_of_nonneg_right`, positivity of `h^j √τ^d`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {j r : ℕ}

theorem nu_degree_level (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ)
    {Ω : Type*} [Fintype Ω] (Fr : Ω → TFrame ι j r) {d : ℕ}
    (hval : ∀ ρ, (Fr ρ).Valid ∧ (Fr ρ).D + 1 = d) {P : (Fin j → ι) → ℝ} {N ε : ℝ}
    (hdec : NuDecomp P Fr N ε) :
    ∃ Er : (Fin j → ι) → ℝ, tNorm Er ≤ ε ∧
      ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (Fintype.card Ω * (d * r * C0 / τ)) ∧
        ∀ θ ∉ E, |tEval P (μ θ) - tEval Er (μ θ)| ≤ N * h ^ j * Real.sqrt τ ^ d := by
  obtain ⟨t, Er, hmem, hP, hcost, hEr⟩ := hdec
  have hdval : ∀ ρ, (Fr ρ).D + 1 = d := fun ρ => (hval ρ).2
  choose E hE using fun ρ => nu_frame_level μ hh hμ hC0 hF hτ (Fr ρ) (hval ρ).1
  refine ⟨Er, hEr, univ.biUnion E, ?_, ?_⟩
  · -- mass: each `E ρ` has at most `|Θ| d r C0/τ` points, and there are `|Ω|` of them
    have hB := card_biUnion_le_real (univ : Finset Ω) E
      (fun _ => (Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ)) (fun ρ _ => by
        have h1 := (hE ρ).1
        rw [hdval ρ] at h1
        exact h1)
    calc ((univ.biUnion E).card : ℝ)
        ≤ ∑ _ ∈ (univ : Finset Ω), (Fintype.card Θ : ℝ) * ((d : ℝ) * r * C0 / τ) := hB
      _ = Fintype.card Θ * (Fintype.card Ω * ((d : ℝ) * r * C0 / τ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · intro θ hθ
    have hθE : ∀ ρ, θ ∉ E ρ := fun ρ hm => hθ (Finset.mem_biUnion.2 ⟨ρ, Finset.mem_univ _, hm⟩)
    -- split off the error tensor and the symmetrised part
    have hPeq : P = fun w => symT (fun w' => ∑ ρ, ∑ π, t ρ π w') w + Er w := funext hP
    have hsplit : tEval P (μ θ)
        = tEval (symT (fun w' => ∑ ρ, ∑ π, t ρ π w')) (μ θ) + tEval Er (μ θ) := by
      rw [hPeq]
      exact nu_tEval_add _ _ _
    -- the symmetrisation does not change the evaluation, and evaluation is linear in the terms
    have hX : tEval (fun w' => ∑ ρ, ∑ π, t ρ π w') (μ θ) = ∑ ρ, ∑ π, tEval (t ρ π) (μ θ) := by
      rw [nu_tEval_finsum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [nu_tEval_finsum]
    -- each term is bounded by its norm times the level bound of its frame
    have hterm : ∀ ρ π, |tEval (t ρ π) (μ θ)| ≤ tNorm (t ρ π) * (h ^ j * Real.sqrt τ ^ d) := by
      intro ρ π
      have h1 := (hE ρ).2 θ (hθE ρ) π (t ρ π) (hmem ρ π)
      rw [hdval ρ] at h1
      calc |tEval (t ρ π) (μ θ)| ≤ tNorm (t ρ π) * h ^ j * Real.sqrt τ ^ d := h1
        _ = tNorm (t ρ π) * (h ^ j * Real.sqrt τ ^ d) := by ring
    have hbound : |∑ ρ, ∑ π, tEval (t ρ π) (μ θ)| ≤ N * (h ^ j * Real.sqrt τ ^ d) := by
      have hnn : 0 ≤ h ^ j * Real.sqrt τ ^ d :=
        mul_nonneg (pow_nonneg hh.le j) (pow_nonneg (Real.sqrt_nonneg τ) d)
      calc |∑ ρ, ∑ π, tEval (t ρ π) (μ θ)|
          ≤ ∑ ρ, ∑ π, |tEval (t ρ π) (μ θ)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun ρ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ ρ, ∑ π, tNorm (t ρ π) * (h ^ j * Real.sqrt τ ^ d) :=
            Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun π _ => hterm ρ π
        _ = (∑ ρ, ∑ π, tNorm (t ρ π)) * (h ^ j * Real.sqrt τ ^ d) := by
            simp only [Finset.sum_mul]
        _ ≤ N * (h ^ j * Real.sqrt τ ^ d) := mul_le_mul_of_nonneg_right hcost hnn
    rw [hsplit, add_sub_cancel_right, nu_tEval_symT, hX]
    calc |∑ ρ, ∑ π, tEval (t ρ π) (μ θ)| ≤ N * (h ^ j * Real.sqrt τ ^ d) := hbound
      _ = N * h ^ j * Real.sqrt τ ^ d := by ring

end GwExponent.Algebra

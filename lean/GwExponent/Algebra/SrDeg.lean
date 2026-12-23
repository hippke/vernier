-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrThm2
import GwExponent.Algebra.TreeCore
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.Walsh

/-!
# All degrees at once with the split rank in place of the circuit size (package `SrDeg`)

Source: BLOCKSYS.md sect. 2, Thm 2 ("Hence, under the hypotheses of TREE Thm B ...") = TREE Thm B's degree step
with the closure spaces as node spaces, `s = sr_δ`, `N_s = 1`. No circuit, no H1 (a cube function's Walsh tensor is
multilinear by construction).

Statement. Labels as in `tree_core`; any cube function `f`, any admissible rule `δ`. There is one label set `E` with
`|E| ≤ |Θ| (7 jhi + kLeaf b) sr_δ 1² C0 / τ` (`τ = treeTau b jhi 1 H ε`, `sr_δ = srDim δ b jhi (walshT f)`) such
that off `E`, `|f_j(μ_θ)| ≤ ε σ` for every `8 ≤ j ≤ jhi` (`σ² = nullVar f`).

Proof plan (as `tree_degree`, TreeDeg). `sr_splitSys hδ (walshT f) (fun j _ => walshT_setSub f j)` with
`s := srDim δ b jhi (walshT f)` and `hs` from `Finset.le_sup` (unfold `srDim`); get `G`, `hGspan`, `hS`.
`tree_core μ hh hμ hC0 hF hb hj le_rfl hH1 hH he0 he1 G hS` (`N_s = 1`, `1 ≤ 1`). For `θ ∉ E`, `j ∈ [8, jhi]`:
`x = walshT f j` is in the closure (`srClosure_gen`) hence `InSpanG (G j) x`; `nu_tEval_walshT` (`= j! f_j`) and
`nu_tNormSq_walshT` (`= j! ‖f_j‖²`), `degNormSq_le_nullVar` (`j ≥ 1`); then the arithmetic of `tree_degree`
verbatim (divide `j! |f_j| ≤ ε √(j!) √(j! σ²)` by `j! > 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem sr_degree (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {H eps : ℝ} {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi) (hH1 : 1 ≤ H)
    (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ)) (he0 : 0 < eps) (he1 : eps ≤ 1)
    (f : (ι → Bool) → ℝ) {δ : Finset ι → SrDatum ι} (hδ : IsSrRule b jhi δ) :
    ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ *
        ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT f) * (1 : ℝ) ^ 2 * C0 / treeTau b jhi 1 H eps) ∧
      ∀ θ ∉ E, ∀ j ∈ Icc 8 jhi, |degPart f j (μ θ)| ≤ eps * Real.sqrt (nullVar f) := by
  -- the closure spaces of the Walsh tensor form a split system with one block per size (Thm 2)
  have hQ : ∀ j ∈ Icc 8 jhi, walshT f j ∈ setSub j := fun j _ => walshT_setSub f j
  have hs : ∀ k ∈ Icc 8 jhi,
      Module.finrank ℝ (srClosure δ b jhi (walshT f) k) ≤ srDim δ b jhi (walshT f) := by
    intro k hk
    unfold srDim
    exact Finset.le_sup (f := fun k => Module.finrank ℝ (srClosure δ b jhi (walshT f) k)) hk
  obtain ⟨G, hGspan, hS⟩ := sr_splitSys hδ (walshT f) hQ hs
  obtain ⟨E, hE, hθ⟩ := tree_core μ hh hμ hC0 hF hb hj le_rfl hH1 hH he0 he1 G hS
  refine ⟨E, ?_, fun θ hθE j hjI => ?_⟩
  · simpa using hE
  have hjI' := Finset.mem_Icc.1 hjI
  have hspan : InSpanG (G j) (walshT f j) := hGspan j hjI (walshT f j) (srClosure_gen δ b jhi (walshT f) j hjI)
  have key := hθ θ hθE j hjI (walshT f j) hspan
  rw [nu_tEval_walshT, nu_tNormSq_walshT] at key
  have hD : degNormSq f j ≤ nullVar f := degNormSq_le_nullVar f (by omega)
  have hF0 : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hFpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hsq : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt hF0
  have hsqrtD : Real.sqrt ((j.factorial : ℝ) * degNormSq f j) ≤
      Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f) := by
    rw [Real.sqrt_mul hF0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _)
  have hbound : |(j.factorial : ℝ) * degPart f j (μ θ)| ≤
      (j.factorial : ℝ) * (eps * Real.sqrt (nullVar f)) := by
    refine key.trans ?_
    calc eps * Real.sqrt (j.factorial : ℝ) * Real.sqrt ((j.factorial : ℝ) * degNormSq f j)
        ≤ eps * Real.sqrt (j.factorial : ℝ) *
            (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f)) :=
          mul_le_mul_of_nonneg_left hsqrtD (mul_nonneg he0.le (Real.sqrt_nonneg _))
      _ = eps * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ)) *
            Real.sqrt (nullVar f) := by ring
      _ = (j.factorial : ℝ) * (eps * Real.sqrt (nullVar f)) := by rw [hsq]; ring
  rw [abs_mul, abs_of_pos hFpos] at hbound
  exact le_of_mul_le_mul_left hbound hFpos

end GwExponent.Algebra

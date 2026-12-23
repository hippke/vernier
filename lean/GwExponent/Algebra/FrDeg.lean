-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrThm2
import GwExponent.Algebra.TreeCore
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.SrSetSub

/-!
# Degree step for an arbitrary comparison function `q`, relative to its own degree norms (package `FrDeg`)

Source: MSR.md sect. 5, Thm R, proof, first step: "Run SPLIT Thm 3 / BLOCKSYS Thm 3' on the system of q. Off the
exceptional set E, |g_j(μ_θ)| ≤ ε σ_0" — here in the scale-free form `|g_j(μ_θ)| ≤ ε ‖g_j‖`; the comparison with
`σ_0` (the root constant `N_0` of Thm R) is made in FrThm.

Statement. Labels as in `tree_core` / `sr_degree`; ANY cube function `q`, any admissible rule `δ`. There is one label
set `E` with `|E| ≤ |Θ| (7 jhi + kLeaf b) sr_δ(q) 1² C0 / τ` (`τ = treeTau b jhi 1 H ε`, `sr_δ(q) = srDim δ b jhi
(walshT q)`) such that off `E`, `|q_j(μ_θ)| ≤ ε √(‖q_j‖²)` for every `8 ≤ j ≤ jhi` (`‖q_j‖² = degNormSq q j`).

Proof plan. The proof of `sr_degree` (SrDeg.lean) up to `key`, with `f := q`: `sr_splitSys hδ (walshT q)
(fun j _ => walshT_setSub q j) hs` (`hs` from `Finset.le_sup`, unfold `srDim`), `tree_core … G hS`, then for
`θ ∉ E`, `j ∈ [8, jhi]`: `x = walshT q j ∈ closure` (`srClosure_gen`), `InSpanG (G j) x` (`hGspan`), `key`
rewritten with `nu_tEval_walshT` (`j! q_j(y)`) and `nu_tNormSq_walshT` (`j! ‖q_j‖²`):
`|j! q_j| ≤ ε √(j!) √(j! ‖q_j‖²) = j! ε √‖q_j‖²` (`Real.sqrt_mul`, `Real.mul_self_sqrt`); divide by `j! > 0`
(`abs_mul`, `abs_of_pos`, `le_of_mul_le_mul_left`). Simpler than `sr_degree`: no `degNormSq_le_nullVar` step.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem fr_degree (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {H eps : ℝ} {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi) (hH1 : 1 ≤ H)
    (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ)) (he0 : 0 < eps) (he1 : eps ≤ 1)
    (q : (ι → Bool) → ℝ) {δ : Finset ι → SrDatum ι} (hδ : IsSrRule b jhi δ) :
    ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ *
        ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT q) * (1 : ℝ) ^ 2 * C0 / treeTau b jhi 1 H eps) ∧
      ∀ θ ∉ E, ∀ j ∈ Icc 8 jhi, |degPart q j (μ θ)| ≤ eps * Real.sqrt (degNormSq q j) := by
  -- the closure spaces of the Walsh tensor of `q` form a split system with one block per size
  have hQ : ∀ j ∈ Icc 8 jhi, walshT q j ∈ setSub j := fun j _ => walshT_setSub q j
  have hs : ∀ k ∈ Icc 8 jhi,
      Module.finrank ℝ (srClosure δ b jhi (walshT q) k) ≤ srDim δ b jhi (walshT q) := by
    intro k hk
    unfold srDim
    exact Finset.le_sup (f := fun k => Module.finrank ℝ (srClosure δ b jhi (walshT q) k)) hk
  obtain ⟨G, hGspan, hS⟩ := sr_splitSys hδ (walshT q) hQ hs
  obtain ⟨E, hE, hθ⟩ := tree_core μ hh hμ hC0 hF hb hj le_rfl hH1 hH he0 he1 G hS
  refine ⟨E, ?_, fun θ hθE j hjI => ?_⟩
  · simpa using hE
  have hjI' := Finset.mem_Icc.1 hjI
  have hspan : InSpanG (G j) (walshT q j) := hGspan j hjI (walshT q j) (srClosure_gen δ b jhi (walshT q) j hjI)
  have key := hθ θ hθE j hjI (walshT q j) hspan
  rw [nu_tEval_walshT, nu_tNormSq_walshT] at key
  have hF0 : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hFpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hsq : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt hF0
  have hbound : |(j.factorial : ℝ) * degPart q j (μ θ)| ≤
      (j.factorial : ℝ) * (eps * Real.sqrt (degNormSq q j)) := by
    refine key.trans (le_of_eq ?_)
    rw [Real.sqrt_mul hF0]
    calc eps * Real.sqrt (j.factorial : ℝ) * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (degNormSq q j))
        = eps * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ)) * Real.sqrt (degNormSq q j) := by
          ring
      _ = (j.factorial : ℝ) * (eps * Real.sqrt (degNormSq q j)) := by rw [hsq]; ring
  rw [abs_mul, abs_of_pos hFpos] at hbound
  exact le_of_mul_le_mul_left hbound hFpos

end GwExponent.Algebra

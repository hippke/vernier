-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutReindex
import GwExponent.Algebra.CutSym
import GwExponent.Algebra.CutSplit
import GwExponent.Algebra.CutMatrix

/-!
# LOWER.md Lemma 3.1 (single-cut transfer), generic form (package `CutTransfer`)

Let `T` be set-multilinear for the colouring `χ : ι → κ`, of flattening rank `≤ R` across `(A | Aᶜ)`, and let
`μ` satisfy frame bounds at word lengths `|A|` and `|Aᶜ|` with constants `KA`, `KB`. Then
`E_θ |T(μ_θ)| ≤ √( KA/|A|! · KB/|Aᶜ|! · R ) ‖T‖`.

Proof plan.
1. Side frames: `frameBoundOn_of_card μ (card_sideA A) hA : FrameBoundOn μ (SideA A) KA`, then
   `frameSupp_of_sym … χ Subtype.val Subtype.val_injective` gives the constant `KA / |A|!` on coefficients
   supported on side sections (rewrite `Fintype.card (SideA A) = A.card` with `card_sideA`). Same for `B`
   (`card_sideB`).
2. Apply `matrix_transfer` with `P := IsSecOn χ Subtype.val` on `SideA A → ι`, `Q` likewise on
   `SideB A → ι`, `x θ a := ∏ c, μ θ (a c)`, `z θ b := ∏ c, μ θ (b c)`, `M := flat A T` (support from
   `flat_setML`, factorisation from `flat_of_cutRank`). The side hypotheses `hx`, `hz` are exactly
   `FrameBoundSupp` after unfolding `tEval`, `tNormSq`.
3. Rewrite the left side with `tEval_eq_flat` (reassociate the products, `mul_assoc`) and the right side with
   `tNormSq_eq_flat`; `tNorm`, `resp` unfold. The constants: `KA / A.card ! ≥ 0` (`div_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem cut_transfer (μ : Θ → ι → ℝ) (χ : ι → κ) (A : Finset κ) {KA KB : ℝ} (hKA : 0 ≤ KA)
    (hKB : 0 ≤ KB) (hA : FrameBound μ A.card KA) (hB : FrameBound μ Aᶜ.card KB) {R : ℕ}
    (T : (κ → ι) → ℝ) (hT : SetML χ T) (hR : CutRankLE A R T) :
    resp μ T ≤
      Real.sqrt (KA / (A.card.factorial : ℝ) * (KB / (Aᶜ.card.factorial : ℝ)) * R) * tNorm T := by
  -- side frames: the frame bound on each side, restricted to coefficients on sections, gains `1/|side|!`
  have hFA : FrameBoundOn μ (SideA A) KA := frameBoundOn_of_card μ (card_sideA A) hA
  have hFB : FrameBoundOn μ (SideB A) KB := frameBoundOn_of_card μ (card_sideB A) hB
  have hxA : FrameBoundSupp μ (SideA A) (IsSecOn χ Subtype.val) (KA / (A.card.factorial : ℝ)) := by
    have h := frameSupp_of_sym μ hFA χ Subtype.val Subtype.val_injective
    rwa [card_sideA] at h
  have hzB : FrameBoundSupp μ (SideB A) (IsSecOn χ Subtype.val) (KB / (Aᶜ.card.factorial : ℝ)) := by
    have h := frameSupp_of_sym μ hFB χ Subtype.val Subtype.val_injective
    rwa [card_sideB] at h
  -- matrix transfer on the flattening
  obtain ⟨u, v, huv⟩ := flat_of_cutRank A hR
  have key := matrix_transfer (IsSecOn χ Subtype.val) (IsSecOn χ Subtype.val)
    (fun θ (a : SideA A → ι) => ∏ c, μ θ (a c)) (fun θ (b : SideB A → ι) => ∏ c, μ θ (b c))
    (KA := KA / (A.card.factorial : ℝ)) (KB := KB / (Aᶜ.card.factorial : ℝ))
    (div_nonneg hKA (Nat.cast_nonneg _)) (div_nonneg hKB (Nat.cast_nonneg _))
    (fun c hc => hxA c hc) (fun c hc => hzB c hc) (flat A T)
    (fun a b h => flat_setML A hT a b h) u v huv
  -- identify both sides with the flattening
  have hL : resp μ T = eθ (fun θ => |∑ a : SideA A → ι, ∑ b : SideB A → ι,
      flat A T a b * (∏ c, μ θ (a c)) * (∏ c, μ θ (b c))|) := by
    unfold resp
    refine congrArg eθ (funext fun θ => ?_)
    rw [tEval_eq_flat]
  have hN : tNorm T = Real.sqrt (∑ a : SideA A → ι, ∑ b : SideB A → ι, flat A T a b ^ 2) := by
    unfold tNorm
    rw [tNormSq_eq_flat]
  rw [hL, hN]
  exact key

end GwExponent.Algebra

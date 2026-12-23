-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamGlue

/-!
# `1 - Π_X` preserves the cut rank on a nested or disjoint side (package `LamProjPreserve`, part Lam)

Statement. If `CutRankLE Y R T` and (`X ⊆ Y` or `Disjoint X Y`) then `CutRankLE Y R (T - projX X e T)`, for any `e`.
(QCANCEL Thm L proof: "each factor `1 - Π` acts inside `X_k` or inside `X_kᶜ` ... `rk((O ⊗ O')M) ≤ rk M`".)

Proof plan. Write `T w = ∑_r u r w * v r w` (`u r` RowsDep `Y`, `v r` RowsDep `Yᶜ`).
* Case `X ⊆ Y`: `glue X a w` agrees with `w` on `Yᶜ ⊆ Xᶜ` (`glue_of_not_mem`), so
  `v r (glue X a w) = v r w`. Hence `projX X e T = ∑_r (projX X e (u r)) * v r` pointwise (`Finset.mul_sum`, `Finset.sum_comm`),
  and `T - projX X e T = ∑_r (u r - projX X e (u r)) * v r`. New left factors `u' r = u r - projX X e (u r)` are RowsDep `Y`:
  if `w, w'` agree on `Y` then `(splitW X w).1 = (splitW X w').1` (rows of `X ⊆ Y`) and `glue X a w`, `glue X a w'` agree
  on `Y` (`glue_of_mem`/`glue_of_not_mem`), so `u r (glue X a w) = u r (glue X a w')`.
* Case `Disjoint X Y`: then `X ⊆ Yᶜ` (`Finset.subset_compl_iff_disjoint_right`); symmetric, with `u r (glue X a w) = u r w`
  and new right factors `v r - projX X e (v r)` RowsDep `Yᶜ`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `projX` preserves `RowsDep Z` when `X ⊆ Z`: the output depends on `w` only through the rows in `Z`. -/
private lemma projX_rowsDep {X Z : Finset κ} (hXZ : X ⊆ Z) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ)
    {g : (κ → ι) → ℝ} (hg : RowsDep Z g) : RowsDep Z (projX X e g) := by
  intro w w' hw
  have hsplit : (splitW X w).1 = (splitW X w').1 := by
    funext a
    simp only [splitW, Equiv.piEquivPiSubtypeProd_apply]
    exact hw a.1 (hXZ a.2)
  have hglue : ∀ a : SideA X → ι, g (glue X a w) = g (glue X a w') := fun a =>
    hg _ _ (fun c hc => by
      by_cases hcX : c ∈ X
      · rw [glue_of_mem X a w c hcX, glue_of_mem X a w' c hcX]
      · rw [glue_of_not_mem X a w c hcX, glue_of_not_mem X a w' c hcX]
        exact hw c hc)
  simp only [projX, hsplit, hglue]

/-- Right-factor version: `projX X e (f * g) = projX X e f * g` when `g` is unchanged by `glue X a`. -/
private lemma projX_mul_of_right_const {X : Finset κ} {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ)
    (f g : (κ → ι) → ℝ) (w : κ → ι) (hg : ∀ a : SideA X → ι, g (glue X a w) = g w) :
    projX X e (fun w' => f w' * g w') w = projX X e f w * g w := by
  simp only [projX, hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Left-factor version: `projX X e (f * g) = f * projX X e g` when `f` is unchanged by `glue X a`. -/
private lemma projX_mul_of_left_const {X : Finset κ} {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ)
    (f g : (κ → ι) → ℝ) (w : κ → ι) (hf : ∀ a : SideA X → ι, f (glue X a w) = f w) :
    projX X e (fun w' => f w' * g w') w = f w * projX X e g w := by
  simp only [projX, hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem cutRank_sub_projX {X Y : Finset κ} (hXY : X ⊆ Y ∨ Disjoint X Y) {R R' : ℕ}
    (e : Fin R' → (SideA X → ι) → ℝ) {T : (κ → ι) → ℝ} (hT : CutRankLE Y R T) :
    CutRankLE Y R (T - projX X e T) := by
  obtain ⟨u, v, hu, hv, hTuv⟩ := hT
  have hTsum : T = ∑ r, (fun w => u r w * v r w) := funext fun w => by
    rw [hTuv w, Finset.sum_apply]
  rcases hXY with h | h
  · -- `X ⊆ Y`: the right factors `v r` are unchanged by `glue X a`, the left ones are projected.
    have hXc : ∀ c ∈ Yᶜ, c ∉ X := fun c hc hcX => (Finset.mem_compl.mp hc) (h hcX)
    have key : ∀ w, projX X e T w = ∑ r, projX X e (u r) w * v r w := by
      intro w
      rw [hTsum, projX_sum X e, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => projX_mul_of_right_const e (u r) (v r) w (fun a => ?_)
      exact hv r _ _ (fun c hc => glue_of_not_mem X a w c (hXc c hc))
    refine ⟨fun r => u r - projX X e (u r), v, fun r => ?_, hv, fun w => ?_⟩
    · show RowsDep Y (u r - projX X e (u r))
      intro w w' hw
      show u r w - projX X e (u r) w = u r w' - projX X e (u r) w'
      rw [hu r w w' hw, projX_rowsDep h e (hu r) w w' hw]
    · show (T - projX X e T) w = ∑ r, (u r - projX X e (u r)) w * v r w
      rw [Pi.sub_apply, key w, hTuv w]
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  · -- `Disjoint X Y`: the left factors `u r` are unchanged by `glue X a`, the right ones are projected.
    have hXY' : ∀ c ∈ Y, c ∉ X := fun c hc hcX => Finset.disjoint_left.mp h hcX hc
    have hXc : X ⊆ Yᶜ := fun c hcX => Finset.mem_compl.mpr (fun hcY => Finset.disjoint_left.mp h hcX hcY)
    have key : ∀ w, projX X e T w = ∑ r, u r w * projX X e (v r) w := by
      intro w
      rw [hTsum, projX_sum X e, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => projX_mul_of_left_const e (u r) (v r) w (fun a => ?_)
      exact hu r _ _ (fun c hc => glue_of_not_mem X a w c (hXY' c hc))
    refine ⟨u, fun r => v r - projX X e (v r), hu, fun r => ?_, fun w => ?_⟩
    · show RowsDep Yᶜ (v r - projX X e (v r))
      intro w w' hw
      show v r w - projX X e (v r) w = v r w' - projX X e (v r) w'
      rw [hv r w w' hw, projX_rowsDep hXc e (hv r) w w' hw]
    · show (T - projX X e T) w = ∑ r, u r w * (v r - projX X e (v r)) w
      rw [Pi.sub_apply, key w, hTuv w]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end GwExponent.Algebra

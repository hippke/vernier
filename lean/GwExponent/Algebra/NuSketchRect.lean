-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchDefs

/-!
# Closure properties of rectangle transcripts (package `NuSketchRect`)

Source: TL.md Thm 2.1 proof (round 0: every column writes its local statistic; then the protocol of `G_2` runs
with `G_1` computed from the board) and Cor 2.3 step 3 (passes simulated one after another).

Statements.
* `nus_rect_const`: a constant transcript is rectangular.
* `nus_rect_local`: the vector of block-local statistics `x ↦ (b ↦ s b x)` is rectangular.
* `nus_rect_seq`: if `H₁` is rectangular and every `H₂ a` is, then `x ↦ (H₁ x, H₂ (H₁ x) x)` is.
* `nus_rect_seq'`: the same with an arbitrary read-out `φ` of the first transcript: `x ↦ (H₁ x, H₂ (φ (H₁ x)) x)`.

Proof plan. Unfold `RectTranscript`. `nus_rect_local`: for `b' ≠ b` the mixed input agrees with `x` on block `b'`;
for `b' = b` it agrees with `y`, and `s b y = s b x` from the hypothesis (`funext`, `congrFun`). `nus_rect_seq`: from
`(H₁ x, H₂ (H₁ x) x) = (H₁ y, H₂ (H₁ y) y)` (`Prod.mk.injEq`) get `H₁ x = H₁ y`; the mixed input `z` has
`H₁ z = H₁ x` (`hH₁`), then `H₂ (H₁ x) z = H₂ (H₁ x) x` by `hH₂ (H₁ x)` applied to `x, y` (rewrite `H₁ y = H₁ x`).
`nus_rect_seq'` is `nus_rect_seq` with `H₂' a = H₂ (φ a)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [DecidableEq κ]

/-- A constant transcript is rectangular: every input gives the same value. -/
theorem nus_rect_const {T : Type*} (blk : ι → κ) (t : T) : RectTranscript blk (fun _ : ι → Bool => t) := by
  intro x y b _
  rfl

/-- The block-local statistic `x ↦ (b ↦ s b x)` is rectangular, since `s b` only sees block `b`. -/
theorem nus_rect_local {A : Type*} (blk : ι → κ) (s : κ → (ι → Bool) → A)
    (hs : ∀ b (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → s b x = s b y) :
    RectTranscript blk (fun x b => s b x) := by
  intro x y b hxy
  have hyx : s b x = s b y := congrFun hxy b
  funext b'
  dsimp only
  by_cases hbb : b' = b
  · -- the mixed input agrees with `y` on block `b' = b`
    have hy : ∀ j, blk j = b' → (if blk j = b then y j else x j) = y j := fun j hj => by
      rw [hbb] at hj
      simp [hj]
    rw [hs b' _ y hy, hbb]
    exact hyx.symm
  · -- the mixed input agrees with `x` on block `b'`
    have hx : ∀ j, blk j = b' → (if blk j = b then y j else x j) = x j := fun j hj => by
      have hne : ¬ blk j = b := by rw [hj]; exact hbb
      simp [hne]
    exact hs b' _ x hx

/-- Rectangularity is preserved by sequential composition: the second transcript, with the first one
as a public input, is rectangular. -/
theorem nus_rect_seq {T₁ T₂ : Type*} (blk : ι → κ) (H₁ : (ι → Bool) → T₁) (hH₁ : RectTranscript blk H₁)
    (H₂ : T₁ → (ι → Bool) → T₂) (hH₂ : ∀ a, RectTranscript blk (H₂ a)) :
    RectTranscript blk (fun x => (H₁ x, H₂ (H₁ x) x)) := by
  intro x y b hxy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have hm1 : H₁ (fun j => if blk j = b then y j else x j) = H₁ x := hH₁ x y b h1
  have hy1 : H₂ (H₁ x) y = H₂ (H₁ x) x := by
    have h := h2.symm
    rw [← h1] at h
    exact h
  have hm2 : H₂ (H₁ x) (fun j => if blk j = b then y j else x j) = H₂ (H₁ x) x :=
    hH₂ (H₁ x) x y b hy1.symm
  simp only [Prod.mk.injEq]
  exact ⟨hm1, by rw [hm1]; exact hm2⟩

/-- Same as `nus_rect_seq` with an arbitrary read-out `φ` of the first transcript. -/
theorem nus_rect_seq' {T₁ T₂ B : Type*} (blk : ι → κ) (H₁ : (ι → Bool) → T₁) (hH₁ : RectTranscript blk H₁)
    (φ : T₁ → B) (H₂ : B → (ι → Bool) → T₂) (hH₂ : ∀ a, RectTranscript blk (H₂ a)) :
    RectTranscript blk (fun x => (H₁ x, H₂ (φ (H₁ x)) x)) := by
  exact nus_rect_seq blk H₁ hH₁ (fun a => H₂ (φ a)) (fun a => hH₂ (φ a))

end GwExponent.Algebra

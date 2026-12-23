-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# Block maps with infinitely many possible values (package `YlImage`)

The communication lemmas (`Streaming.weak_block`, `NuSketchChirpCore.nus_chirp_rect`) need a finite block type.
Interval and cube indices live in `ℤ` resp. `ℤ^d`; only the finitely many blocks that contain an input coordinate
matter. `ylImg blk` (YlDefs) takes values in the finite image of `blk`.

Statements.
* `yl_rect_image`: a rectangle transcript for `blk` is a rectangle transcript for `ylImg blk`.
* `yl_img_card`: the block of `b` under `ylImg blk` is the block of `b.val` under `blk`.
* `yl_img_card_le`: block sizes `≤ ℓ` for `blk` give block sizes `≤ ℓ` for `ylImg blk`.

Proof plan.
* `yl_rect_image`: unfold `RectTranscript`, `ylImg`; for `x y b` apply `hH x y b.val`; the mixed inputs agree
  because `ylImg blk j = b ↔ blk j = b.val` (`Subtype.ext_iff`); `funext`/`congr` on the `if`, `simp [Subtype.ext_iff]`.
* `yl_img_card`: `Finset.filter_congr` with the same equivalence. `yl_img_card_le`: rewrite with `yl_img_card`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The block of `j` under `ylImg blk` is the block value `b` exactly when `blk j = b.val`. -/
private theorem ylImg_eq_iff (blk : ι → κ) (j : ι) (b : {c // c ∈ (univ : Finset ι).image blk}) :
    ylImg blk j = b ↔ blk j = b.val := by
  rw [Subtype.ext_iff]
  rfl

/-- A rectangle transcript for `blk` is a rectangle transcript for the finite-valued map `ylImg blk`. -/
theorem yl_rect_image {T : Type*} (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H) :
    RectTranscript (ylImg blk) H := by
  intro x y b hxy
  have hfun : (fun j => if ylImg blk j = b then y j else x j)
      = (fun j => if blk j = b.val then y j else x j) := by
    funext j
    by_cases h : blk j = b.val
    · simp [h, (ylImg_eq_iff blk j b).2 h]
    · simp [h, mt (ylImg_eq_iff blk j b).1 h]
  rw [hfun]
  exact hH x y b.val hxy

/-- The block of `b` under `ylImg blk` has the same size as the block of `b.val` under `blk`. -/
theorem yl_img_card (blk : ι → κ) (b : {c // c ∈ (univ : Finset ι).image blk}) :
    (univ.filter (fun j => ylImg blk j = b)).card = (univ.filter (fun j => blk j = b.val)).card := by
  congr 1
  exact Finset.filter_congr (fun j _ => ylImg_eq_iff blk j b)

/-- Block sizes bounded by `ℓ` for `blk` give block sizes bounded by `ℓ` for `ylImg blk`. -/
theorem yl_img_card_le (blk : ι → κ) (ℓ : ℕ) (hℓ : ∀ c : κ, (univ.filter (fun j => blk j = c)).card ≤ ℓ)
    (b : {c // c ∈ (univ : Finset ι).image blk}) :
    (univ.filter (fun j => ylImg blk j = b)).card ≤ ℓ := by
  rw [yl_img_card]
  exact hℓ b.val

end GwExponent.Algebra

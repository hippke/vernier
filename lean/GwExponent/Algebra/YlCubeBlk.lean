-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# Block sizes of the cube partition (package `YlCubeBlk`)

Source: LOCALITY.md sect. 1 ("bounded initial input density"; "Give each cube of side `⌊c (n/h⁴)^{1/d}⌋` to one
party").

Statements (`s ≥ 1`).
* `yl_cube_iff`: `ylCube s o p = c ↔ ∀ i, c i s + o i ≤ p i < c i s + o i + s`.
* `yl_cube_blk`: at most `D` input terminals per site gives at most `D s^d` terminals per cube.

Proof plan.
* `yl_cube_iff`: `funext_iff` and the one-dimensional characterisation of `ℤ` floor division by `s > 0`
  (`Int.le_ediv_iff_mul_le`, `Int.ediv_lt_iff_lt_mul`; same as `yl_party_iff` of `YlTapeBlk`, re-prove inline).
* `yl_cube_blk`: the block is contained in the preimage of the box
  `Fintype.piFinset (fun i => Finset.Ico (c i s + o i) (c i s + o i + s))` of card `s^d` (`Fintype.card_piFinset`,
  `Int.card_Ico`, `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`); fibre count as in `yl_tape_blk`
  (`Finset.card_eq_sum_card_fiberwise`, `Finset.sum_le_card_nsmul`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Floor division by a positive natural number: `x / s = c` iff `c s ≤ x < c s + s`. -/
private lemma ediv_eq_iff_bounds (s : ℕ) (hs : 1 ≤ s) (x c : ℤ) :
    x / (s : ℤ) = c ↔ c * s ≤ x ∧ x < c * s + s := by
  have hpos : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
  have h1 : c ≤ x / (s : ℤ) ↔ c * s ≤ x := Int.le_ediv_iff_mul_le hpos
  have h2 : x / (s : ℤ) < c + 1 ↔ x < (c + 1) * s := Int.ediv_lt_iff_lt_mul hpos
  have h3 : (c + 1) * (s : ℤ) = c * s + s := by ring
  rw [h3] at h2
  constructor
  · rintro rfl
    exact ⟨h1.mp le_rfl, h2.mp (by omega)⟩
  · rintro ⟨ha, hb⟩
    have hA : c ≤ x / (s : ℤ) := h1.mpr ha
    have hB : x / (s : ℤ) < c + 1 := h2.mpr (by omega)
    omega

theorem yl_cube_iff (s : ℕ) (hs : 1 ≤ s) (o p c : Fin d → ℤ) :
    ylCube s o p = c ↔ ∀ i, c i * s + o i ≤ p i ∧ p i < c i * s + o i + s := by
  unfold ylCube
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  have := ediv_eq_iff_bounds s hs (p i - o i) (c i)
  constructor
  · intro h
    have h' := this.mp h
    constructor <;> omega
  · intro h
    exact this.mpr ⟨by omega, by omega⟩

/-- Helper: the fibre of a sub-filter is bounded by the full fibre. -/
private lemma filter_fibre_le (C : YlLayout ι d) (p : Fin d → ℤ) (S : Finset ι) :
    (S.filter (fun j => C.ipos j = p)).card ≤ (univ.filter (fun j => C.ipos j = p)).card := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.2

theorem yl_cube_blk (C : YlLayout ι d) (D : ℕ) (hD : C.DensityLe D) (s : ℕ) (hs : 1 ≤ s) (o c : Fin d → ℤ) :
    (univ.filter (fun j => ylCube s o (C.ipos j) = c)).card ≤ D * s ^ d := by
  classical
  set B := univ.filter (fun j => ylCube s o (C.ipos j) = c) with hB
  set box : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun i => Finset.Ico (c i * s + o i) (c i * s + o i + s)) with hbox
  -- every block terminal lies in the box
  have hmaps : Set.MapsTo C.ipos (B : Set ι) (box : Set (Fin d → ℤ)) := by
    intro j hj
    simp only [Finset.mem_coe, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h := (yl_cube_iff s hs o (C.ipos j) c).mp hj
    simp only [Finset.mem_coe, hbox, Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    exact h i
  -- card of the box
  have hcard_box : box.card = s ^ d := by
    rw [hbox, Fintype.card_piFinset]
    have hi : ∀ i : Fin d, (Finset.Ico (c i * s + o i) (c i * s + o i + s)).card = s := by
      intro i
      rw [Int.card_Ico]
      simp
    simp [hi]
  -- fibre count
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ box, (B.filter (fun j => C.ipos j = p)).card ≤ D := by
    intro p _
    refine le_trans (filter_fibre_le C p B) ?_
    exact hD p
  calc ∑ p ∈ box, (B.filter (fun j => C.ipos j = p)).card
      ≤ box.card • D := Finset.sum_le_card_nsmul box _ D hfib
    _ = D * s ^ d := by rw [smul_eq_mul, hcard_box, Nat.mul_comm]

end GwExponent.Algebra

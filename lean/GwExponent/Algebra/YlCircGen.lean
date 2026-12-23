-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlCircRect
import GwExponent.Algebra.YlCircCut
import GwExponent.Algebra.YlCubeBlk
import GwExponent.Algebra.YlImage
import GwExponent.Streaming.WeakBlock

/-!
# Fixed circuit layouts, generic signal family (package `YlCircGen`)

Source: LOCALITY.md sect. 1 (circuit statement) with STREAMING.md (1) in the form of `Streaming.weak_block`.

Statement (`yl_circ_generic`). Labels `Θ` uniform, `|μ| ≤ 1/2`, operator-norm bound `Λ`, `μ² ≤ B`. For every layout in
`ℤ^d` with at most `D` input terminals per site and every side `s ≥ 1` with `D s^d B ≤ 1`:
`gap² ≤ 4Λ (wireLen/s + 1) log 2 + 100 D s^d B² |ι|`. No probability over the offset is needed: the layout is fixed,
so one good offset (`yl_good_offset_circ`) does it.

Proof plan. `yl_good_offset_circ C s hs` gives `o` with `|cutW| s ≤ wireLen`. `H = C.cutTrans s o`,
`blk = ylImg (fun j => ylCube s o (C.ipos j))` (rectangle by `yl_rect_image`, `yl_circ_rect`; block sizes `≤ D s^d` by
`yl_img_card_le`, `yl_cube_blk`). `weak_block` with `g t = if t.2 then 1 else 0` (so `g ∘ H = C.acc`, `yl_circ_acc`),
`v b = |block b| B` (as in `RereadOGap.obl_gap_card`), `log |T| = (|cutW| + 1) log 2` (`yl_circ_card`,
`Real.log_pow`) `≤ (wireLen/s + 1) log 2` (`le_div_iff₀`, `Real.log 2 > 0`, `Λ ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem yl_circ_generic {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B)
    (C : YlLayout ι d) (D : ℕ) (hD : C.DensityLe D) (s : ℕ) (hs : 1 ≤ s)
    (hDsB : ((D * s ^ d : ℕ) : ℝ) * B ≤ 1) :
    (mixExpect μ C.acc - expect nullLaw C.acc) ^ 2 ≤
      4 * Λ * (((C.wireLen : ℝ) / s + 1) * Real.log 2) +
        100 * ((D * s ^ d : ℕ) : ℝ) * B ^ 2 * Fintype.card ι := by
  -- one good offset of the cube grid
  obtain ⟨o, ho⟩ := yl_good_offset_circ C s hs
  -- the cube partition of the terminals, and its finite image
  set blk : ι → Fin d → ℤ := fun j => ylCube s o (C.ipos j) with hblk_def
  have hH : RectTranscript (ylImg blk) (C.cutTrans s o) :=
    yl_rect_image blk _ (yl_circ_rect C s o)
  -- block masses
  have hv : ∀ (θ : Θ) (b : {c // c ∈ (univ : Finset ι).image blk}),
      ∑ j ∈ univ.filter (fun j => ylImg blk j = b), μ θ j ^ 2 ≤
        ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B := by
    intro θ b
    have h := Finset.sum_le_card_nsmul (univ.filter (fun j => ylImg blk j = b))
      (fun j => μ θ j ^ 2) B (fun j _ => hB θ j)
    rwa [nsmul_eq_mul] at h
  have hcardle : ∀ b : {c // c ∈ (univ : Finset ι).image blk},
      ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) ≤ ((D * s ^ d : ℕ) : ℝ) := by
    intro b
    have h1 : (univ.filter (fun j => ylImg blk j = b)).card ≤ D * s ^ d :=
      yl_img_card_le blk (D * s ^ d) (fun c => yl_cube_blk C D hD s hs o c) b
    exact_mod_cast h1
  have hv1 : ∀ b : {c // c ∈ (univ : Finset ι).image blk},
      ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B ≤ 1 := by
    intro b
    have h2 := mul_le_mul_of_nonneg_right (hcardle b) hB0
    linarith
  -- the sum of the block sizes is the number of terminals
  have hsum_card : ∑ b : {c // c ∈ (univ : Finset ι).image blk},
      ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) = Fintype.card ι := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset ι))
      (t := (univ : Finset {c // c ∈ (univ : Finset ι).image blk}))
      (f := ylImg blk) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ] at h
    exact_mod_cast h.symm
  -- the squared masses
  have hS : ∑ b : {c // c ∈ (univ : Finset ι).image blk},
      (((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B) ^ 2 ≤
        ((D * s ^ d : ℕ) : ℝ) * B ^ 2 * Fintype.card ι := by
    calc ∑ b : {c // c ∈ (univ : Finset ι).image blk},
          (((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B) ^ 2
        ≤ ∑ b : {c // c ∈ (univ : Finset ι).image blk},
          ((D * s ^ d : ℕ) : ℝ) * B ^ 2 * ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h3 := mul_le_mul_of_nonneg_right (hcardle b) (Nat.cast_nonneg (univ.filter (fun j => ylImg blk j = b)).card)
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg B)
          nlinarith [h4]
      _ = ((D * s ^ d : ℕ) : ℝ) * B ^ 2 * Fintype.card ι := by
          rw [← Finset.mul_sum, hsum_card]
  -- the transcript: `2^(|cut| + 1)` values
  have hlog : Real.log (Fintype.card ((C.cutW s o → Bool) × Bool)) =
      (((C.cutW s o).card : ℝ) + 1) * Real.log 2 := by
    rw [yl_circ_card]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hg : ∀ t : (C.cutW s o → Bool) × Bool,
      0 ≤ (fun t : (C.cutW s o → Bool) × Bool => if t.2 then (1 : ℝ) else 0) t ∧
        (fun t : (C.cutW s o → Bool) × Bool => if t.2 then (1 : ℝ) else 0) t ≤ 1 := by
    intro t
    dsimp only
    split_ifs <;> norm_num
  have hW := weak_block (ylImg blk) (C.cutTrans s o) hH μ hμ hΛ0 hΛ
    (fun b => ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B)
    hv hv1 (fun t : (C.cutW s o → Bool) × Bool => if t.2 then (1 : ℝ) else 0) hg
  have hacc : ∀ x : ι → Bool, (if (C.cutTrans s o x).2 then (1 : ℝ) else 0) = C.acc x :=
    fun x => (yl_circ_acc C s o x).symm
  simp only [hacc] at hW
  rw [hlog] at hW
  -- cut wires against wire length
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hcut : ((C.cutW s o).card : ℝ) ≤ (C.wireLen : ℝ) / s := by
    rw [le_div_iff₀ hspos]
    exact_mod_cast ho
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkey : 4 * Λ * ((((C.cutW s o).card : ℝ) + 1) * Real.log 2) ≤
      4 * Λ * (((C.wireLen : ℝ) / s + 1) * Real.log 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  linarith [hW, hkey, hS]

end GwExponent.Algebra

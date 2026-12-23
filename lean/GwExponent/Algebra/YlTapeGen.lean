-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeTrans
import GwExponent.Algebra.YlTapeOffset
import GwExponent.Algebra.YlTapeBlk
import GwExponent.Algebra.YlImage
import GwExponent.Algebra.YlTwoDec
import GwExponent.Streaming.WeakBlock

/-!
# One-tape machines, generic signal family (package `YlTapeGen`)

Source: LOCALITY.md sect. 1 with STREAMING.md (1) in the form of `Streaming.weak_block`.

Statement (`yl_tape_generic`). Labels `Θ` uniform, sign means `μ` with `|μ| ≤ 1/2`, the operator-norm bound `Λ` of
`weak_block`, `μ² ≤ B`. For every halting one-tape machine with at most `D` signs per cell, every interval length
`q ≥ 1` with `D q B ≤ 1` and every budget `C`:
`gap ≤ 2 √(4Λ (C log(2|St|+1) + log 3) + 100 D q B² |ι|) + E₀W / (q (C+1))`.

Proof plan.
1. `yl_tape_good_offset M q hq C` gives `o < q` with `P₀(crossings > C) q (C+1) ≤ E₀ W`.
2. `H = ylTapeTrans M q o C`, `blk = ylImg (fun j => ylParty q o (M.pos j))`; rectangle by `yl_rect_image` and
   `yl_tape_rect`; block sizes `≤ D q` by `yl_img_card_le` and `yl_tape_blk`.
3. `weak_block blk H _ μ hμ hΛ0 hΛ v hv hv1 g hg` for `g = ylTapeA` and `g = ylTapeB` (values in `{0,1}`), with
   `v b = |block b| B`, `v b ≤ D q B ≤ 1`, `∑_b v_b² ≤ D q B² ∑_b |block b| = D q B² |ι|` (copy the computation of
   `RereadOGap.obl_gap_card`: `Finset.card_eq_sum_card_fiberwise`, `Finset.sum_le_sum`). `log |T|` by
   `yl_tape_card` (`Real.log_mul`, `Real.log_pow`). Each gap is `≤ √X` (`Real.le_sqrt`, `abs_le_of_sq_le` /
   `Real.abs_le_sqrt`, `le_abs_self`).
4. `yl_two_dec μ (|μ| ≤ 1/2 ≤ 1) M.acc (ylTapeA ∘ H) (ylTapeB ∘ H)` with `yl_tape_dec`; the last term
   `E₀ (ylTapeB ∘ H) = P₀(crossings > C)` (`yl_tape_dec`, third part) `≤ E₀W/(q(C+1))` (`le_div_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Block energies for blocks of at most `ℓ` coordinates: the data `v b = |block b| B` required by `weak_block`. -/
private lemma yl_block_energy {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : Θ → ι → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B) (blk : ι → κ) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) (hℓB : (ℓ : ℝ) * B ≤ 1) :
    (∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤
        ((univ.filter (fun j => blk j = b)).card : ℝ) * B) ∧
      (∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * B ≤ 1) ∧
      ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2 ≤
        (ℓ : ℝ) * B ^ 2 * Fintype.card ι := by
  have hcard : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) ≤ ℓ := fun b =>
    by exact_mod_cast hℓ b
  refine ⟨?_, fun b => (mul_le_mul_of_nonneg_right (hcard b) hB0).trans hℓB, ?_⟩
  · intro θ b
    calc ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2
        ≤ ∑ j ∈ univ.filter (fun j => blk j = b), B := Finset.sum_le_sum fun j _ => hB θ j
      _ = ((univ.filter (fun j => blk j = b)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
  · have hsum : ∑ b, ((univ.filter (fun j => blk j = b)).card : ℝ) = Fintype.card ι := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := (univ : Finset κ))
        (f := blk) (fun _ _ => mem_univ _)
      rw [Finset.card_univ] at h
      rw [h, Nat.cast_sum]
    calc ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2
        ≤ ∑ b, (ℓ : ℝ) * B * (((univ.filter (fun j => blk j = b)).card : ℝ) * B) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hc : 0 ≤ ((univ.filter (fun j => blk j = b)).card : ℝ) * B :=
            mul_nonneg (Nat.cast_nonneg _) hB0
          have : (((univ.filter (fun j => blk j = b)).card : ℝ) * B) ^ 2 =
              ((univ.filter (fun j => blk j = b)).card : ℝ) * B *
                (((univ.filter (fun j => blk j = b)).card : ℝ) * B) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcard b) hB0) hc
      _ = (ℓ : ℝ) * B ^ 2 * Fintype.card ι := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, hsum]; ring

theorem yl_tape_generic {ι St Γ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B)
    (M : YlTape ι St Γ) (hM : M.Halts) (D : ℕ) (hD : M.DensityLe D) (q : ℕ) (hq : 1 ≤ q)
    (hDqB : ((D * q : ℕ) : ℝ) * B ≤ 1) (C : ℕ) :
    mixExpect μ M.acc - expect nullLaw M.acc ≤
      2 * Real.sqrt (4 * Λ * ((C : ℝ) * Real.log (2 * Fintype.card St + 1) + Real.log 3) +
          100 * ((D * q : ℕ) : ℝ) * B ^ 2 * Fintype.card ι) +
        expect nullLaw (fun x => (M.haltTime x : ℝ)) / ((q : ℝ) * ((C : ℝ) + 1)) := by
  classical
  obtain ⟨o, hoq, hoff⟩ := yl_tape_good_offset M q hq C
  set H := ylTapeTrans M q (o : ℤ) C with hH
  set blk : ι → ℤ := fun j => ylParty q (o : ℤ) (M.pos j) with hblk
  have hrect : RectTranscript (ylImg blk) H :=
    yl_rect_image blk H (yl_tape_rect M hM q hq (o : ℤ) C)
  have hbl : ∀ b, (univ.filter (fun j => ylImg blk j = b)).card ≤ D * q :=
    yl_img_card_le blk (D * q) (fun c => by
      by_cases h : ∃ j, blk j = c
      · obtain ⟨j, hj⟩ := h
        rw [← hj]; exact yl_tape_blk M D hD q hq (o : ℤ) _
      · have : univ.filter (fun j => blk j = c) = ∅ := by
          ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun hj => h ⟨j, hj⟩
        rw [this]; simp)
  obtain ⟨hv, hv1, hsq⟩ := yl_block_energy μ hB0 hB (ylImg blk) (D * q) hbl hDqB
  set X : ℝ := 4 * Λ * ((C : ℝ) * Real.log (2 * Fintype.card St + 1) + Real.log 3) +
    100 * ((D * q : ℕ) : ℝ) * B ^ 2 * Fintype.card ι with hX
  -- log of the transcript alphabet
  have hlogT : Real.log (Fintype.card ((Fin C → Option (St × Bool)) × Option Bool)) =
      (C : ℝ) * Real.log (2 * Fintype.card St + 1) + Real.log 3 := by
    rw [yl_tape_card St C]
    push_cast
    have h1 : (2 * (Fintype.card St : ℝ) + 1) ≠ 0 := by positivity
    rw [Real.log_mul (pow_ne_zero _ h1) (by norm_num), Real.log_pow]
  have hgap : ∀ g : ((Fin C → Option (St × Bool)) × Option Bool) → ℝ, (∀ t, 0 ≤ g t ∧ g t ≤ 1) →
      mixExpect μ (fun x => g (H x)) - expect nullLaw (fun x => g (H x)) ≤ Real.sqrt X := by
    intro g hg
    have hw := weak_block (ylImg blk) H hrect μ hμ hΛ0 hΛ
      (fun b => ((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B) hv hv1 g hg
    rw [hlogT] at hw
    have hX' : (mixExpect μ (fun x => g (H x)) - expect nullLaw (fun x => g (H x))) ^ 2 ≤ X := by
      refine hw.trans ?_
      rw [hX]
      have : 100 * ∑ b, (((univ.filter (fun j => ylImg blk j = b)).card : ℝ) * B) ^ 2 ≤
          100 * (((D * q : ℕ) : ℝ) * B ^ 2 * Fintype.card ι) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      linarith
    exact (le_abs_self _).trans (Real.abs_le_sqrt hX')
  have hA := hgap ylTapeA (fun t => by unfold ylTapeA; split_ifs <;> norm_num)
  have hBg := hgap ylTapeB (fun t => by unfold ylTapeB; split_ifs <;> norm_num)
  have hTD := yl_two_dec μ (fun θ j => (hμ θ j).trans (by norm_num)) M.acc
    (fun x => ylTapeA (H x)) (fun x => ylTapeB (H x))
    (fun x => (yl_tape_dec M q (o : ℤ) C x).1) (fun x => (yl_tape_dec M q (o : ℤ) C x).2.1)
  have hE : expect nullLaw (fun x => ylTapeB (H x)) ≤
      expect nullLaw (fun x => (M.haltTime x : ℝ)) / ((q : ℝ) * ((C : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (q : ℝ) * ((C : ℝ) + 1) := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      positivity
    rw [le_div_iff₀ hpos]
    have heq : (fun x => ylTapeB (H x)) =
        fun x => if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0 := by
      funext x; exact (yl_tape_dec M q (o : ℤ) C x).2.2
    rw [heq]; exact hoff
  linarith

end GwExponent.Algebra

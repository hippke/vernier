-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeTrans
import GwExponent.Algebra.YlTapeOffset
import GwExponent.Algebra.YlTapeBlk
import GwExponent.Algebra.YlImage
import GwExponent.Algebra.YlTwoDec
import GwExponent.Algebra.NuSketchChirpCore

/-!
# One-tape machines on the Boolean chirp: the budget inequality (package `YlTapeBudget`)

Source: LOCALITY.md sect. 1 ("By STREAMING.md it must be `Ω(n/h⁶)`"), with `NuSketchChirpCore.nus_chirp_rect`
(the chirp form of STREAMING.md (1) for an arbitrary rectangle transcript, in the gap form).

Statement (`yl_tape_budget`, `n = m³`). Let `0 < Δ ≤ 1`, `h ≥ 1`, `h²/n ≤ (Δ/3)²/128`, `q ≥ 1` with
`D q h⁴ ≤ (Δ/3)² n/1600`, and a budget `C` with `E₀ W ≤ (Δ/3) q (C + 1)`. If a halting one-tape machine with at most
`D` signs per cell has gap `≥ Δ` on the chirp, then `rereadC(Δ/3) n/h⁶ ≤ C log₂(2|St|+1) + log₂ 3`.

Proof plan.
1. `yl_tape_good_offset M q hq C`: an offset `o` with `P₀(crossings > C) q (C+1) ≤ E₀W ≤ (Δ/3) q (C+1)`, so
   `P₀(crossings > C) ≤ Δ/3` (`le_of_mul_le_mul_right`, `q (C+1) > 0`).
2. `yl_two_dec (chirpMean m h)` (`|chirpMean| ≤ 1`: `h²/n ≤ 1` and `sin² , cos² ≤ 1`, as `abs_zeroMean_le` of
   `RereadChirpZero` with `C = ∅`, or directly) with `f = M.acc`, `A = ylTapeA ∘ H`, `B = ylTapeB ∘ H`,
   `H = ylTapeTrans M q o C` (`yl_tape_dec`): `Δ ≤ gap(A) + gap(B) + Δ/3`, so one of the two gaps is `≥ Δ/3`
   (`by_contra`, `linarith`).
3. For that `g ∈ {ylTapeA, ylTapeB}` (values in `[0,1]`): `nus_chirp_rect (Δ/3)` with the block map
   `ylImg (fun j => ylParty q o (M.pos j))` (finite type), `ℓ = D q` (`yl_img_card_le`, `yl_tape_blk`), rectangle by
   `yl_rect_image` + `yl_tape_rect`: `rereadC(Δ/3) n/h⁶ ≤ log₂ |T|`; then `yl_tape_logb`.
   (`Δ/3 ≤ 1`, `0 < Δ/3`; the hypotheses `hβ`, `hℓh` are exactly the stated ones with `Δ/3`.)
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem yl_tape_budget {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ (Δ / 3) ^ 2 / 128) {St Γ : Type*} [Fintype St] [DecidableEq St]
    (M : YlTape (CIdx m) St Γ) (hM : M.Halts) (D : ℕ) (hD : M.DensityLe D) (q : ℕ) (hq : 1 ≤ q)
    (hqh : ((D * q : ℕ) : ℝ) * h ^ 4 ≤ (Δ / 3) ^ 2 / 1600 * (m : ℝ) ^ 3) (C : ℕ)
    (hC : expect nullLaw (fun x => (M.haltTime x : ℝ)) ≤ Δ / 3 * q * ((C : ℝ) + 1))
    (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) :
    rereadC (Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤
      (C : ℝ) * Real.logb 2 (2 * Fintype.card St + 1) + Real.logb 2 3 := by
  have hΔ3 : 0 < Δ / 3 := by positivity
  have hΔ31 : Δ / 3 ≤ 1 := by linarith
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := by
    have : (Δ / 3) ^ 2 / 128 ≤ 1 / 4 := by nlinarith
    linarith
  -- sign means are bounded by `1`
  have hμ : ∀ θ j, |chirpMean m h θ j| ≤ 1 := by
    intro θ j
    have hsq : chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
      unfold chirpMean
      rw [mul_pow, div_pow, Real.sq_sqrt hn]
      have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
      split_ifs
      · exact mul_le_of_le_one_right hnn (Real.cos_sq_le_one _)
      · exact mul_le_of_le_one_right hnn (Real.sin_sq_le_one _)
    nlinarith [sq_abs (chirpMean m h θ j), abs_nonneg (chirpMean m h θ j)]
  -- a good offset
  obtain ⟨o, -, ho⟩ := yl_tape_good_offset M q hq C
  have hqC : (0 : ℝ) < (q : ℝ) * ((C : ℝ) + 1) := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hPB : expect nullLaw (fun x => if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0) ≤ Δ / 3 := by
    refine le_of_mul_le_mul_right ?_ hqC
    calc _ ≤ _ := ho
      _ ≤ Δ / 3 * q * ((C : ℝ) + 1) := hC
      _ = _ := by ring
  set H := ylTapeTrans M q (o : ℤ) C with hH
  obtain hdec := yl_tape_dec M q (o : ℤ) C
  have hA : ∀ x, ylTapeA (H x) ≤ M.acc x := fun x => (hdec x).1
  have hB : ∀ x, M.acc x ≤ ylTapeA (H x) + ylTapeB (H x) := fun x => (hdec x).2.1
  have hBeq : (fun x => ylTapeB (H x)) = fun x => if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0 :=
    funext fun x => (hdec x).2.2
  have htwo := yl_two_dec (chirpMean m h) hμ M.acc (fun x => ylTapeA (H x)) (fun x => ylTapeB (H x)) hA hB
  have hE0 : expect nullLaw (fun x => ylTapeB (H x)) ≤ Δ / 3 := by rw [hBeq]; exact hPB
  -- the block structure
  set blk : CIdx m → ℤ := fun j => ylParty q (o : ℤ) (M.pos j) with hblk
  have hrect : RectTranscript (ylImg blk) H := yl_rect_image blk H (yl_tape_rect M hM q hq (o : ℤ) C)
  have hℓ : ∀ b, (univ.filter (fun j => ylImg blk j = b)).card ≤ D * q :=
    yl_img_card_le blk (D * q) (fun c => yl_tape_blk M D hD q hq (o : ℤ) c)
  have key : ∀ g : (Fin C → Option (St × Bool)) × Option Bool → ℝ, (∀ t, 0 ≤ g t ∧ g t ≤ 1) →
      Δ / 3 ≤ mixExpect (chirpMean m h) (fun x => g (H x)) - expect nullLaw (fun x => g (H x)) →
      rereadC (Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤
        (C : ℝ) * Real.logb 2 (2 * Fintype.card St + 1) + Real.logb 2 3 := by
    intro g hg hgap'
    have := nus_chirp_rect hΔ3 hΔ31 m hm h hh hβ (ylImg blk) (D * q) hℓ hqh H hrect g hg hgap'
    rwa [yl_tape_logb] at this
  by_contra hcon
  have hnotA : ¬ Δ / 3 ≤ mixExpect (chirpMean m h) (fun x => ylTapeA (H x)) -
      expect nullLaw (fun x => ylTapeA (H x)) :=
    fun hh' => hcon (key ylTapeA (fun t => by unfold ylTapeA; split_ifs <;> norm_num) hh')
  have hnotB : ¬ Δ / 3 ≤ mixExpect (chirpMean m h) (fun x => ylTapeB (H x)) -
      expect nullLaw (fun x => ylTapeB (H x)) :=
    fun hh' => hcon (key ylTapeB (fun t => by unfold ylTapeB; split_ifs <;> norm_num) hh')
  rw [not_le] at hnotA hnotB
  linarith

end GwExponent.Algebra

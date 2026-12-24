-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwTrunc
import GwPaper.YwCircSubst
import GwExponent.Algebra.YoMain

/-!
# Yw: a Boolean test gives a digital GW test with the same number of gates (package)

Direction "Boolean fast ⇒ GW fast" on the lattice prior: the digital test that reads only the sign bits of the
records (a rewiring, no gate) has the same size, the same null acceptance, and lattice-averaged acceptance at
Gaussian amplitude `√(π/2) h` within `yoChirpErr2 m h` of the Boolean acceptance at sign amplitude `h`.

Proof plan. `yw_rewire_acc` (`π e = dIdx b e 0 < (b+1) 2n` for `e < 2n`): the acceptance on `dBits (digitVec b y)` is
`accR Bc (fun e => dBits (digitVec b y) (dIdx b e 0))`, which equals `accR Bc (bBits (signVec y))` by
`yw_accR_congr` (YwSimBits; or reprove) and `yw_dBits_signVec`. Null: `yo_integral_signVec_null`. Alternative:
`dAcc m b hG A (labelR θ) = ∫ accR Bc (bBits (signVec y)) dN(chirpMean m hG θ)` (`yo_main_grid_eq`), and
`yo_chirp_gauss_to_sign_mix` (YoChirpInst) with `f = accR Bc ∘ bBits` (`yw_accR_mem`) gives the bound;
`dAltLat` and the mixture there have the same normalisation `card (Label m)`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- Acceptance depends only on the data bits below `A.N` (local copy of `yw_accR_congr`). -/
private lemma ywbg_accR_congr (A : RCirc) (z z' : ℕ → Bool) (h : ∀ i < A.N, z i = z' i) :
    accR A z = accR A z' := by
  have : ∀ ω : ℕ → Bool, joinIn A.N z ω = joinIn A.N z' ω := by
    intro ω
    funext i
    unfold joinIn
    by_cases hi : i < A.N
    · simp [hi, h i hi]
    · simp [hi]
  unfold accR
  simp only [this]

private lemma ywbg_idx_lt {m b : ℕ} (e : ℕ) (he : e < 2 * m ^ 3) :
    dIdx b e 0 < (b + 1) * (2 * m ^ 3) := by
  unfold dIdx
  rw [add_zero]
  exact Nat.mul_lt_mul_of_pos_left he (Nat.succ_pos b)

/-- Pointwise: the rewired test on the digitized signs accepts as the Boolean test on the signs. -/
private lemma ywbg_rew_pt {m b : ℕ} (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3) (y : CIdx m → ℝ) :
    accR (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) (dBits (digitVec b y)) =
      accR Bc (bBits (signVec y)) := by
  have hπ : ∀ i < Bc.N, (fun e => dIdx b e 0) i < (b + 1) * (2 * m ^ 3) := by
    intro i hi
    have hi' : i < 2 * m ^ 3 := by rw [← hB]; exact hi
    exact ywbg_idx_lt i hi'
  rw [(yw_rewire_acc Bc (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3)) hπ _).1]
  apply ywbg_accR_congr
  intro i hi
  have hi' : i < 2 * m ^ 3 := by rw [← hB]; exact hi
  exact yw_dBits_signVec b y i hi'

theorem yw_bool_to_gw (m b : ℕ) (hm : 1 ≤ m) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3) :
    (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))).N = (b + 1) * (2 * m ^ 3) ∧
      (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))).C.size = Bc.C.size ∧
      dNull m b (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) = boolNull (m := m) Bc ∧
      |dAltLat m b (Real.sqrt (Real.pi / 2) * h) (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) -
          boolAlt m h Bc| ≤ yoChirpErr2 m h := by
  have hπ : ∀ i < Bc.N, (fun e => dIdx b e 0) i < (b + 1) * (2 * m ^ 3) := by
    intro i hi
    have hi' : i < 2 * m ^ 3 := by rw [← hB]; exact hi
    exact ywbg_idx_lt i hi'
  refine ⟨(yw_rewire_acc Bc (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3)) hπ (fun _ => false)).2.2.1, ?_, ?_, ?_⟩
  · exact (yw_rewire_acc Bc (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3)) hπ (fun _ => false)).2.1
  · unfold dNull boolNull
    simp only [ywbg_rew_pt (m := m) (b := b) Bc hB]
    exact yo_integral_signVec_null (fun x => accR Bc (bBits x))
  · have hgap : dAltLat m b (Real.sqrt (Real.pi / 2) * h)
        (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) =
        (∑ θ : Label m, ∫ y, accR Bc (bBits (signVec y))
          ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ))) / (Fintype.card (Label m) : ℝ) := by
      unfold dAltLat
      congr 1
      apply Finset.sum_congr rfl
      intro θ _
      unfold dAcc
      rw [yo_main_grid_eq m (Real.sqrt (Real.pi / 2) * h) θ]
      simp only [ywbg_rew_pt (m := m) (b := b) Bc hB]
    have hgauss := yo_chirp_gauss_to_sign_mix m h0 hh (fun x => accR Bc (bBits x))
      (fun x => yw_accR_mem Bc _)
    rw [hgap]
    unfold boolAlt
    exact hgauss

end GwPaper.Yw

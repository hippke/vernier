-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchTrans
import GwExponent.Streaming.WeakBlock

/-!
# Generic gap bound for TL Cor 2.3 machines (package `NuSketchGap`)

Source: TL.md Cor 2.3 proof step 4 (ST(1) applied to the simulating protocol), in gap form (`weak_block`).

Statement `nus_gap_generic`: under the weak-block hypotheses (`|μ| ≤ 1/2`, `Λ`-bound, `v_b ≤ 1`) and blocks of at most
`ℓ` coordinates: `mGap μ Mm π ² ≤ 4 Λ · Mm.cost blk π ℓ + 100 ∑_b v_b²`.

Proof plan. `nus_transcript` gives `T, H, hH, hlog, g, hg`. Put `g' t = if Mm.accept (g t) then 1 else 0`;
`Mm.acc π = fun x => g' (H x)` (`funext`, `MMachine.acc`, `hg`). `weak_block blk H hH μ hμ hΛ0 hΛ v hv hv1 g' _`.
Then `Real.log |T| ≤ log₂ |T| ≤ cost` (`Real.logb`, `Real.log 2 ≤ 1`, `Real.log_natCast_nonneg`, `div` monotone)
and `4 Λ ≥ 0` (`mul_le_mul_of_nonneg_left`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem nus_gap_generic {ι St κ Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype κ] [DecidableEq κ] [Fintype Θ] [Nonempty Θ] (Mm : MMachine ι St) (π : List ι) (blk : ι → κ)
    (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) :
    mGap μ Mm π ^ 2 ≤ 4 * Λ * Mm.cost blk π ℓ + 100 * ∑ b, v b ^ 2 := by
  obtain ⟨T, hTf, hTd, H, hH, hlog, g, hg⟩ := nus_transcript Mm π blk ℓ hℓ
  have hcard : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨H fun _ => true⟩
  have hpos : (1 : ℝ) ≤ (Fintype.card T : ℝ) := Nat.one_le_cast.mpr hcard
  -- indicator of acceptance as a function of the transcript
  have hacc : Mm.acc π = fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0) := by
    funext x
    rw [MMachine.acc, hg x]
  have hgap : mGap μ Mm π = mixExpect μ (fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0))
      - expect nullLaw (fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0)) := by
    unfold mGap
    rw [hacc]
  have key := weak_block blk H hH μ hμ hΛ0 hΛ v hv hv1 (fun t => if Mm.accept (g t) then (1 : ℝ) else 0)
    (fun t => by split_ifs <;> norm_num)
  -- log of the number of transcripts is at most its log-2 version, which is at most the cost
  have hlogcost : Real.log (Fintype.card T : ℝ) ≤ Mm.cost blk π ℓ := by
    have hlogb : 0 ≤ Real.logb 2 (Fintype.card T : ℝ) := Real.logb_nonneg (by norm_num) hpos
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    have h1 : Real.log (Fintype.card T : ℝ) = Real.logb 2 (Fintype.card T : ℝ) * Real.log 2 := by
      rw [← Real.log_div_log, div_mul_cancel₀ _ hl2.ne']
    calc Real.log (Fintype.card T : ℝ) = Real.logb 2 (Fintype.card T : ℝ) * Real.log 2 := h1
      _ ≤ Real.logb 2 (Fintype.card T : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2' hlogb
      _ = Real.logb 2 (Fintype.card T : ℝ) := mul_one _
      _ ≤ Mm.cost blk π ℓ := hlog
  have hΛ4 : 0 ≤ 4 * Λ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlogcost hΛ4
  rw [hgap]
  nlinarith [key, hmul]

end GwExponent.Algebra

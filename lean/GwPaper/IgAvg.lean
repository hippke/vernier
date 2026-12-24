-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgDefs
import GwPaper.IgNodes

/-!
# Sub-part Ig, package IgAvg: the certified orientation average of `Bnd` at `D = 145.40`

`ig_hpow`: `0.99001 · (1 - (1/M) Σ_{k<M} Bnd 110 tThr λ(145.40, k/M)) ≤ 1/10`, `M = 20000`.
Certified value of the average: `≥ 0.8990576836` (needed: `≥ 1 - 0.1/0.99001 = 0.8989909193`; margin `6.7e-5`).

## Proof plan (template `GwQ5.hpow_kernel`, `GwQ5/Main.lean`, almost verbatim; the whole
proof of `ig_hpow` below was checked in a scratch file against the sorried `ig_nodes_ge`, `ig_Rdepth`: `exact` with `Bnd_lowerG` unifies
with `igNode` directly, and the final `norm_num` on the literals takes a few seconds)
* `ig_Rdepth`: `unfold GwQ1.Rdepth igD; norm_num`.
* `ig_hpow`: `set S : ℝ := (GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)`, `set l : ℝ := (GwQ5.Lfix : ℝ) / 2 ^ 128`.
  `hB : ∀ k ∈ range 20000, l * (617963/10000 + (igNode 20000 110 k : ℝ) / S) ≤ Bnd 110 tThr (lamOf igD ((k:ℝ) /
  ((20000:ℕ):ℝ)))` from `GwQ5.Bnd_lowerG igD 29565000 528529 20000 110 k (by norm_num) (by norm_num) ig_Rdepth`
  (`igNode` unfolds to `GwQ5.nodeValG 29565000 528529`; use `unfold igNode` or `show` if `exact` does not unify).
  `hsum := Finset.sum_le_sum hB`; `rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul] at hsum`.
  Lower bound of the average `A := (Σ Bnd)/20000`: `l * (617963/10000 + igLtot/(20000 S)) ≤ A` from `hsum`, `ig_nodes_ge`
  (`div_le_div_of_nonneg_right`), `l ≥ 0`, `S > 0` (`GwQ5.sP_pos`).
  Numeric step: `hnum : igRUp * (1 - l * (617963/10000 + igLtot / (20000 * S))) ≤ 1/10 := by
  rw [hl, hSdef, GwQ5.sP_eq]; unfold GwQ5.Lfix igLtot igRUp; norm_num`.
  `hlow : l * (617963/10000 + igLtot/(20000*S)) ≤ A`: `rw [le_div_iff₀ (by norm_num)]`; rewrite the left side times 20000
  as `l * (((20000:ℕ):ℝ) * (617963/10000) + igLtot / S)` (`push_cast; field_simp`), then
  `le_trans (mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right ig_nodes_ge hS.le]) hl0) hsum`.
  Conclude: `nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hlow 1) hR]` with `hR : 0 ≤ igRUp`.
-/

open Real Finset GwQ1
open scoped ENNReal NNReal

set_option exponentiation.threshold 2048

noncomputable section

namespace GwPaper.Ik

theorem ig_Rdepth : Rdepth igD * 5 / 32 = ((29565000 : ℕ) : ℝ) / ((528529 : ℕ) : ℝ) := by
  unfold GwQ1.Rdepth igD; norm_num

/-- **The certified orientation average at `D = 145.40`** (kernel evaluation + GwQ5 soundness). -/
theorem ig_hpow :
    igRUp * (1 - (∑ k ∈ Finset.range 20000, Bnd 110 tThr (lamOf igD (k / (20000 : ℕ)))) / (20000 : ℕ)) ≤
      1 / 10 := by
  set S : ℝ := (GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ) with hSdef
  set l : ℝ := (GwQ5.Lfix : ℝ) / 2 ^ 128 with hl
  have hS : (0 : ℝ) < S := by
    have := GwQ5.sP_pos
    rw [hSdef]; positivity
  have hS0 : S ≠ 0 := hS.ne'
  have hl0 : (0 : ℝ) ≤ l := by rw [hl]; positivity
  have hR : (0 : ℝ) ≤ igRUp := by unfold igRUp; norm_num
  have hB : ∀ k ∈ range 20000, l * (617963 / 10000 + (igNode 20000 110 k : ℝ) / S) ≤
      Bnd 110 tThr (lamOf igD ((k : ℝ) / ((20000 : ℕ) : ℝ))) :=
    fun k _ => GwQ5.Bnd_lowerG igD 29565000 528529 20000 110 k (by norm_num) (by norm_num) ig_Rdepth
  have hsum := Finset.sum_le_sum hB
  have hlhs : ∑ k ∈ range 20000, l * (617963 / 10000 + (igNode 20000 110 k : ℝ) / S)
      = l * (((20000 : ℕ) : ℝ) * (617963 / 10000) + (∑ k ∈ range 20000, (igNode 20000 110 k : ℝ)) / S) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul]
  rw [hlhs] at hsum
  have hG2 : (igLtot : ℝ) / S ≤ (∑ k ∈ range 20000, (igNode 20000 110 k : ℝ)) / S :=
    div_le_div_of_nonneg_right ig_nodes_ge hS.le
  have hlow : l * (((20000 : ℕ) : ℝ) * (617963 / 10000) + (igLtot : ℝ) / S) ≤
      ∑ k ∈ range 20000, Bnd 110 tThr (lamOf igD ((k : ℝ) / ((20000 : ℕ) : ℝ))) :=
    (mul_le_mul_of_nonneg_left (by linarith) hl0).trans hsum
  have hA : l * (617963 / 10000 + (igLtot : ℝ) / (20000 * S)) ≤
      (∑ k ∈ range 20000, Bnd 110 tThr (lamOf igD ((k : ℝ) / ((20000 : ℕ) : ℝ)))) / ((20000 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    have e : l * (617963 / 10000 + (igLtot : ℝ) / (20000 * S)) * ((20000 : ℕ) : ℝ) =
        l * (((20000 : ℕ) : ℝ) * (617963 / 10000) + (igLtot : ℝ) / S) := by
      push_cast; field_simp
    linarith [e, hlow]
  have hnum : igRUp * (1 - l * (617963 / 10000 + (igLtot : ℝ) / (20000 * S))) ≤ 1 / 10 := by
    rw [hl, hSdef, GwQ5.sP_eq]; unfold GwQ5.Lfix igLtot igRUp; norm_num
  have hfin := mul_le_mul_of_nonneg_left (sub_le_sub_left hA 1) hR
  linarith [hfin, hnum]

end GwPaper.Ik

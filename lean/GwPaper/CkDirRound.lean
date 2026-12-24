-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkDirRound: the lattice rounding of directions

`ckDir g = w/|w|`, `w_i = round(N g_i/|g|)/N`, `N = 10⁶`: measurable, countable range (image of `ℤ³`), unit length
for `g ≠ 0`, and `|g/|g| - ckDir g| ≤ √3/N ≤ 2·10⁻⁶ = ckDel` (`|w - u| ≤ √3/(2N)`, `|w/|w| - w| = ||w| - 1| ≤ |w - u|`).

## Plan
* `ck_dir_measurable`: `round` is measurable (`measurable_round`/`Int.measurable_round` or via `Int.floor`),
  `ckNorm3` continuous; `Measurable.smul`, `Measurable.inv`.
* `ck_dir_countable`: `range ckDir ⊆ (fun z : Fin 3 → ℤ => let w := fun i => (z i : ℝ)/N; (ckNorm3 w)⁻¹ • w) '' univ`,
  `Set.countable_range`/`Set.Countable.image` (`Fin 3 → ℤ` is countable).
* `ck_dir_unit`: `|w| > 0` (else `|u| ≤ |w - u| ≤ √3/(2N) < 1 = |u|`), `Σ (w_i/|w|)² = 1`.
* `ck_dir_close`: `|round y - y| ≤ 1/2` (`abs_sub_round`), triangle inequality in `EuclideanSpace` form or by squares.
Expected 100-180 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckdr_norm_eq (g : Fin 3 → ℝ) :
    ckNorm3 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [ckNorm3, sq_abs]

private lemma ckdr_toLp_sub (a b : Fin 3 → ℝ) :
    (WithLp.toLp 2 (fun i => a i - b i) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 a - WithLp.toLp 2 b := by
  ext i; simp

private lemma ckdr_tri (a b c : Fin 3 → ℝ) :
    ckNorm3 (fun i => a i - c i) ≤ ckNorm3 (fun i => a i - b i) + ckNorm3 (fun i => b i - c i) := by
  rw [ckdr_norm_eq, ckdr_norm_eq, ckdr_norm_eq, ckdr_toLp_sub, ckdr_toLp_sub, ckdr_toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma ckdr_rev (a b : Fin 3 → ℝ) :
    ckNorm3 (fun i => b i - a i) = ckNorm3 (fun i => a i - b i) := by
  rw [ckdr_norm_eq, ckdr_norm_eq, ckdr_toLp_sub, ckdr_toLp_sub, norm_sub_rev]

private lemma ckdr_sq (g : Fin 3 → ℝ) : ckNorm3 g ^ 2 = ∑ a, g a ^ 2 := by
  unfold ckNorm3
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

private lemma ckdr_nonneg (g : Fin 3 → ℝ) : 0 ≤ ckNorm3 g := Real.sqrt_nonneg _

private lemma ckdr_smul (c : ℝ) (g : Fin 3 → ℝ) : ckNorm3 (c • g) = |c| * ckNorm3 g := by
  rw [ckdr_norm_eq, ckdr_norm_eq]
  have : (WithLp.toLp 2 (c • g) : EuclideanSpace ℝ (Fin 3)) = c • WithLp.toLp 2 g := by
    ext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

private lemma ckdr_cont : Continuous ckNorm3 := by
  unfold ckNorm3
  fun_prop

private lemma ckdr_Npos : (0 : ℝ) < ckNr := by unfold ckNr; positivity

/-- the unit vector `g/|g|` -/
private lemma ckdr_u_unit {g : Fin 3 → ℝ} (hg : g ≠ 0) : ckNorm3 (fun i => g i / ckNorm3 g) = 1 := by
  have hpos : 0 < ckNorm3 g := by
    have : 0 < ∑ a, g a ^ 2 := by
      by_contra h
      have h0 : ∑ a, g a ^ 2 = 0 :=
        le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      apply hg
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).mp h0 i (Finset.mem_univ _)
      simpa using this
    exact Real.sqrt_pos.mpr this
  have : (fun i => g i / ckNorm3 g) = (ckNorm3 g)⁻¹ • g := by
    funext i; simp [div_eq_inv_mul]
  rw [this, ckdr_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- distance of the rounded vector to the unit vector, squared bound -/
private lemma ckdr_w_close {g : Fin 3 → ℝ} :
    ckNorm3 (fun i => g i / ckNorm3 g - (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr) ≤
      Real.sqrt 3 / (2 * ckNr) := by
  unfold ckNorm3
  have hN := ckdr_Npos
  have hb : ∀ i, (g i / Real.sqrt (∑ a, g a ^ 2) - (round (ckNr * (g i / Real.sqrt (∑ a, g a ^ 2))) : ℝ) / ckNr) ^ 2
      ≤ 1 / (4 * ckNr ^ 2) := by
    intro i
    set y := g i / Real.sqrt (∑ a, g a ^ 2)
    have h := abs_sub_round (ckNr * y)
    have e : y - (round (ckNr * y) : ℝ) / ckNr = (ckNr * y - round (ckNr * y)) / ckNr := by
      field_simp
    rw [e, div_pow, ← sq_abs (ckNr * y - _)]
    have h2 : |ckNr * y - round (ckNr * y)| ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ckNr]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc _ ≤ ∑ _i : Fin 3, 1 / (4 * ckNr ^ 2) := Finset.sum_le_sum fun i _ => hb i
    _ = (Real.sqrt 3 / (2 * ckNr)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      simp
      field_simp
      ring

theorem ck_dir_measurable : Measurable ckDir := by
  unfold ckDir
  have hn : Measurable ckNorm3 := ckdr_cont.measurable
  have hw : Measurable (fun g : Fin 3 → ℝ => fun i : Fin 3 =>
      (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have h1 : Measurable (fun g : Fin 3 → ℝ => ckNr * (g i / ckNorm3 g)) :=
      (((measurable_pi_apply i).div hn).const_mul _)
    have h2 : Measurable (fun g : Fin 3 → ℝ => round (ckNr * (g i / ckNorm3 g))) := by
      simp_rw [round_eq]
      exact Int.measurable_floor.comp (h1.add_const _)
    exact (measurable_from_top.comp h2).div_const _
  exact (hn.comp hw).inv.smul hw

theorem ck_dir_countable : (Set.range ckDir).Countable := by
  let f : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun z =>
    (ckNorm3 (fun i => (z i : ℝ) / ckNr))⁻¹ • (fun i => (z i : ℝ) / ckNr)
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨fun i => round (ckNr * (g i / ckNorm3 g)), rfl⟩

private lemma ckdr_wpos {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    0 < ckNorm3 (fun i => (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr) := by
  set u : Fin 3 → ℝ := fun i => g i / ckNorm3 g
  set w : Fin 3 → ℝ := fun i => (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr
  have hu := ckdr_u_unit hg
  have hc : ckNorm3 (fun i => u i - w i) ≤ Real.sqrt 3 / (2 * ckNr) := ckdr_w_close
  rcases (ckdr_nonneg w).lt_or_eq with h | h
  · exact h
  · exfalso
    have hw0 : w = 0 := by
      have h0 : ∑ a, w a ^ 2 = 0 := by rw [← ckdr_sq, ← h]; simp
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp h0 i (Finset.mem_univ _)
      simpa using this
    have : (fun i => u i - w i) = u := by rw [hw0]; funext i; simp
    rw [this, hu] at hc
    have hN : (1000000 : ℝ) = ckNr := by unfold ckNr; norm_num
    have h3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : Real.sqrt 3 / (2 * ckNr) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2:ℝ) ≤ 2 * ckNr := by unfold ckNr; norm_num
      have : Real.sqrt 3 < 2 * ckNr := by
        unfold ckNr; nlinarith [Real.sqrt_nonneg 3]
      exact this
    linarith

theorem ck_dir_unit {g : Fin 3 → ℝ} (hg : g ≠ 0) : ∑ a, ckDir g a ^ 2 = 1 := by
  have hp := ckdr_wpos hg
  unfold ckDir
  set w : Fin 3 → ℝ := fun i => (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr
  have h := ckdr_sq w
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, ← h, inv_pow, inv_mul_cancel₀ (by positivity)]

theorem ck_dir_close {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    ckNorm3 (fun a => g a / ckNorm3 g - ckDir g a) ≤ (ckDel : ℝ) := by
  have hp := ckdr_wpos hg
  set u : Fin 3 → ℝ := fun i => g i / ckNorm3 g with hudef
  set w : Fin 3 → ℝ := fun i => (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr with hwdef
  have hu : ckNorm3 u = 1 := ckdr_u_unit hg
  have hc : ckNorm3 (fun i => u i - w i) ≤ Real.sqrt 3 / (2 * ckNr) := ckdr_w_close
  have hdir : ckDir g = (ckNorm3 w)⁻¹ • w := rfl
  have h1 := ckdr_tri u w (ckDir g)
  -- |w - w/|w|| = ||w| - 1|
  have h2 : ckNorm3 (fun i => w i - ckDir g i) = |ckNorm3 w - 1| := by
    have : (fun i => w i - ckDir g i) = (1 - (ckNorm3 w)⁻¹) • w := by
      funext i; rw [hdir]; simp [sub_mul]
    rw [this, ckdr_smul]
    have : |1 - (ckNorm3 w)⁻¹| * ckNorm3 w = |ckNorm3 w - 1| := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
      congr 1
      field_simp
    exact this
  -- reverse triangle
  have h3 : |ckNorm3 w - 1| ≤ ckNorm3 (fun i => u i - w i) := by
    have a := ckdr_tri w u 0
    have b := ckdr_tri u w 0
    have z : ∀ v : Fin 3 → ℝ, ckNorm3 (fun i => v i - (0 : Fin 3 → ℝ) i) = ckNorm3 v := by
      intro v; simp
    rw [z, z] at a b
    rw [ckdr_rev u w] at a
    rw [abs_le]; constructor <;> linarith
  have hd : (ckDel : ℝ) = 1 / 500000 := by unfold ckDel; push_cast; norm_num
  have hs : Real.sqrt 3 / (2 * ckNr) ≤ 1 / 1000000 := by
    have h3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold ckNr
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  rw [hd]
  linarith

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapFeas

/-!
# SbCapDeficit: on `[0, R]` the smoothed cap loses at most `2 η M` against the cap profile

`capProf λ t s y - sbCapH λ t s η R y ≤ 2 η sbCapM λ t s` for `0 ≤ y ≤ R`
(hypotheses `λ ≥ 0`, `t > 0`, `s ≥ 0`, `0 < η ≤ t/2`, `t + η ≤ R`).

Source: the design notes of part Sb step 4 (mass `→ capH0` as `η → 0`).

## Proof plan
`F y := capProf λ t s y - sbCapH λ t s η R y`, `F 0 = 0` (as in SbCapFeas), `M := sbCapM λ t s`.
Use `Convex.image_sub_le_mul_sub_of_deriv_le` (`f y - f x ≤ C (y - x)` for `x ≤ y` in a convex set, given
continuity on it, differentiability and `deriv ≤ C` on its interior) on four intervals:
1. `[0, t-η]`, `C = 0`: on `Ioo 0 (t-η)` the derivative is `sbEll1 λ y - sbCapG .. y = 0` (`sbCapG_eq_inner`).
2. `[t-η, t]`, `C = M`: derivative `sbEll1 λ y - sbCapG ≤ sbEll1 λ y ≤ M` (`sbCapG_nonneg`, `sbEll1_mono` to `t`,
   `sbCapM` extra term `≥ 0`); gives `F t - F (t-η) ≤ M η`.
3. `[t, t+η]`, `C = M`: derivative `s(y+2)/(2y²) - sbCapG ≤ capProfD ≤ M` (`sbCapProfD_le_M`, `if_neg`).
4. `[t+η, R]`, `C = 0`: derivative `0` (`sbCapG_eq_outer`).
Continuity on each interval from `sbCapProf_continuousOn_Iic` / `_Ici` and `sbCapH_hasDerivAt`;
derivatives from `sbCapProf_hasDerivAt_lt` / `_gt` and `sbCapH_hasDerivAt` (`HasDerivAt.sub`, `.deriv`).
Then case split on the position of `y` (`le_or_lt`), chain the inequalities (`linarith`), and use
`M ≥ 0` (`sbCapM_nonneg`), `η > 0`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

private theorem sbdef_left {lam t s η R C a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hC : ∀ x, a < x → x < b → sbEll1 lam x - sbCapG lam t s η R x ≤ C) :
    (capProf lam t s b - sbCapH lam t s η R b) - (capProf lam t s a - sbCapH lam t s η R a)
      ≤ C * (b - a) := by
  have hHc : Continuous (sbCapH lam t s η R) :=
    continuous_iff_continuousAt.2 fun y => (sbCapH_hasDerivAt lam s η R ht y).continuousAt
  have hsub : Set.Icc a b ⊆ Set.Iic t := fun x hx => le_trans hx.2 hbt
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := fun y => capProf lam t s y - sbCapH lam t s η R y)
    (C := C) ?_ ?_ ?_ a (Set.left_mem_Icc.2 hab) b (Set.right_mem_Icc.2 hab) hab
  · exact ((sbCapProf_continuousOn_Iic lam t s).mono hsub).sub hHc.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (((sbCapProf_hasDerivAt_lt lam s (lt_of_lt_of_le hx.2 hbt)).sub
      (sbCapH_hasDerivAt lam s η R ht x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun y => capProf lam t s y - sbCapH lam t s η R y)
        (sbEll1 lam x - sbCapG lam t s η R x) x :=
      (sbCapProf_hasDerivAt_lt lam s (lt_of_lt_of_le hx.2 hbt)).sub
        (sbCapH_hasDerivAt lam s η R ht x)
    rw [hd.deriv]
    exact hC x hx.1 hx.2

private theorem sbdef_right {lam t s η R C a b : ℝ} (ht : 0 < t) (hta : t ≤ a) (hab : a ≤ b)
    (hC : ∀ x, a < x → x < b → s * (x + 2) / (2 * x ^ 2) - sbCapG lam t s η R x ≤ C) :
    (capProf lam t s b - sbCapH lam t s η R b) - (capProf lam t s a - sbCapH lam t s η R a)
      ≤ C * (b - a) := by
  have hHc : Continuous (sbCapH lam t s η R) :=
    continuous_iff_continuousAt.2 fun y => (sbCapH_hasDerivAt lam s η R ht y).continuousAt
  have hsub : Set.Icc a b ⊆ Set.Ici t := fun x hx => le_trans hta hx.1
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := fun y => capProf lam t s y - sbCapH lam t s η R y)
    (C := C) ?_ ?_ ?_ a (Set.left_mem_Icc.2 hab) b (Set.right_mem_Icc.2 hab) hab
  · exact ((sbCapProf_continuousOn_Ici lam s ht).mono hsub).sub hHc.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (((sbCapProf_hasDerivAt_gt lam s ht (lt_of_le_of_lt hta hx.1)).sub
      (sbCapH_hasDerivAt lam s η R ht x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun y => capProf lam t s y - sbCapH lam t s η R y)
        (s * (x + 2) / (2 * x ^ 2) - sbCapG lam t s η R x) x :=
      (sbCapProf_hasDerivAt_gt lam s ht (lt_of_le_of_lt hta hx.1)).sub
        (sbCapH_hasDerivAt lam s η R ht x)
    rw [hd.deriv]
    exact hC x hx.1 hx.2

theorem sbCap_deficit {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hηt : η ≤ t / 2) (hR : t + η ≤ R) (hy : 0 ≤ y) (hyR : y ≤ R) :
    capProf lam t s y - sbCapH lam t s η R y ≤ 2 * η * sbCapM lam t s := by
  have hM := sbCapM_nonneg hlam ht hs
  have hF0 : capProf lam t s 0 - sbCapH lam t s η R 0 = 0 := by
    rw [sbCapH_zero, sbCapProf_eqOn_inner lam t s (Set.mem_Iic.2 ht.le), sbEll_zero]
    ring
  -- derivative bounds
  have hLM : ∀ x, 0 < x → x < t → sbEll1 lam x - sbCapG lam t s η R x ≤ sbCapM lam t s := by
    intro x hx0 hxt
    have h1 := sbCapG_nonneg (R := R) (η := η) hlam ht hs hx0.le
    have h2 := sbEll1_mono hlam hx0.le hxt.le
    have hK : 0 ≤ s * (t + 2) / (2 * t ^ 2) :=
      div_nonneg (mul_nonneg hs (by linarith)) (by positivity)
    unfold sbCapM
    linarith
  have hRM : ∀ x, t < x → s * (x + 2) / (2 * x ^ 2) - sbCapG lam t s η R x ≤ sbCapM lam t s := by
    intro x hx
    have h1 := sbCapG_nonneg (R := R) (η := η) hlam ht hs (by linarith : 0 ≤ x)
    have h2 := sbCapProfD_le_M hlam ht hs (by linarith : 0 < x)
    unfold capProfD at h2
    rw [if_neg (not_le.2 hx)] at h2
    linarith
  -- step 1: [0, y] with y ≤ t - η
  have step1 : ∀ b, 0 ≤ b → b ≤ t - η →
      capProf lam t s b - sbCapH lam t s η R b ≤ 0 := by
    intro b hb hbt
    have := sbdef_left (lam := lam) (s := s) (η := η) (R := R) (C := 0) ht le_rfl hb (by linarith)
      (fun x _ hx => by
        rw [sbCapG_eq_inner hη (by linarith)]; simp)
    linarith
  have hA : capProf lam t s (t - η) - sbCapH lam t s η R (t - η) ≤ 0 :=
    step1 _ (by linarith) le_rfl
  -- step 2: F t ≤ M η
  have hB : capProf lam t s t - sbCapH lam t s η R t ≤ sbCapM lam t s * η := by
    have := sbdef_left (lam := lam) (s := s) (η := η) (R := R) (C := sbCapM lam t s) ht
      (by linarith : 0 ≤ t - η) (by linarith) le_rfl
      (fun x h1 h2 => hLM x (by linarith) h2)
    have e : t - (t - η) = η := by ring
    rw [e] at this
    linarith
  -- step 3: F (t+η) ≤ 2 M η
  have hC : capProf lam t s (t + η) - sbCapH lam t s η R (t + η) ≤ 2 * (sbCapM lam t s * η) := by
    have := sbdef_right (lam := lam) (s := s) (η := η) (R := R) (C := sbCapM lam t s) ht le_rfl
      (by linarith : t ≤ t + η) (fun x _ _ => hRM x (by linarith))
    have e : t + η - t = η := by ring
    rw [e] at this
    linarith
  rcases le_or_gt y (t - η) with h1 | h1
  · have := step1 y hy h1
    nlinarith [mul_nonneg hM hη.le]
  rcases le_or_gt y t with h2 | h2
  · have := sbdef_left (lam := lam) (s := s) (η := η) (R := R) (C := sbCapM lam t s) ht
      (by linarith : 0 ≤ t - η) h1.le h2 (fun x h1 h2' => hLM x (by linarith) (by linarith))
    nlinarith [mul_nonneg hM hη.le, mul_nonneg hM (by linarith : 0 ≤ t - y)]
  rcases le_or_gt y (t + η) with h3 | h3
  · have := sbdef_right (lam := lam) (s := s) (η := η) (R := R) (C := sbCapM lam t s) ht le_rfl
      h2.le (fun x _ _ => hRM x (by linarith))
    nlinarith [mul_nonneg hM hη.le, mul_nonneg hM (by linarith : 0 ≤ t + η - y)]
  · have := sbdef_right (lam := lam) (s := s) (η := η) (R := R) (C := 0) ht
      (by linarith : t ≤ t + η) h3.le (fun x hx1 hx2 => by
        rw [sbCapG_eq_outer ht hη hx1.le (by linarith)]; simp)
    nlinarith [mul_nonneg hM hη.le]

end GwPaper.Sg

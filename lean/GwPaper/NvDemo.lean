-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvCheck
import GwPaper.NvBuild
import GwPaper.NvGaussBracket

/-!
# Nv: worked demonstrations (numbers of the paper proved with the toolkit)

Every numeric step is one `decide +kernel` run of a checker (no `native_decide`), followed by
`simp`/`norm_num` to bring `NvExpr.eval` into the user's form. Numbers checked with mpmath at 50 digits.

1. `demo_c_infty`: `c(∞) = 5√21/3 ∈ (7.637, 7.638)` (paper: "≈ 7.64").
2. `demo_v1`, `demo_v2`: the per-segment thresholds of the tracking section (paper):
   `(v-4)/2 - 2 log(v/4) = log(2δ+1)` has a root in `[9.768, 9.770]` for `δ = 1` and in `[11.412, 11.413]`
   for `δ = 2`. NOTE: the paper prints `v_1 = 9.78`; the root is `9.76884` (rounds to 9.77).
3. `demo_union_size`: `4.1177e22 · e^{-60.8013}(1 + 60.8013) ≤ 1/100` (the union-bound size of
   `GwQ1.size_cert_union`, exponential at argument `-60.8`), and `demo_qtail`:
   `0.999 ≤ Qtail(121.5926, 200) ≤ 0.9995` (noncentral chi-square node, 150 Poisson terms).
4. `demo_Phi`: `Φ(1.3) ≥ 0.9` (normal law: Riemann sum of the density with 200 cells, 200 `exp` calls).

This file contains no `sorry` of its own; it depends on the toolkit packages.
-/

open Real Finset GwQ1 ProbabilityTheory

namespace GwPaper.Nv

open NvExpr

/-! ## 1. `c(∞) = 5√21/3` -/

/-- `c(∞) = 5√21/3 ∈ (7.637, 7.638)`. -/
theorem demo_c_infty : (7637 : ℝ) / 1000 < 5 * Real.sqrt 21 / 3 ∧ 5 * Real.sqrt 21 / 3 < 7638 / 1000 := by
  have h1 := gt_of_checkGt (p := 64) (e := .div (.mul (.rat 5 1) (.sqrt (.rat 21 1))) (.rat 3 1))
    (n := 7637) (d := 1000) (by decide +kernel)
  have h2 := lt_of_checkLt (p := 64) (e := .div (.mul (.rat 5 1) (.sqrt (.rat 21 1))) (.rat 3 1))
    (n := 7638) (d := 1000) (by decide +kernel)
  simp only [NvExpr.eval] at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-! ## 2. The tracking thresholds `v_1`, `v_2` -/

/-- The `χ²₄` large-deviation rate `I(v) = (v-4)/2 - 2 log(v/4)`. -/
noncomputable def rateChi4 (v : ℝ) : ℝ := (v - 4) / 2 - 2 * Real.log (v / 4)

lemma rateChi4_continuousOn {a b : ℝ} (ha : 0 < a) : ContinuousOn rateChi4 (Set.Icc a b) := by
  show ContinuousOn (fun v : ℝ => (v - 4) / 2 - 2 * Real.log (v / 4)) _
  refine ContinuousOn.sub ((continuous_id.sub continuous_const).div_const 2).continuousOn
    (ContinuousOn.mul continuousOn_const ?_)
  refine ContinuousOn.log (continuous_id.div_const 4).continuousOn fun x hx => ?_
  have : 0 < x := lt_of_lt_of_le ha hx.1
  positivity

/-- Root of `I(v) = log 3` (`δ = 1`) in `[9.768, 9.770]`. -/
theorem demo_v1 : ∃ v ∈ Set.Icc (9768 / 1000 : ℝ) (9770 / 1000), rateChi4 v = Real.log 3 := by
  have h1 := lt_of_checkLtE (p := 64)
    (e₁ := .sub (.div (.sub (.rat 9768 1000) (.rat 4 1)) (.rat 2 1))
      (.mul (.rat 2 1) (.log (.div (.rat 9768 1000) (.rat 4 1))))) (e₂ := .log (.rat 3 1)) (by decide +kernel)
  have h2 := lt_of_checkLtE (p := 64) (e₁ := .log (.rat 3 1))
    (e₂ := .sub (.div (.sub (.rat 9770 1000) (.rat 4 1)) (.rat 2 1))
      (.mul (.rat 2 1) (.log (.div (.rat 9770 1000) (.rat 4 1))))) (by decide +kernel)
  simp only [NvExpr.eval] at h1 h2
  norm_num at h1 h2
  have hc := rateChi4_continuousOn (a := 9768 / 1000) (b := 9770 / 1000) (by norm_num)
  have hivt := intermediate_value_Icc (by norm_num) hc
  have hy : Real.log 3 ∈ Set.Icc (rateChi4 (9768 / 1000)) (rateChi4 (9770 / 1000)) := by
    unfold rateChi4; constructor <;> norm_num <;> linarith
  obtain ⟨v, hv, hfv⟩ := hivt hy
  exact ⟨v, hv, hfv⟩

/-- Root of `I(v) = log 5` (`δ = 2`) in `[11.412, 11.413]`. -/
theorem demo_v2 : ∃ v ∈ Set.Icc (11412 / 1000 : ℝ) (11413 / 1000), rateChi4 v = Real.log 5 := by
  have h1 := lt_of_checkLtE (p := 64)
    (e₁ := .sub (.div (.sub (.rat 11412 1000) (.rat 4 1)) (.rat 2 1))
      (.mul (.rat 2 1) (.log (.div (.rat 11412 1000) (.rat 4 1))))) (e₂ := .log (.rat 5 1)) (by decide +kernel)
  have h2 := lt_of_checkLtE (p := 64) (e₁ := .log (.rat 5 1))
    (e₂ := .sub (.div (.sub (.rat 11413 1000) (.rat 4 1)) (.rat 2 1))
      (.mul (.rat 2 1) (.log (.div (.rat 11413 1000) (.rat 4 1))))) (by decide +kernel)
  simp only [NvExpr.eval] at h1 h2
  norm_num at h1 h2
  have hc := rateChi4_continuousOn (a := 11412 / 1000) (b := 11413 / 1000) (by norm_num)
  have hivt := intermediate_value_Icc (by norm_num) hc
  have hy : Real.log 5 ∈ Set.Icc (rateChi4 (11412 / 1000)) (rateChi4 (11413 / 1000)) := by
    unfold rateChi4; constructor <;> norm_num <;> linarith
  obtain ⟨v, hv, hfv⟩ := hivt hy
  exact ⟨v, hv, hfv⟩

/-! ## 3. Exponential at `-60.8` and the noncentral chi-square node -/

/-- Union-bound size at the threshold `2·60.8013`: `N e^{-τ}(1+τ) ≤ 1/100`, `N = 4.1177·10^22`. -/
theorem demo_union_size :
    (41177 * 10 ^ 18 : ℝ) * (Real.exp (-(608013 / 10000)) * (1 + 608013 / 10000)) ≤ 1 / 100 := by
  have h := le_of_checkLe (p := 128)
    (e := .mul (.rat (41177 * 10 ^ 18) 1) (.mul (.exp (.rat (-608013) 10000)) (.add (.rat 1 1) (.rat 608013 10000))))
    (n := 1) (d := 100) (by decide +kernel)
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  linarith

/-- The same in the form of `GwQ1`: `Ncells · chiSf 1 tThrU ≤ 1/100`. -/
theorem demo_union_size' : (Ncells : ℝ) * chiSf 1 tThrU ≤ 1 / 100 := by
  have h := demo_union_size
  rw [chiSf_one]
  unfold tThrU Ncells
  norm_num at h ⊢
  linarith

/-- `0.999 ≤ P(ncx2_4(200) > 121.5926) ≤ 0.9995` (`Qtail`, 150 Poisson terms, precision `2^-256`). -/
theorem demo_qtail : (999 : ℝ) / 1000 ≤ Qtail (1215926 / 10000) 200 ∧
    Qtail (1215926 / 10000) 200 ≤ 9995 / 10000 := by
  have h1 := ge_of_checkGe (p := 256) (e := .qtail 1215926 10000 200 1 150) (n := 999) (d := 1000)
    (by decide +kernel)
  have h2 := le_of_checkLe (p := 256) (e := .qtail 1215926 10000 200 1 150) (n := 9995) (d := 10000)
    (by decide +kernel)
  simp only [NvExpr.eval] at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-! ## 4. The normal law -/

/-- `Φ(1.3) ≥ 0.9`, from the right Riemann sum of the density with 200 cells. -/
theorem demo_Phi : (9 : ℝ) / 10 ≤ Phi (13 / 10) := by
  have h := ge_of_checkGe (p := 64)
    (e := .add (.rat 1 2) (.mul (.rat 13 2000)
      (sumE (fun k => gaussPdfE (.rat (((k : ℤ) + 1) * 13) 2000)) 200)))
    (n := 9) (d := 10) (by decide +kernel)
  simp only [NvExpr.eval, eval_sumE, eval_gaussPdfE] at h
  refine le_trans ?_ (Phi_ge_riemann (z := 13 / 10) (by norm_num) (M := 200) (by norm_num))
  convert h using 2
  · norm_num
  · norm_num
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring

end GwPaper.Nv

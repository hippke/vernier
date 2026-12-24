-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapFeas
import GwPaper.SbGradRadial
import GwPaper.SbLmixIso

/-!
# SbCapReg: the smoothed cap `sbCapFun x = sbCapH (|x|²)` is `Reg` (C¹, bounded, bounded gradient),
nonnegative, below `Lmix (isoPrior 4 λ)`; its squared gradient

Hypotheses: `λ ≥ 0`, `t > 0`, `s ≥ 0`, `η > 0`, `t ≤ R` (and `s ≤ sTan λ t` for the bound by `Lmix`).
Constants: `Bh = sbCapH (R+1)`, `Bd = 2 √(R+1) sbCapM`.

Source: the design notes of part Sb step 4 (`Reg`: `ContDiff ℝ 1` of `x ↦ H_η(|x|²)`, bounds).

## Proof plan
* `sbCapFun_eq`: `rfl` (`sbCapFun λ t s η R = fun x => sbCapH λ t s η R (Σ xᵢ²)`).
* `sbCapFun_gradSq`: `sbRadial_gradSq (sbCapH_hasDerivAt lam s η R ht)` after `sbCapFun_eq`.
* `sbCapFun_grad`: `sbRadial_grad (sbCapH_hasDerivAt lam s η R ht)`.
* `sbCapFun_nonneg`: `(exp_pos _).le.trans (sbCapH_ge hlam ht hs (sum_nonneg ..))`.
* `sbCapFun_reg`: `smooth`: `sbRadial_contDiff (sbCapH_hasDerivAt ..) (sbCapG_continuous ..)`.
  `bdd`: `|H(y)| = H(y)` (`abs_of_nonneg`, `sbCapH_ge`), `sbCapH_le_far`.
  `gbdd`: `sbCapFun_grad`; `|2 xᵢ g| = 2 |xᵢ| g` (`abs_mul`, `abs_of_nonneg (sbCapG_nonneg ..)`).
  Case `Σ xⱼ² ≤ R + 1`: `|xᵢ| ≤ √(Σ xⱼ²) ≤ √(R+1)` (`Real.abs_le_sqrt` with `sq_le_sum`-type
  `Finset.single_le_sum`; `Real.sqrt_le_sqrt`), `g ≤ sbCapM` (`sbCapG_le_M`), `mul_le_mul` (all factors `≥ 0`,
  `sbCapM_nonneg`). Case `Σ xⱼ² > R + 1`: `sbCapG_far` gives `g = 0`, bound `≥ 0`.
* `sbCapFun_le_lmix`: `sbCapH_le_capProf` then `sbCapProf_le_ell hlam ht hs hst` then `(sbLmix_iso hlam y).symm`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapFun_eq (lam t s η R : ℝ) :
    sbCapFun lam t s η R = fun x : Fin 4 → ℝ => sbCapH lam t s η R (∑ i, x i ^ 2) := by
  rfl

theorem sbCapFun_grad (lam s η R : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 4 → ℝ) (i : Fin 4) :
    GWCeiling.Q10.grad (sbCapFun lam t s η R) x i = 2 * x i * sbCapG lam t s η R (∑ j, x j ^ 2) := by
  rw [sbCapFun_eq]
  exact sbRadial_grad (sbCapH_hasDerivAt lam s η R ht) x i

theorem sbCapFun_gradSq (lam s η R : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 4 → ℝ) :
    ∑ i, GWCeiling.Q10.grad (sbCapFun lam t s η R) x i ^ 2 =
      4 * (∑ j, x j ^ 2) * sbCapG lam t s η R (∑ j, x j ^ 2) ^ 2 := by
  rw [sbCapFun_eq]
  exact sbRadial_gradSq (sbCapH_hasDerivAt lam s η R ht) x

theorem sbCapFun_nonneg {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s)
    (x : Fin 4 → ℝ) : 0 ≤ sbCapFun lam t s η R x := by
  exact (Real.exp_pos _).le.trans (sbCapH_ge hlam ht hs (Finset.sum_nonneg fun i _ => sq_nonneg _))

theorem sbCapFun_reg {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hR : t ≤ R) :
    GWCeiling.Q10.Reg (sbCapFun lam t s η R) (sbCapH lam t s η R (R + 1))
      (2 * Real.sqrt (R + 1) * sbCapM lam t s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact sbRadial_contDiff (sbCapH_hasDerivAt lam s η R ht) (sbCapG_continuous lam s η R ht)
  · intro x
    have h0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 0 ≤ sbCapFun lam t s η R x := sbCapFun_nonneg hlam ht hs x
    rw [abs_of_nonneg h1]
    exact sbCapH_le_far hlam ht hs hη hR h0
  · intro x i
    rw [sbCapFun_grad lam s η R ht x i]
    have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hg : 0 ≤ sbCapG lam t s η R (∑ j, x j ^ 2) := sbCapG_nonneg hlam ht hs h0
    have hM : 0 ≤ sbCapM lam t s := sbCapM_nonneg hlam ht hs
    rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_two]
    rcases le_or_gt (∑ j, x j ^ 2) (R + 1) with h | h
    · have hxi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hxs : |x i| ≤ Real.sqrt (R + 1) := Real.abs_le_sqrt (hxi.trans h)
      have hgM : sbCapG lam t s η R (∑ j, x j ^ 2) ≤ sbCapM lam t s :=
        sbCapG_le_M hlam ht hs hη h0
      have := mul_le_mul hxs hgM hg (Real.sqrt_nonneg _)
      linarith
    · rw [sbCapG_far ht hη hR h.le]
      simp only [mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hM

theorem sbCapFun_le_lmix {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s)
    (hst : s ≤ sTan lam t) (hη : 0 < η) (y : Fin 4 → ℝ) :
    sbCapFun lam t s η R y ≤ GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y := by
  have h0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [sbLmix_iso hlam y]
  exact (sbCapH_le_capProf hlam ht hs hη h0).trans (sbCapProf_le_ell hlam ht hs hst h0)

end GwPaper.Sg

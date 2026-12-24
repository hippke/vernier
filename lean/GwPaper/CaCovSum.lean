-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCircInner
import GwPaper.CaCoefBound

/-!
# Ca: `Σ_m caW θ m i · caW θ' m j = Rcov(γ(θ' - θ)) i j`

**Plan.** `tsum` over `Fin 4 × ℤ` = `Σ_{c : Fin 4} Σ'_n` (`tsum_prod'` / `Summable.tsum_prod`, summability from
`ca_W_bound` and `ca_weight_summable`: products of two dominated terms are dominated by `C C' ρ` since `ρ ≤ 1`).
With `u + iv = caCoef θ n`, `u' + iv' = caCoef θ' n` and `S = Σ_n caCoef θ n conj (caCoef θ' n) = γ(θ'-θ)`
(`ca_parseval`): `Re S = Σ (u u' + v v')`, `Im S = Σ (v u' - u v')` (`Complex.re_tsum`/`Complex.hasSum_re`,
`Complex.hasSum_im`). Entry by entry (`fin_cases i <;> fin_cases j`, `simp [caW, Rcov]`): e.g. `(0,0)`: the
`c = 0` and `c = 1` terms give `Σ u u' + Σ v v' = Re γ`; `(0,1)`: `Σ u v' - Σ v u' = -Im γ`; cross-channel
entries vanish. About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_W_cov (θ θ' : Θ) (i j : Fin 4) :
    ∑' m, caW θ m i * caW θ' m j = Rcov (gam (θ' - θ)) i j := by
  obtain ⟨C, hC⟩ := ca_W_bound θ
  obtain ⟨C', hC'⟩ := ca_W_bound θ'
  have hw1 : ∀ m, caWeight m ≤ 1 := fun m => by
    unfold caWeight
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((m.2 : ℝ))]
  have hw0 : ∀ m, 0 < caWeight m := fun m => by unfold caWeight; positivity
  have hsum : ∀ i j, Summable (fun m : CaM => caW θ m i * caW θ' m j) := by
    intro i j
    refine Summable.of_norm_bounded (ca_weight_summable.mul_left (|C| * |C'|)) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hC m i
    have h2 := hC' m j
    have a1 : |caW θ m i| ≤ |C| * caWeight m := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 m).le)
    have a2 : |caW θ' m j| ≤ |C'| * caWeight m := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 m).le)
    calc |caW θ m i| * |caW θ' m j| ≤ (|C| * caWeight m) * (|C'| * caWeight m) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by have := hw0 m; positivity)
      _ = |C| * |C'| * (caWeight m * caWeight m) := by ring
      _ ≤ |C| * |C'| * caWeight m := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [hw1 m, hw0 m]
  rw [(hsum i j).tsum_prod, tsum_fintype, Fin.sum_univ_four]
  have hS := ca_parseval θ θ'
  have hre := Complex.hasSum_re hS
  have him := Complex.hasSum_im hS
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hre him
  have inj : ∀ c : Fin 4, Function.Injective (fun n : ℤ => (c, n)) := fun c a b h => by
    simpa using h
  have sub : ∀ i j : Fin 4, ∀ c : Fin 4, Summable (fun n : ℤ => caW θ (c, n) i * caW θ' (c, n) j) :=
    fun i j c => (hsum i j).comp_injective (inj c)
  have sa : Summable (fun n : ℤ => (caCoef θ n).re * (caCoef θ' n).re) := by
    simpa [caW] using sub 0 0 0
  have sb : Summable (fun n : ℤ => (caCoef θ n).im * (caCoef θ' n).im) := by
    simpa [caW] using sub 1 1 0
  have sc : Summable (fun n : ℤ => (caCoef θ n).re * (caCoef θ' n).im) := by
    simpa [caW] using sub 0 1 0
  have sd : Summable (fun n : ℤ => (caCoef θ n).im * (caCoef θ' n).re) := by
    simpa [caW] using sub 1 0 0
  have e1 : ∑' n : ℤ, (caCoef θ n).re * (caCoef θ' n).re + ∑' n : ℤ, (caCoef θ n).im * (caCoef θ' n).im
      = (gam (θ' - θ)).re := by
    rw [← sa.tsum_add sb, ← hre.tsum_eq]
    exact tsum_congr fun n => by ring
  have e3 : ∑' n : ℤ, (caCoef θ n).im * (caCoef θ' n).re - ∑' n : ℤ, (caCoef θ n).re * (caCoef θ' n).im
      = (gam (θ' - θ)).im := by
    rw [← sd.tsum_sub sc, ← him.tsum_eq]
    exact tsum_congr fun n => by ring
  have e1' : ∑' n : ℤ, (caCoef θ n).im * (caCoef θ' n).im + ∑' n : ℤ, (caCoef θ n).re * (caCoef θ' n).re
      = (gam (θ' - θ)).re := by linarith
  fin_cases i <;> fin_cases j <;> simp [caW, Rcov, tsum_neg] <;> linarith

end GwPaper.Cr

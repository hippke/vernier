-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkLegMom
import GwPaper.CkRcov

/-!
# CkBessel: the residual variance is non-negative

`ckResVar s = 1 - |⟨f, 1⟩|² - Σ_a |⟨f, l_a⟩|² ≥ 0` for `f = e^{-i s·l}` (`|f| = 1`): Bessel's inequality for the
orthonormal family `{1, l₁, l₂, l₃}` in `L²(U(-1,1); ℂ)`. Consequently `ckSig2 s ≥ 0`.

## Plan
* Let `c₀ = ckGm s`, `c_a = ⟨f, l_a⟩ = -i·ckBeta s a` (so `|c_a| = |β_a|`), `h = f - c₀ - Σ c_a l_a`.
  `0 ≤ avg |h|²` (integral of a non-negative continuous function, `intervalIntegral.integral_nonneg`), and expanding
  `|h|² = |f|² - 2 Re(conj(h') f) + |h'|²` with orthonormality (`ck_avg_l`, `ck_avg_ll`) gives `avg|h|² = 1 - |c₀|² - Σ|c_a|²`.
  Work with real and imaginary parts (`cos`, `sin` of `ckLin s σ`) to stay with real interval integrals.
* `ck_sig2_nonneg`: `ckSig2 = ckResVar + Σ im² ≥ 0`.
Expected 100-200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem ckb_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · have : chLegP k = fun _ => 0 := by
      funext s
      unfold chLegP
      split <;> first | rfl | (exfalso; omega)
    rw [this]; fun_prop

private theorem ckb_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (ckb_legP_cont k)

private theorem ckb_lin_cont (s : Fin 3 → ℝ) : Continuous (ckLin s) := by
  unfold ckLin
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (ckb_legN_cont _)

private theorem ckb_avg_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    chAvg (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, chAvg (F i) := by
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable _ _), Finset.mul_sum]

private theorem ckb_avg_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun s => c * f s) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem ckb_avg_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    chAvg (fun s => f s + g s) = chAvg f + chAvg g := by
  unfold chAvg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

private theorem ckb_avg_const (c : ℝ) : chAvg (fun _ => c) = c := by
  unfold chAvg
  simp
  ring

private theorem ckb_avg_nonneg (f : ℝ → ℝ) (hf : ∀ s, 0 ≤ f s) : 0 ≤ chAvg f := by
  unfold chAvg
  have : 0 ≤ ∫ s in (-1 : ℝ)..1, f s := intervalIntegral.integral_nonneg (by norm_num) (fun s _ => hf s)
  positivity

/-- Real Bessel inequality for `{1, l₁, l₂, l₃}`. -/
private theorem ckb_bessel (g : ℝ → ℝ) (hg : Continuous g) :
    (chAvg g) ^ 2 + ∑ a : Fin 3, (chAvg (fun σ => chLegN (a.val + 1) σ * g σ)) ^ 2 ≤ chAvg (fun σ => g σ ^ 2) := by
  set m := chAvg g with hm
  set c : Fin 3 → ℝ := fun a => chAvg (fun σ => chLegN (a.val + 1) σ * g σ) with hc
  have hl : ∀ a : Fin 3, Continuous (fun σ => chLegN (a.val + 1) σ) := fun a => ckb_legN_cont _
  have hnn : 0 ≤ chAvg (fun σ => (g σ - m - ∑ a : Fin 3, c a * chLegN (a.val + 1) σ) ^ 2) :=
    ckb_avg_nonneg _ (fun σ => sq_nonneg _)
  have hpt : ∀ σ, (g σ - m - ∑ a : Fin 3, c a * chLegN (a.val + 1) σ) ^ 2 =
      (g σ ^ 2 + (-2 * m) * g σ + m ^ 2) +
      (∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ) + (2 * m * c a) * chLegN (a.val + 1) σ)) +
      ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ) := by
    intro σ
    set S := ∑ a : Fin 3, c a * chLegN (a.val + 1) σ with hS
    have h1 : g σ * S = ∑ a : Fin 3, c a * (chLegN (a.val + 1) σ * g σ) := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : S ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ) := by
      rw [sq]
      conv_lhs => rw [hS]; rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h3 : ∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ) + (2 * m * c a) * chLegN (a.val + 1) σ)
        = -2 * (g σ * S) + 2 * m * S := by
      have e1 : ∑ a : Fin 3, (-2 * c a) * (chLegN (a.val + 1) σ * g σ) = -2 * (g σ * S) := by
        rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      have e2 : ∑ a : Fin 3, (2 * m * c a) * chLegN (a.val + 1) σ = 2 * m * S := by
        rw [hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_add_distrib, e1, e2]
    have h4 : (g σ - m - S) ^ 2 = g σ ^ 2 + (-2 * m) * g σ + m ^ 2 + (-2 * (g σ * S) + 2 * m * S) + S ^ 2 := by
      ring
    rw [h4, h2, h3]
  have hfun : (fun σ => (g σ - m - ∑ a : Fin 3, c a * chLegN (a.val + 1) σ) ^ 2) =
      fun σ => ((g σ ^ 2 + (-2 * m) * g σ + m ^ 2) +
      (∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ) + (2 * m * c a) * chLegN (a.val + 1) σ))) +
      ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ) := by
    funext σ; rw [hpt σ]
  have cg2 : Continuous (fun σ => g σ ^ 2) := hg.pow 2
  have cA : Continuous (fun σ => g σ ^ 2 + (-2 * m) * g σ + m ^ 2) :=
    (cg2.add (continuous_const.mul hg)).add continuous_const
  have cB : ∀ a : Fin 3, Continuous (fun σ => (-2 * c a) * (chLegN (a.val + 1) σ * g σ)
      + (2 * m * c a) * chLegN (a.val + 1) σ) := fun a =>
    (continuous_const.mul ((hl a).mul hg)).add (continuous_const.mul (hl a))
  have cC : ∀ a : Fin 3, Continuous (fun σ => ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ)) :=
    fun a => continuous_finsetSum _ fun b _ => continuous_const.mul ((hl a).mul (hl b))
  have eA : chAvg (fun σ => g σ ^ 2 + (-2 * m) * g σ + m ^ 2) = chAvg (fun σ => g σ ^ 2) - 2 * m ^ 2 + m ^ 2 := by
    refine (ckb_avg_add (fun σ => g σ ^ 2 + (-2 * m) * g σ) (fun _ => m ^ 2)
      (cg2.add (continuous_const.mul hg)) continuous_const).trans ?_
    refine congrArg (· + chAvg (fun _ => m ^ 2)) (ckb_avg_add (fun σ => g σ ^ 2) (fun σ => (-2 * m) * g σ)
      cg2 (continuous_const.mul hg)) |>.trans ?_
    rw [ckb_avg_const_mul, ckb_avg_const, ← hm]
    ring
  have eB : chAvg (fun σ => ∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ)
      + (2 * m * c a) * chLegN (a.val + 1) σ)) = -2 * ∑ a : Fin 3, c a ^ 2 := by
    rw [ckb_avg_sum Finset.univ _ cB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (ckb_avg_add (fun σ => (-2 * c a) * (chLegN (a.val + 1) σ * g σ))
      (fun σ => (2 * m * c a) * chLegN (a.val + 1) σ)
      (continuous_const.mul ((hl a).mul hg)) (continuous_const.mul (hl a))).trans ?_
    rw [ckb_avg_const_mul, ckb_avg_const_mul, ck_avg_l]
    have : chAvg (fun σ => chLegN (a.val + 1) σ * g σ) = c a := rfl
    rw [this]; ring
  have eC : chAvg (fun σ => ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ))
      = ∑ a : Fin 3, c a ^ 2 := by
    rw [ckb_avg_sum Finset.univ _ cC]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (ckb_avg_sum Finset.univ (fun b σ => (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ))
      (fun b => continuous_const.mul ((hl a).mul (hl b)))).trans ?_
    simp only [ckb_avg_const_mul, ck_avg_ll]
    simp [sq]
  have eT := (ckb_avg_add (fun σ => (g σ ^ 2 + (-2 * m) * g σ + m ^ 2) +
      ∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ) + (2 * m * c a) * chLegN (a.val + 1) σ))
      (fun σ => ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ))
      (cA.add (continuous_finsetSum _ fun a _ => cB a)) (continuous_finsetSum _ fun a _ => cC a)).trans
    (congrArg (· + chAvg (fun σ => ∑ a : Fin 3, ∑ b : Fin 3, (c a * c b) *
        (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ)))
      (ckb_avg_add (fun σ => g σ ^ 2 + (-2 * m) * g σ + m ^ 2)
        (fun σ => ∑ a : Fin 3, ((-2 * c a) * (chLegN (a.val + 1) σ * g σ) + (2 * m * c a) * chLegN (a.val + 1) σ))
        cA (continuous_finsetSum _ fun a _ => cB a)))
  rw [hfun, eT, eA, eB, eC] at hnn
  have : ∀ a : Fin 3, chAvg (fun σ => chLegN (a.val + 1) σ * g σ) ^ 2 = c a ^ 2 := fun a => rfl
  simp only [this]
  nlinarith [hnn]

private theorem ckb_avgC_split (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
    ckAvgC (fun σ => (a σ : ℂ) + Complex.I * (b σ : ℂ)) = (chAvg a : ℂ) + Complex.I * (chAvg b : ℂ) := by
  unfold ckAvgC chAvg
  have h1 : IntervalIntegrable (fun σ => (a σ : ℂ)) MeasureTheory.volume (-1) 1 :=
    (Complex.continuous_ofReal.comp ha).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun σ => Complex.I * (b σ : ℂ)) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hb)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  push_cast
  ring

private theorem ckb_exp (L : ℝ) :
    Complex.exp (-(Complex.I * (L : ℂ))) = ((Real.cos L : ℝ) : ℂ) + Complex.I * ((-Real.sin L : ℝ) : ℂ) := by
  have : -(Complex.I * (L : ℂ)) = ((-L : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem ck_resVar_nonneg (s : Fin 3 → ℝ) : 0 ≤ ckResVar s := by
  set u : ℝ → ℝ := fun σ => Real.cos (ckLin s σ) with hu
  set v : ℝ → ℝ := fun σ => Real.sin (ckLin s σ) with hv
  have cu : Continuous u := Real.continuous_cos.comp (ckb_lin_cont s)
  have cv : Continuous v := Real.continuous_sin.comp (ckb_lin_cont s)
  have hl : ∀ a : Fin 3, Continuous (fun σ => chLegN (a.val + 1) σ) := fun a => ckb_legN_cont _
  have hGm : ckGm s = (chAvg u : ℂ) + Complex.I * ((-chAvg v : ℝ) : ℂ) := by
    unfold ckGm
    have : (fun σ => Complex.exp (-(Complex.I * (ckLin s σ : ℂ)))) =
        fun σ => ((u σ : ℝ) : ℂ) + Complex.I * ((-v σ : ℝ) : ℂ) := by
      funext σ; exact ckb_exp _
    rw [this, ckb_avgC_split u (fun σ => -v σ) cu cv.neg]
    have : chAvg (fun σ => -v σ) = -chAvg v := by
      have := ckb_avg_const_mul (-1) v
      simpa using this
    rw [this]
  have hB : ∀ a : Fin 3, ckBeta s a = (chAvg (fun σ => chLegN (a.val + 1) σ * v σ) : ℂ)
      + Complex.I * (chAvg (fun σ => chLegN (a.val + 1) σ * u σ) : ℂ) := by
    intro a
    unfold ckBeta
    have : (fun σ => Complex.I * (chLegN (a.val + 1) σ : ℂ) * Complex.exp (-(Complex.I * (ckLin s σ : ℂ)))) =
        fun σ => ((chLegN (a.val + 1) σ * v σ : ℝ) : ℂ) + Complex.I * ((chLegN (a.val + 1) σ * u σ : ℝ) : ℂ) := by
      funext σ
      rw [ckb_exp]
      simp only [hu, hv]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this]
    exact ckb_avgC_split (fun σ => chLegN (a.val + 1) σ * v σ) (fun σ => chLegN (a.val + 1) σ * u σ)
      ((hl a).mul cv) ((hl a).mul cu)
  have e1 := ckb_bessel u cu
  have e2 := ckb_bessel v cv
  have e3 : chAvg (fun σ => u σ ^ 2) + chAvg (fun σ => v σ ^ 2) = 1 := by
    refine (ckb_avg_add (fun σ => u σ ^ 2) (fun σ => v σ ^ 2) (cu.pow 2) (cv.pow 2)).symm.trans ?_
    have : (fun σ => u σ ^ 2 + v σ ^ 2) = fun _ => (1 : ℝ) := by
      funext σ; simp only [hu, hv]; exact Real.cos_sq_add_sin_sq _
    rw [this, ckb_avg_const]
  unfold ckResVar
  rw [hGm]
  simp only [hB, Complex.normSq_apply]
  simp
  simp only [Finset.sum_add_distrib, ← sq]
  nlinarith [e1, e2, e3]

theorem ck_sig2_nonneg (s : Fin 3 → ℝ) : 0 ≤ ckSig2 s := by
  unfold ckSig2
  have := ck_resVar_nonneg s
  have : 0 ≤ ∑ a : Fin 3, (ckBeta s a).im ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  linarith

end GwPaper.Cr

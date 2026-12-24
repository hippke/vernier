-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCoefBound
import GwPaper.CaSerLaw

/-!
# Ca: on the good set the constructed field is an explicit smooth expression

**Statement.** For `ω ∈ caGood caWeight` there are constants `a b c : Fin 4 → ℂ` and continuous `K i` with
`caX θ ω i = Re(a i · caCoef θ 0 + b i · E'_θ(T/2) + c i · E'_θ(-T/2) + ∫_{-T/2}^{T/2} E''_θ(t) K i t dt)` for all `θ`.

**Plan.** By `ca_ser_summable`, `caX θ ω i = Σ'_m ω_m caW θ m i`. Write it as `Re(Σ'_n ζ_n caCoef θ n)` with the
complex coefficient `ζ_n = ω(2k,n) + i ω(2k+1,n)` for `i = 2k` and `ζ_n = -i(ω(2k,n) + i ω(2k+1,n))` for
`i = 2k+1` (`Im z = Re(-i z)`); summability: `|ζ_n| ≤ 2 Σ_c |ω(c,n)|` and `|caCoef θ n| ≤ C/(1+n²)`.
Split off `n = 0` (`tsum_eq_add_tsum_ite`) and use `ca_coef_ibp` for `n ≠ 0`:
`a i = ζ_0`, `b i = Σ'_{n≠0} ζ_n κ_n cos(πn)`, `c i = -Σ'_{n≠0} ζ_n κ_n`, `K i t = -Σ'_{n≠0} ζ_n κ_n cos(πn(t+T/2)/T)`
with `κ_n = (T/(πn))²/T ≤ (T/π²) · 2/(1+n²)`; all series converge absolutely on the good set
(`Σ_n |ω(c,n)|/(1+n²) < ∞`, from `ω ∈ caGood caWeight` and `Summable.comp_injective` for the fibres `c`).
`K i` is continuous (`continuous_tsum` with the summable bound `|ζ_n| κ_n`); swap `Σ'` and `∫`
(`intervalIntegral.hasSum_integral_of_dominated_convergence` or `integral_tsum` with the same bound). About 200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Complex selector: `caW θ (c, n) i = Re(caSmoothRep_sel i c · caCoef θ n)`. -/
private def caSmoothRep_sel (i c : Fin 4) : ℂ :=
  if i = 0 then (if c = 0 then 1 else if c = 1 then Complex.I else 0)
  else if i = 1 then (if c = 0 then -Complex.I else if c = 1 then 1 else 0)
  else if i = 2 then (if c = 2 then 1 else if c = 3 then Complex.I else 0)
  else (if c = 2 then -Complex.I else if c = 3 then 1 else 0)

private lemma caSmoothRep_sel_norm (i c : Fin 4) : ‖caSmoothRep_sel i c‖ ≤ 1 := by
  unfold caSmoothRep_sel
  fin_cases i <;> fin_cases c <;> simp

private lemma caSmoothRep_W (θ : Θ) (m : CaM) (i : Fin 4) :
    caW θ m i = (caSmoothRep_sel i m.1 * caCoef θ m.2).re := by
  obtain ⟨c, n⟩ := m
  unfold caW caSmoothRep_sel
  fin_cases i <;> fin_cases c <;> simp

private lemma caSmoothRep_T : 0 < Tspan := by unfold Tspan; norm_num

/-- `κ_n = (T/(πn))²/T`. -/
private def caSmoothRep_κ (n : ℤ) : ℝ := (Tspan / (π * n)) ^ 2 / Tspan

private lemma caSmoothRep_κ_nonneg (n : ℤ) : 0 ≤ caSmoothRep_κ n := by
  have := caSmoothRep_T
  unfold caSmoothRep_κ; positivity

private lemma caSmoothRep_κ_le {n : ℤ} (hn : n ≠ 0) :
    caSmoothRep_κ n ≤ 2 * Tspan / π ^ 2 * (1 / (1 + (n : ℝ) ^ 2)) := by
  have hT := caSmoothRep_T
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by
      have := Int.one_le_abs hn
      nlinarith [sq_abs n]
    exact_mod_cast this
  have hπ := Real.pi_pos
  unfold caSmoothRep_κ
  rw [div_pow, mul_pow]
  rw [div_le_iff₀ hT]
  have hp : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  rw [show 2 * Tspan / π ^ 2 * (1 / (1 + (n : ℝ) ^ 2)) * Tspan * (π ^ 2 * (n : ℝ) ^ 2)
      = Tspan ^ 2 * (2 * (n : ℝ) ^ 2 / (1 + (n : ℝ) ^ 2)) by field_simp]
  have h2 : 1 ≤ 2 * (n : ℝ) ^ 2 / (1 + (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ this]; linarith
  nlinarith [sq_nonneg Tspan]

section
variable (ω : CaΩ)

private def caSmoothRep_ξ (i : Fin 4) (m : CaM) : ℂ := (ω m : ℂ) * caSmoothRep_sel i m.1

private def caSmoothRep_α (i : Fin 4) (m : CaM) : ℂ := if m.2 = 0 then caSmoothRep_ξ ω i m else 0

private def caSmoothRep_β (i : Fin 4) (m : CaM) : ℂ :=
  if m.2 = 0 then 0 else caSmoothRep_ξ ω i m * ((caSmoothRep_κ m.2 * Real.cos (π * m.2) : ℝ) : ℂ)

private def caSmoothRep_γ (i : Fin 4) (m : CaM) : ℂ :=
  if m.2 = 0 then 0 else -(caSmoothRep_ξ ω i m * ((caSmoothRep_κ m.2 * 1 : ℝ) : ℂ))

private def caSmoothRep_k (i : Fin 4) (m : CaM) (t : ℝ) : ℂ :=
  if m.2 = 0 then 0 else
    -(caSmoothRep_ξ ω i m * ((caSmoothRep_κ m.2 * Real.cos (π * m.2 * (t + Tspan / 2) / Tspan) : ℝ) : ℂ))

private def caSmoothRep_g (m : CaM) : ℝ := (1 + 2 * Tspan / π ^ 2) * (caWeight m * |ω m|)

private lemma caSmoothRep_ξ_norm (i : Fin 4) (m : CaM) : ‖caSmoothRep_ξ ω i m‖ ≤ |ω m| := by
  unfold caSmoothRep_ξ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |ω m| * ‖caSmoothRep_sel i m.1‖ ≤ |ω m| * 1 :=
        mul_le_mul_of_nonneg_left (caSmoothRep_sel_norm _ _) (abs_nonneg _)
    _ = |ω m| := mul_one _

private lemma caSmoothRep_bnd (i : Fin 4) (m : CaM) (hm : m.2 ≠ 0) (r : ℝ) (hr : |r| ≤ 1) :
    ‖caSmoothRep_ξ ω i m * ((caSmoothRep_κ m.2 * r : ℝ) : ℂ)‖ ≤ caSmoothRep_g ω m := by
  have hT := caSmoothRep_T
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (caSmoothRep_κ_nonneg _)]
  have h1 := caSmoothRep_ξ_norm ω i m
  have h2 := caSmoothRep_κ_le hm
  have hκ0 := caSmoothRep_κ_nonneg m.2
  have hw : caWeight m = 1 / (1 + (m.2 : ℝ) ^ 2) := rfl
  have hw0 : 0 ≤ caWeight m := by rw [hw]; positivity
  have hc : 0 ≤ 2 * Tspan / π ^ 2 := by positivity
  unfold caSmoothRep_g
  rw [← hw] at h2
  calc ‖caSmoothRep_ξ ω i m‖ * (caSmoothRep_κ m.2 * |r|)
      ≤ |ω m| * (2 * Tspan / π ^ 2 * caWeight m * 1) := by
        apply mul_le_mul h1 _ (by positivity) (abs_nonneg _)
        exact mul_le_mul h2 hr (abs_nonneg _) (by positivity)
    _ ≤ (1 + 2 * Tspan / π ^ 2) * (caWeight m * |ω m|) := by
        nlinarith [mul_nonneg hw0 (abs_nonneg (ω m))]

private lemma caSmoothRep_g_summable (hω : ω ∈ caGood caWeight) : Summable (caSmoothRep_g ω) :=
  hω.mul_left _

private lemma caSmoothRep_g_nonneg (m : CaM) : 0 ≤ caSmoothRep_g ω m := by
  have hT := caSmoothRep_T
  unfold caSmoothRep_g caWeight; positivity

private lemma caSmoothRep_α_le (i : Fin 4) (m : CaM) : ‖caSmoothRep_α ω i m‖ ≤ caSmoothRep_g ω m := by
  unfold caSmoothRep_α
  split_ifs with hm
  · have hT := caSmoothRep_T
    have h1 := caSmoothRep_ξ_norm ω i m
    have hw : caWeight m = 1 := by simp [caWeight, hm]
    unfold caSmoothRep_g
    rw [hw]
    have : 0 ≤ 2 * Tspan / π ^ 2 := by positivity
    nlinarith [abs_nonneg (ω m)]
  · simpa using caSmoothRep_g_nonneg ω m

private lemma caSmoothRep_β_le (i : Fin 4) (m : CaM) : ‖caSmoothRep_β ω i m‖ ≤ caSmoothRep_g ω m := by
  unfold caSmoothRep_β
  split_ifs with hm
  · simpa using caSmoothRep_g_nonneg ω m
  · exact caSmoothRep_bnd ω i m hm _ (Real.abs_cos_le_one _)

private lemma caSmoothRep_γ_le (i : Fin 4) (m : CaM) : ‖caSmoothRep_γ ω i m‖ ≤ caSmoothRep_g ω m := by
  unfold caSmoothRep_γ
  split_ifs with hm
  · simpa using caSmoothRep_g_nonneg ω m
  · rw [norm_neg]; exact caSmoothRep_bnd ω i m hm _ (by simp)

private lemma caSmoothRep_k_le (i : Fin 4) (m : CaM) (t : ℝ) :
    ‖caSmoothRep_k ω i m t‖ ≤ caSmoothRep_g ω m := by
  unfold caSmoothRep_k
  split_ifs with hm
  · simpa using caSmoothRep_g_nonneg ω m
  · rw [norm_neg]; exact caSmoothRep_bnd ω i m hm _ (Real.abs_cos_le_one _)

private lemma caSmoothRep_k_cont (i : Fin 4) (m : CaM) : Continuous (caSmoothRep_k ω i m) := by
  unfold caSmoothRep_k
  split_ifs
  · exact continuous_const
  · fun_prop

/-- Termwise identity from the integration by parts `ca_coef_ibp`. -/
private lemma caSmoothRep_term (θ : Θ) (i : Fin 4) (m : CaM) :
    caSmoothRep_ξ ω i m * caCoef θ m.2 =
      caSmoothRep_α ω i m * caCoef θ 0 + caSmoothRep_β ω i m * caE1 θ (Tspan / 2) +
        caSmoothRep_γ ω i m * caE1 θ (-(Tspan / 2)) +
        ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * caSmoothRep_k ω i m t := by
  by_cases hm : m.2 = 0
  · simp [caSmoothRep_α, caSmoothRep_β, caSmoothRep_γ, caSmoothRep_k, hm]
  · have hI : (∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * caSmoothRep_k ω i m t) =
        -(caSmoothRep_ξ ω i m * ((caSmoothRep_κ m.2 : ℝ) : ℂ)) *
          ∫ t in (-(Tspan / 2))..(Tspan / 2),
            caE2 θ t * ((Real.cos (π * m.2 * (t + Tspan / 2) / Tspan) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [caSmoothRep_k, hm, ite_false]
      push_cast
      ring
    rw [hI, ca_coef_ibp θ hm]
    simp only [caSmoothRep_α, caSmoothRep_β, caSmoothRep_γ, hm, ite_false, caSmoothRep_κ]
    push_cast
    ring

end

theorem ca_smooth_rep {ω : CaΩ} (hω : ω ∈ caGood caWeight) :
    ∃ (a b c : Fin 4 → ℂ) (K : Fin 4 → ℝ → ℂ), (∀ i, Continuous (K i)) ∧ ∀ θ i,
      caX θ ω i = (a i * caCoef θ 0 + b i * caE1 θ (Tspan / 2) + c i * caE1 θ (-(Tspan / 2)) +
        ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * K i t).re := by
  have hg := caSmoothRep_g_summable ω hω
  have hα : ∀ i, Summable (caSmoothRep_α ω i) := fun i =>
    Summable.of_norm_bounded hg (caSmoothRep_α_le ω i)
  have hβ : ∀ i, Summable (caSmoothRep_β ω i) := fun i =>
    Summable.of_norm_bounded hg (caSmoothRep_β_le ω i)
  have hγ : ∀ i, Summable (caSmoothRep_γ ω i) := fun i =>
    Summable.of_norm_bounded hg (caSmoothRep_γ_le ω i)
  have hk : ∀ i t, Summable (fun m => caSmoothRep_k ω i m t) := fun i t =>
    Summable.of_norm_bounded hg (fun m => caSmoothRep_k_le ω i m t)
  refine ⟨fun i => ∑' m, caSmoothRep_α ω i m, fun i => ∑' m, caSmoothRep_β ω i m,
    fun i => ∑' m, caSmoothRep_γ ω i m, fun i t => ∑' m, caSmoothRep_k ω i m t, ?_, ?_⟩
  · intro i
    exact continuous_tsum (caSmoothRep_k_cont ω i) hg (caSmoothRep_k_le ω i)
  intro θ i
  have cE2 : Continuous (caE2 θ) := by
    unfold caE2 caPhase1 caPhase2 caE phase; fun_prop
  -- swap of sum and integral
  have hint : HasSum (fun m => ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * caSmoothRep_k ω i m t)
      (∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * ∑' m, caSmoothRep_k ω i m t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m t => ‖caE2 θ t‖ * caSmoothRep_g ω m) ?_ ?_ ?_ ?_ ?_
    · intro m
      exact (cE2.mul (caSmoothRep_k_cont ω i m)).aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (caSmoothRep_k_le ω i m t) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun t _ => hg.mul_left _
    · simp_rw [tsum_mul_left]
      exact (cE2.norm.mul continuous_const).intervalIntegrable _ _
    · exact Filter.Eventually.of_forall fun t _ => (hk i t).hasSum.mul_left (caE2 θ t)
  have hsum := ((((hα i).hasSum.mul_right (caCoef θ 0)).add
    ((hβ i).hasSum.mul_right (caE1 θ (Tspan / 2)))).add
    ((hγ i).hasSum.mul_right (caE1 θ (-(Tspan / 2))))).add hint
  rw [show (fun m => caSmoothRep_α ω i m * caCoef θ 0 + caSmoothRep_β ω i m * caE1 θ (Tspan / 2) +
        caSmoothRep_γ ω i m * caE1 θ (-(Tspan / 2)) +
        ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * caSmoothRep_k ω i m t) =
      fun m => caSmoothRep_ξ ω i m * caCoef θ m.2 from
      funext fun m => (caSmoothRep_term ω θ i m).symm] at hsum
  have hre := Complex.hasSum_re hsum
  have hX : caX θ ω i = ∑' m, ω m * caW θ m i :=
    (ca_ser_summable caW caWeight ca_W_bound θ hω i).2
  rw [hX, ← hre.tsum_eq]
  congr 1
  funext m
  rw [caSmoothRep_W, caSmoothRep_ξ, mul_assoc, Complex.re_ofReal_mul]

end GwPaper.Cr

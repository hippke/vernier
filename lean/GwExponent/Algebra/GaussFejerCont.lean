-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussFejerDomin

/-!
# Fejér domination for label laws with bounded density on a box (package `GaussFejerCont`)

Source: GE.md Thm 2.1 Steps 2-3: `FejerDom μ t φ lam (C_ρ) l3` with `C_ρ = (π²/4) ρmax l1 l2 l3`, for any times and
phases, under the named hypothesis `FejerFT l3` only.

Proof plan. `f(λ) = ‖∑_k x_k v_k(λ)‖²` is continuous (`continuous_finset_sum`, `Complex.continuous_exp`, `dot3` polynomial)
and bounded by `(∑_k ‖x_k‖)²` (`norm_sum_le`, `‖v_k‖ = 1`). `integral_le_fejerRef` reduces to `∫ f q`. Expand
`‖Z‖² = Re (Z conj Z) = Re ∑_{k,k'} x_k conj(x_k') v_k conj(v_k')` (`Complex.sq_norm`, `Complex.mul_conj`,
`Finset.sum_mul_sum`) and `v_k conj(v_k') = eC(φ_k - φ_k') eC(dot3 λ (cubicp t_k - cubicp t_k'))` (`Complex.exp_add`,
`Complex.exp_conj`). Then `∫ f q = Re ∑_{k,k'} x_k conj(x_k') eC(φ_k - φ_k') ∫ q eC(dot3 λ Δ_{kk'})` (`integral_finset_sum`,
`integral_mul_left`, `integral_re`; integrability: `fejerRef_integrable` times a bounded continuous function), and
`Re z ≤ ‖z‖ ≤ ∑ ‖x_k‖‖x_k'‖ ‖∫ q eC(·)‖ ≤ ∑ ‖x_k‖‖x_k'‖ fejW l3 t_k t_k'` by `fejerRef_char` with
`Δ₃ = (t_k³ - t_k'³)/6` (`cubicp`, `abs_div`, `l3 |Δ₃| = l3 |t_k³ - t_k'³|/6`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- `|e(x)| = 1`. -/
private lemma fc_norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  have h : eC x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold eC; congr 1; push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

/-- `e(x + y) = e(x) e(y)`. -/
private lemma fc_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `e(x) conj(e(y)) = e(x - y)`. -/
private lemma fc_eC_mul_conj (x y : ℝ) : eC x * (starRingEnd ℂ) (eC y) = eC (x - y) := by
  unfold eC
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

/-- The phasor product `v_k(λ) conj(v_k'(λ)) = e(φ_k - φ_k') e(λ · (p(t_k) - p(t_k')))`. -/
private lemma fc_gPhasor_mul_conj (t t' φ φ' : ℝ) (lam : ℝ × ℝ × ℝ) :
    gPhasor t φ lam * (starRingEnd ℂ) (gPhasor t' φ' lam) =
      eC (φ - φ') * eC (dot3 lam (cubicp t - cubicp t')) := by
  unfold gPhasor
  rw [fc_eC_mul_conj, ← fc_eC_add]
  congr 1
  simp only [dot3, cubicp, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Expansion of the squared modulus of a finite phasor sum (as a complex number):
`‖∑ x_k v_k‖² = ∑_{k,k'} x_k conj(x_k') e(φ_k - φ_k') e(λ · (p(t_k) - p(t_k')))`. -/
private lemma fc_norm_sq_expand {Nt : ℕ} (t φ : Fin Nt → ℝ) (x : Fin Nt → ℂ) (lam : ℝ × ℝ × ℝ) :
    ((‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ k', (x k * (starRingEnd ℂ) (x k') * eC (φ k - φ k')) *
        eC (dot3 lam (cubicp (t k) - cubicp (t k'))) := by
  have hZ : ((‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 : ℝ) : ℂ) =
      (∑ k, x k * gPhasor (t k) (φ k) lam) * (starRingEnd ℂ) (∑ k, x k * gPhasor (t k) (φ k) lam) := by
    rw [Complex.mul_conj']; push_cast; ring
  rw [hZ]
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  have h := fc_gPhasor_mul_conj (t k) (t k') (φ k) (φ k') lam
  linear_combination (x k * (starRingEnd ℂ) (x k')) * h

/-- Fejér quadratic bound: `∫ ‖∑ x_k v_k‖² q dλ ≤ ∑_{k,k'} ‖x_k‖ ‖x_k'‖ fejW(t_k, t_k')` for the reference law
`q = fejerRef`, under the named hypothesis `FejerFT l3`. -/
private lemma fc_integral_quad_le {a1 a2 a3 l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
    (hFT : FejerFT l3) {Nt : ℕ} (t φ : Fin Nt → ℝ) (x : Fin Nt → ℂ) :
    ∫ lam, ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 * fejerRef a1 a2 a3 l1 l2 l3 lam ≤
      ∑ k, ∑ k', ‖x k‖ * ‖x k'‖ * fejW l3 (t k) (t k') := by
  -- the kernel `e(λ · d) q(λ)` is integrable (bounded times integrable)
  have hw : ∀ d : ℝ × ℝ × ℝ, Integrable (fun lam => eC (dot3 lam d) * ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ)) := by
    intro d
    have hc : Continuous (fun lam : ℝ × ℝ × ℝ => eC (dot3 lam d)) := by
      unfold eC dot3; fun_prop
    exact Integrable.bdd_mul (c := 1) ((fejerRef_integrable hl1 hl2 hl3 hFT).ofReal)
      hc.aestronglyMeasurable (ae_of_all _ (fun lam => (fc_norm_eC _).le))
  -- each kernel integral is bounded by the Fejér weight
  have hI : ∀ k k' : Fin Nt, ‖∫ lam, eC (dot3 lam (cubicp (t k) - cubicp (t k'))) *
      ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ)‖ ≤ fejW l3 (t k) (t k') := by
    intro k k'
    have h := fejerRef_char (a1 := a1) (a2 := a2) (a3 := a3) hl1 hl2 hl3 hFT (cubicp (t k) - cubicp (t k'))
    have e : (fun lam => eC (dot3 lam (cubicp (t k) - cubicp (t k'))) *
        ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ)) =
        (fun lam => ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) *
          eC (dot3 lam (cubicp (t k) - cubicp (t k')))) :=
      funext fun lam => mul_comm _ _
    rw [e]
    refine h.trans (le_of_eq ?_)
    unfold fejW
    have habs : |t k ^ 3 / 6 - t k' ^ 3 / 6| = |t k ^ 3 - t k' ^ 3| / 6 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    simp only [cubicp, Prod.snd_sub]
    congr 1
    rw [habs]; ring
  -- pointwise, the complex-valued integrand is a finite sum of kernel terms
  have hpt : ∀ lam : ℝ × ℝ × ℝ, ((‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 *
      fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) =
      ∑ k, ∑ k', (x k * (starRingEnd ℂ) (x k') * eC (φ k - φ k')) *
        (eC (dot3 lam (cubicp (t k) - cubicp (t k'))) *
          ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ)) := by
    intro lam
    rw [Complex.ofReal_mul, fc_norm_sq_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  -- integrate termwise
  have hcast : ((∫ lam, ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 *
      fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) =
      ∑ k, ∑ k', (x k * (starRingEnd ℂ) (x k') * eC (φ k - φ k')) *
        ∫ lam, eC (dot3 lam (cubicp (t k) - cubicp (t k'))) *
          ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) := by
    have h0 : ((∫ lam, ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 *
        fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) =
        ∫ lam, ((‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 *
          fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [h0, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k' _ => ?_
        rw [integral_const_mul]
      · intro k' _
        exact (hw _).const_mul _
    · intro k _
      exact integrable_finsetSum _ fun k' _ => (hw _).const_mul _
  -- take real parts and estimate
  set S := ∫ lam, ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 *
      fejerRef a1 a2 a3 l1 l2 l3 lam with hS
  have hSre : S = (∑ k, ∑ k', (x k * (starRingEnd ℂ) (x k') * eC (φ k - φ k')) *
        ∫ lam, eC (dot3 lam (cubicp (t k) - cubicp (t k'))) *
          ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ)).re := by
    rw [← hcast, Complex.ofReal_re]
  rw [hSre]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
  rw [norm_mul]
  simp only [norm_mul, Complex.norm_conj, fc_norm_eC, mul_one]
  exact mul_le_mul_of_nonneg_left (hI k k') (by positivity)

theorem fejerDom_of_density {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam) {a1 a2 a3 l1 l2 l3 ρmax : ℝ} (hl1 : 0 < l1)
    (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 ≤ ρmax)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) {Nt : ℕ} (t φ : Fin Nt → ℝ) :
    FejerDom μ t φ lam (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3)) l3 := by
  unfold FejerDom
  intro x
  have hC : 0 ≤ Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) := by positivity
  -- the integrand `f(λ) = ‖∑ x_k v_k(λ)‖²` is continuous and bounded by `(∑ ‖x_k‖)²`
  have hg_cont : Continuous (fun lam : ℝ × ℝ × ℝ => ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2) := by
    unfold gPhasor eC dot3 cubicp
    fun_prop
  have hbd : ∃ M, ∀ lam : ℝ × ℝ × ℝ, ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2 ≤ M := by
    refine ⟨(∑ k, ‖x k‖) ^ 2, fun lam => ?_⟩
    have h1 : ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ≤ ∑ k, ‖x k‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_mul]
      have hv : ‖gPhasor (t k) (φ k) lam‖ = 1 := fc_norm_eC _
      rw [hv, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have key := integral_le_fejerRef μ lam hlam hl1 hl2 hl3 hρ hdens hFT
    (fun lam => ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ^ 2) hg_cont (fun _ => sq_nonneg _) hbd
  have hq := fc_integral_quad_le (a1 := a1) (a2 := a2) (a3 := a3) hl1 hl2 hl3 hFT t φ x
  exact key.trans (mul_le_mul_of_nonneg_left hq hC)

end GwExponent.Algebra

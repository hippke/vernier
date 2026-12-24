-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcL2
import GwPaper.CcComplete
import GwPaper.CcProj

/-!
# CcParseval: Parseval identity for the radial chaos coefficients (package)

* `cc_phi_span_orth_eq_bot`: the orthogonal complement of `span {φ_m}` in `Lp ℝ 2 (volume.restrict (Ioi 0))` is `⊥`.
* `cc_parseval`: for `H` measurable with `∫ H² w < ∞`: `Σ_m ccCoef H m ² /(m+1) = ∫ H² w` (as `HasSum`).
* `cc_parseval_chaos`: `Σ_m chaosCoef h m = radSecond h` (as `HasSum`), the "Var h = Σ_{m ≥ 1} c_m" of U5 Lemma I4.
* `cc_proj_error_tendsto`: `∫ (H - P_N H)² w → 0` (`N → ∞`).

## Proof plan
1. `cc_phi_span_orth_eq_bot`: `Submodule.eq_bot_iff`; take `g ∈ (span …)ᗮ`, so `inner ℝ (φ_m) g = 0` for all `m`
   (`Submodule.mem_orthogonal'`/`inner_right_of_mem_orthogonal` with `subset_span ⟨m, rfl⟩`). Put
   `f x := g x / ccSqW x` (a.e.-strongly measurable: `Lp.aestronglyMeasurable g` divided by a continuous function).
   On `Ioi 0`, `f² w = g²` and `f L_m w = √(m+1) φ_m g` (`ccSqW² = w`, `ccSqW > 0`), so `∫ f² w = ‖g‖² < ∞`
   (`Lp.memLp g`, `memLp_two_iff_integrable_sq`) and `∫ f L_m w = √(m+1) ⟪φ_m, g⟫ = 0`
   (`L2.inner_def`, `MemLp.coeFn_toLp`). `CcComplete.cc_laguerre_complete` gives `f = 0` a.e., so `g = f √w = 0` a.e.,
   so `g = 0` (`Lp.eq_zero_iff_ae_eq_zero`).
2. `b := HilbertBasis.mkOfOrthogonalEqBot cc_phi_orthonormal cc_phi_span_orth_eq_bot`; `HilbertBasis.coe_mkOfOrthogonalEqBot`.
   With `x := (cc_memLp_mul_sqw hH hH2).toLp (H √w)`: `b.hasSum_inner_mul_inner x x :
   HasSum (fun m => ⟪x, φ_m⟫ ⟪φ_m, x⟫) ⟪x, x⟫`.
3. Translate: `⟪x, φ_m⟫ = ⟪φ_m, x⟫ = ccCoef H m / √(m+1)` (CcL2 `cc_inner_toLp`, `cc_integral_phi_mul`, `real_inner_comm`);
   product `= ccCoef H m ² / (m+1)` (`div_pow`, `Real.sq_sqrt`); `⟪x, x⟫ = ∫ H² w` (`cc_integral_mul_sqw_sq`).
4. `cc_parseval_chaos`: `cc_parseval` with `H = fun x => h (2 x)` (measurable: `hh.comp (measurable_const_mul 2)`),
   `chaosCoef h m = ccCoef H m ^ 2/(m+1)` (`rfl`, CcLagBasic `cc_chaosCoef_eq`), `radSecond` is `∫ H² w` (`rfl`).
5. `cc_proj_error_tendsto`: CcProj `cc_proj_error` writes the error as `∫ H² w - Σ_{m<N+1} a_m²/(m+1)`; the partial
   sums tend to `∫ H² w` (`HasSum.tendsto_sum_nat` composed with `tendsto_add_atTop_nat 1`), so the error tends to `0`
   (`tendsto_const_nhds.sub`, `sub_self`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma ccpa_sqw_sq {x : ℝ} (hx : 0 ≤ x) : ccSqW x ^ 2 = x * Real.exp (-x) := by
  unfold ccSqW
  exact Real.sq_sqrt (mul_nonneg hx (Real.exp_pos _).le)

private lemma ccpa_cont_sqw : Continuous ccSqW := by
  unfold ccSqW
  fun_prop

private lemma ccpa_sqw_pos {x : ℝ} (hx : 0 < x) : 0 < ccSqW x := by
  unfold ccSqW
  exact Real.sqrt_pos.2 (mul_pos hx (Real.exp_pos _))

private lemma ccpa_inner_phi (m : ℕ) (g : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    inner ℝ ((cc_memLp_phi m).toLp (ccPhi m)) g = ∫ x in Ioi (0 : ℝ), ccPhi m x * (g : ℝ → ℝ) x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(cc_memLp_phi m).coeFn_toLp] with x h1
  rw [h1]
  simp [mul_comm]

theorem cc_phi_span_orth_eq_bot :
    (Submodule.span ℝ (Set.range fun m : ℕ => (cc_memLp_phi m).toLp (ccPhi m)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have horth : ∀ m : ℕ, inner ℝ ((cc_memLp_phi m).toLp (ccPhi m)) g = 0 := fun m =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self (f := fun m : ℕ => (cc_memLp_phi m).toLp (ccPhi m)) m)) hg
  have hgm : AEStronglyMeasurable (g : ℝ → ℝ) (volume.restrict (Ioi (0 : ℝ))) :=
    Lp.aestronglyMeasurable g
  have hfm : AEStronglyMeasurable (fun x => (g : ℝ → ℝ) x / ccSqW x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hgm.aemeasurable.div ccpa_cont_sqw.measurable.aemeasurable).aestronglyMeasurable
  have hg2 : IntegrableOn (fun x => (g : ℝ → ℝ) x ^ 2) (Ioi (0 : ℝ)) :=
    (memLp_two_iff_integrable_sq hgm).1 (Lp.memLp g)
  have hf2 : IntegrableOn (fun x => ((g : ℝ → ℝ) x / ccSqW x) ^ 2 * x * Real.exp (-x)) (Ioi 0) := by
    refine hg2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have h := ccpa_sqw_sq (le_of_lt hx)
    have hs := (ccpa_sqw_pos hx).ne'
    show (g : ℝ → ℝ) x ^ 2 = ((g : ℝ → ℝ) x / ccSqW x) ^ 2 * x * Real.exp (-x)
    rw [mul_assoc, ← h]
    field_simp
  have hzero : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ),
      ((g : ℝ → ℝ) x / ccSqW x) * lagL m x * x * Real.exp (-x) = 0 := by
    intro m
    have e : ∫ x in Ioi (0 : ℝ), ((g : ℝ → ℝ) x / ccSqW x) * lagL m x * x * Real.exp (-x) =
        Real.sqrt ((m : ℝ) + 1) * ∫ x in Ioi (0 : ℝ), ccPhi m x * (g : ℝ → ℝ) x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have h := ccpa_sqw_sq (le_of_lt hx)
      have hs := (ccpa_sqw_pos hx).ne'
      have hq : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      show ((g : ℝ → ℝ) x / ccSqW x) * lagL m x * x * Real.exp (-x) =
        Real.sqrt ((m : ℝ) + 1) * (ccPhi m x * (g : ℝ → ℝ) x)
      unfold ccPhi
      rw [mul_assoc _ x, ← h]
      field_simp
    rw [e, ← ccpa_inner_phi, horth, mul_zero]
  have hc := cc_laguerre_complete hfm hf2 hzero
  have hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with x hx hxm
    have hs := (ccpa_sqw_pos hxm).ne'
    rw [div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · exact hx
    · exact absurd hx hs
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hae

theorem cc_parseval {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    HasSum (fun m : ℕ => ccCoef H m ^ 2 / ((m : ℝ) + 1)) (∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x)) := by
  set b := HilbertBasis.mkOfOrthogonalEqBot cc_phi_orthonormal cc_phi_span_orth_eq_bot with hb
  have hbm : ∀ m : ℕ, b m = (cc_memLp_phi m).toLp (ccPhi m) := fun m => by
    rw [hb, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hmem := cc_memLp_mul_sqw hH.aestronglyMeasurable hH2
  set x := hmem.toLp (fun x => H x * ccSqW x) with hx
  have h := b.hasSum_inner_mul_inner x x
  have e1 : ∀ m : ℕ, inner ℝ (b m) x = ccCoef H m / Real.sqrt ((m : ℝ) + 1) := fun m => by
    rw [hbm, hx, cc_inner_toLp, cc_integral_phi_mul hH.aestronglyMeasurable hH2]
  have e2 : ∀ m : ℕ, inner ℝ x (b m) * inner ℝ (b m) x = ccCoef H m ^ 2 / ((m : ℝ) + 1) := fun m => by
    rw [real_inner_comm, e1, div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by positivity)]
  have e3 : inner ℝ x x = ∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x) := by
    rw [hx, cc_inner_toLp, cc_integral_mul_sqw_sq]
  simp_rw [e2] at h
  rwa [e3] at h

theorem cc_parseval_chaos {h : ℝ → ℝ} (hh : Measurable h)
    (hsq : IntegrableOn (fun x => h (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    HasSum (fun m : ℕ => chaosCoef h m) (radSecond h) := by
  exact cc_parseval (H := fun x => h (2 * x)) (hh.comp (measurable_const_mul 2)) hsq

theorem cc_proj_error_tendsto {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    Tendsto (fun N : ℕ => ∫ x in Ioi (0 : ℝ), (H x - ccProj H N x) ^ 2 * x * Real.exp (-x)) atTop (𝓝 0) := by
  have hs := (cc_parseval hH hH2).tendsto_sum_nat
  have hs' := hs.comp (tendsto_add_atTop_nat 1)
  have := (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x))).sub hs'
  rw [sub_self] at this
  refine this.congr (fun N => ?_)
  rw [cc_proj_error hH hH2 N]
  rfl

end GwPaper.Cr

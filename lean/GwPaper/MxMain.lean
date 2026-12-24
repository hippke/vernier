-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxRecursion
import GwPaper.MxRigid
import GwPaper.MxNullBound
import GwPaper.MxVdelta
import GwPaper.MxDetect
import GwPaper.MxUnionLimit
import GwPaper.MxDepthAlg
import GwPaper.MxAnyThreshold
import GwPaper.MxIndicLeaf
import GwPaper.MxKappa
import GwPaper.MxLSIdentity
import GwPaper.MxKernelB
import GwPaper.MxResidExp
import GwPaper.MxIntegratedBM
import GwPaper.MxStepVar
import GwPaper.MxTstarOpt
import GwPaper.MxTstarNum
import GwPaper.MxModels

/-!
# MxMain — headline theorems for max-plus frequency tracking (paper Sect. 3.1, Sect. 5.3)

1. `mx_maxplus_eq_max_tracks`, `mx_maxplus_rigid`: Eq. (maxplus) is the maximum over δ-tracks; δ = 0 is the rigid sum.
2. `mx_false_alarm`: union–Chernoff bound `P(max_j V_N(j) ≥ (N+1) v) ≤ n (2δ+1)^N exp(-(N+1) I(v))` in noise.
3. `mx_vdelta_exists_unique`, `mx_v1`, `mx_v2`: `v_δ` exists uniquely; `v_1 ∈ (9.765, 9.775)`, `v_2 ∈ (11.405, 11.415)`
   (paper: "v_1 = 9.78" must read 9.77).
4. `mx_union_dichotomy`, `mx_trackdepth`, `mx_trackdepth_identity`, `mx_saturation_any_threshold`: saturation of the
   achievable depth with the span (union-bound thresholds need `v > v_δ`; the true track is detected with probability
   → 1 iff `D² < 0.24 g T (1-μ)/(v-4)`, independent of the number of segments; for ANY threshold with false-alarm
   probability ≤ α < 1 the per-segment level exceeds 4.26 - ε, so signals with `ν < 0.26` are missed).
5. `mx_retained_power_lb`, `mx_ls_residual_min`, `mx_brownian_ls_residual`, `mx_tstar`, `mx_step_variance`:
   retained power `≥ 1 - ⟨r²⟩`; expected least-squares phase residual of a unit segment under Brownian frequency
   wandering `= 1/420` (source notes: 1/396); `T(1 - (2π)² w T³/420)` is maximised at
   `T_*³ = 105/(4π² w) ∈ (2.65/w, 2.67/w)` with 75 % power kept; the rms segment-mean frequency step at `T_*` is
   `√(35/(2π²)) ∈ (1.33, 1.34)` bins of `1/T_*` for every `w`.

**Proof plan.** Each theorem is a direct combination of the named package lemmas (see the imports):
1 ← `MxRecursion`, `MxRigid`; 2 ← `MxNullBound`; 3 ← `MxRateMono.mx_exists_unique_root` (with `0 < log(2δ+1)`,
`Real.log_pos`, `δ ≥ 1`), `MxVdelta`; `mx_union_dichotomy` ← `MxRateMono.mx_lt_chiRate_iff`/`mx_chiRate_lt_iff`,
`MxUnionLimit`; `mx_trackdepth` ← `MxDepthAlg.mx_lt_iff_depth`/`mx_gt_iff_depth` (to get `4 + ν < v` resp.
`v < 4 + ν` for `ν = ρ²(1-μ) ≥ 0`, `mx_nu_nonneg`), then `MxDetect`; `mx_trackdepth_identity` ← `mx_eq_iff_depth`;
`mx_saturation_any_threshold`: `ε := (0.26 - ν)/2`, `v0 := 4 + (0.26 + ν)/2 > 4 + ν`, `c` from
`mx_detect_vanishes (v := v0)`, `N0` with `96 < (N0+1) ε² (1-α)` (`exists_nat_gt`), then for `N ≥ N0`:
`mx_threshold_lower` gives `τ > (N+1)(maxMeanLB - ε) ≥ (N+1) v0` (`mx_indic_leaf` unfolds to `4.26 ≤ maxMeanLB`),
so `{τ ≤ Σ Y} ⊆ {(N+1) v0 ≤ Σ Y}` (`measureReal_mono`) and the detection bound applies with `M = N + 1`
(`Nat.cast_succ`). 5 ← `MxKappa`; `MxLSIdentity`; `MxIntegratedBM` + `MxResidExp.mx_expected_lsResid_ibK` +
`MxKernelB.mx_c1Expr_eq`; `mx_tstar`: `residVar w T = A T³` with `A = π² w/105` (`residVar`, `ring`), `1/(4A) = 105/(4π² w)`,
`MxTstarOpt`, and `MxTstarNum` divided by `w` (`div_lt_div_of_pos_right`); `2 w T_*³/3 = 35/(2π²)` (`field_simp`).
`mx_step_variance` ← `MxFubiniSq.mx_expect_sq_int (f := 1)` + `MxStepVar.mx_stepK_int`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped NNReal

/-! ## Target 1 -/

/-- **Eq. (maxplus) = maximum over δ-tracks.** -/
theorem mx_maxplus_eq_max_tracks {n : ℕ} (X : ℕ → Fin n → ℝ) (δ N : ℕ) :
    (∀ t : Fin (N + 1) → Fin n, IsTrack δ N t → trackSum X t ≤ maxplusV X δ N (t (Fin.last N))) ∧
      ∀ j, ∃ t : Fin (N + 1) → Fin n, IsTrack δ N t ∧ t (Fin.last N) = j ∧
        trackSum X t = maxplusV X δ N j := by
  exact ⟨mx_trackSum_le_maxplusV X δ N, fun j => mx_exists_track_eq_maxplusV X δ N j⟩

/-- **δ = 0 recovers the rigid sum.** -/
theorem mx_maxplus_rigid {n : ℕ} (X : ℕ → Fin n → ℝ) (N : ℕ) (j : Fin n) :
    maxplusV X 0 N j = ∑ g ∈ Finset.range (N + 1), X g j := by
  have h := mx_maxplusV_zero X N j
  exact h

/-! ## Target 2 -/

/-- **Union–Chernoff false-alarm bound** over the `n (2δ+1)^N` tracks of `N + 1` segments. -/
theorem mx_false_alarm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n δ N : ℕ} (X : ℕ → Fin n → Ω → ℝ) (hmeas : ∀ g j, Measurable (X g j))
    (hlaw : ∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P)
    {v : ℝ} (hv : 4 ≤ v) :
    P.real {ω | ∃ j, ((N : ℝ) + 1) * v ≤ maxplusV (fun g j => X g j ω) δ N j} ≤
      (n : ℝ) * (2 * (δ : ℝ) + 1) ^ N * Real.exp (-((N : ℝ) + 1) * ((v - 4) / 2 - 2 * Real.log (v / 4))) := by
  have h := mx_null_union_chernoff (P := P) (δ := δ) X hmeas hlaw hind hv
  unfold unionVal chiRate at h
  exact h

/-! ## Target 3 -/

/-- **`v_δ` exists and is unique** (`δ ≥ 1`). -/
theorem mx_vdelta_exists_unique {δ : ℕ} (hδ : 1 ≤ δ) :
    ∃! v : ℝ, 4 < v ∧ (v - 4) / 2 - 2 * Real.log (v / 4) = Real.log (2 * δ + 1) := by
  have hpos : 0 < Real.log (2 * (δ : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    linarith
  exact mx_exists_unique_root hpos

/-- **`v_1 = 9.77`** (two decimals). -/
theorem mx_v1 {v : ℝ} (hv : 4 < v) (h : (v - 4) / 2 - 2 * Real.log (v / 4) = Real.log 3) :
    (9.765 : ℝ) < v ∧ v < 9.775 := by
  exact mx_v1_interval hv h

/-- **`v_2 = 11.41`** (two decimals). -/
theorem mx_v2 {v : ℝ} (hv : 4 < v) (h : (v - 4) / 2 - 2 * Real.log (v / 4) = Real.log 5) :
    (11.405 : ℝ) < v ∧ v < 11.415 := by
  exact mx_v2_interval hv h

/-! ## Target 4 -/

/-- **Union-bound certification needs `v > v_δ`**: above `v_δ` the bound vanishes as the span grows, below it diverges. -/
theorem mx_union_dichotomy {δ n : ℕ} (hn : 1 ≤ n) {vδ : ℝ} (hvδ : 4 < vδ)
    (hroot : chiRate vδ = Real.log (2 * δ + 1)) {v : ℝ} (hv : 4 ≤ v) :
    (vδ < v → Tendsto (fun N : ℕ => unionVal n δ N v) atTop (𝓝 0)) ∧
      (v < vδ → Tendsto (fun N : ℕ => unionVal n δ N v) atTop atTop) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact mx_unionVal_tendsto_zero n δ ((mx_lt_chiRate_iff hvδ hroot hv).mpr h)
  · exact mx_unionVal_tendsto_top hn δ ((mx_chiRate_lt_iff hvδ hroot hv).mpr h)

/-- **Eq. (trackdepth) as a span-independent detection boundary.** Per-segment level `v > 4`; signal with
`ρ²(T) = 0.24 g T/D²` and mismatch `μ` along the true track (mean non-centrality `ρ²(1-μ)` per segment). For
`D² > 0.24 g T (1-μ)/(v-4)` the true-track detection probability is `≤ e^{-cM}`, for `D² < …` it is `≥ 1 - e^{-cM}`,
with `c` independent of the number of segments `M`. -/
theorem mx_trackdepth {g T D μ v : ℝ} (hg : 0 < g) (hT : 0 < T) (hD : 0 < D) (hμ0 : 0 ≤ μ) (hμ : μ < 1)
    (hv : 4 < v) :
    (depthSq g T μ v < D ^ 2 → ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (M : ℕ) (Y : Fin M → Ω → ℝ) (νs : Fin M → ℝ≥0), (∀ k, Measurable (Y k)) →
      iIndepFun Y P → (∀ k, P.map (Y k) = GwQ1.ncx2 (νs k)) →
      (∑ k, (νs k : ℝ)) ≤ M * (rhoSq g T D * (1 - μ)) →
      P.real {ω | (M : ℝ) * v ≤ ∑ k, Y k ω} ≤ Real.exp (-c * M)) ∧
    (D ^ 2 < depthSq g T μ v → ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (M : ℕ) (Y : Fin M → Ω → ℝ) (νs : Fin M → ℝ≥0), (∀ k, Measurable (Y k)) →
      iIndepFun Y P → (∀ k, P.map (Y k) = GwQ1.ncx2 (νs k)) →
      (M : ℝ) * (rhoSq g T D * (1 - μ)) ≤ ∑ k, (νs k : ℝ) →
      1 - Real.exp (-c * M) ≤ P.real {ω | (M : ℝ) * v ≤ ∑ k, Y k ω}) := by
  constructor
  · intro h
    have h' : 4 + rhoSq g T D * (1 - μ) < v := (mx_lt_iff_depth hg hT hD hμ hv).mpr h
    exact mx_detect_vanishes (mx_nu_nonneg hg.le hT.le hμ.le) h'
  · intro h
    have h' : v < 4 + rhoSq g T D * (1 - μ) := (mx_gt_iff_depth hg hT hD hμ hv).mpr h
    exact mx_detect_tends_one (mx_nu_nonneg hg.le hT.le hμ.le) h'

/-- **Eq. (trackdepth) identity**: `ρ²(T)(1-μ) = v - 4 ↔ D² = 0.24 g T (1-μ)/(v-4)`. -/
theorem mx_trackdepth_identity {g T D μ v : ℝ} (hg : 0 < g) (hT : 0 < T) (hD : 0 < D) (hμ : μ < 1)
    (hv : 4 < v) : rhoSq g T D * (1 - μ) = v - 4 ↔ D ^ 2 = 0.24 * g * T * (1 - μ) / (v - 4) := by
  have h := mx_eq_iff_depth hg hT hD hμ hv
  unfold depthSq at h
  exact h

/-- **Saturation for every threshold.** For `δ ≥ 1`, false-alarm level `α < 1` and mean non-centrality `ν < 0.26`
there are `c > 0` and `N0` such that for all `N ≥ N0`: every threshold `τ` whose false-alarm probability in a null
model (χ²₄ cells, independent segments, two independent adjacent cells) is `≤ α` detects the true track of a signal
with `Σ ν_g ≤ (N+1) ν` with probability at most `e^{-c (N+1)}`. -/
theorem mx_saturation_any_threshold {δ : ℕ} (hδ : 1 ≤ δ) {α ν : ℝ} (hα : α < 1) (hν0 : 0 ≤ ν)
    (hν : ν < 0.26) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ τ : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
        (X : ℕ → Fin n → Ω → ℝ) (c0 c1 : Fin n),
        (∀ g j, Measurable (X g j)) → (∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1) →
        iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P →
        (c1 : ℤ) = (c0 : ℤ) + 1 → (∀ g : Fin (N + 1), IndepFun (X g c0) (X g c1) P) →
        P.real {ω | ∃ j, τ ≤ maxplusV (fun g j => X g j ω) δ N j} ≤ α →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Y : Fin (N + 1) → Ω' → ℝ) (νs : Fin (N + 1) → ℝ≥0),
        (∀ k, Measurable (Y k)) → iIndepFun Y P' → (∀ k, P'.map (Y k) = GwQ1.ncx2 (νs k)) →
        (∑ k, (νs k : ℝ)) ≤ ((N : ℝ) + 1) * ν →
        P'.real {ω | τ ≤ ∑ k, Y k ω} ≤ Real.exp (-c * ((N : ℝ) + 1)) := by
  set ε : ℝ := (0.26 - ν) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set v0 : ℝ := 4 + (0.26 + ν) / 2 with hv0
  have hv0gt : 4 + ν < v0 := by rw [hv0]; linarith
  obtain ⟨c, hc, hdet⟩ := mx_detect_vanishes hν0 hv0gt
  have h1α : 0 < 1 - α := by linarith
  have hεα : 0 < ε ^ 2 * (1 - α) := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (96 / (ε ^ 2 * (1 - α)))
  refine ⟨c, hc, N0, fun N hN τ Ω _ P _ n X c0 c1 hmeas hlaw hind hcc hcell hFA Ω' _ P' _ Y νs hY hYind hYlaw hνs => ?_⟩
  have hNN : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hbig : 96 < ((N : ℝ) + 1) * ε ^ 2 * (1 - α) := by
    have h96 : 96 < (N0 : ℝ) * (ε ^ 2 * (1 - α)) := by
      rwa [div_lt_iff₀ hεα] at hN0
    have : (N0 : ℝ) * (ε ^ 2 * (1 - α)) ≤ ((N : ℝ) + 1) * (ε ^ 2 * (1 - α)) := by
      apply mul_le_mul_of_nonneg_right _ hεα.le
      linarith
    nlinarith
  have hτ := mx_threshold_lower (P := P) hδ X hmeas hlaw hind c0 c1 hcc hcell hεpos hFA hbig
  have hML : (4.26 : ℝ) ≤ maxMeanLB := by
    have := mx_indic_leaf
    unfold maxMeanLB
    norm_num at this ⊢
    linarith
  have hv0le : v0 ≤ maxMeanLB - ε := by rw [hv0, hε]; linarith
  have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hle : ((N : ℝ) + 1) * v0 ≤ τ :=
    ((mul_le_mul_of_nonneg_left hv0le hN1).trans hτ.le)
  have hsub : {ω | τ ≤ ∑ k, Y k ω} ⊆ {ω | (((N + 1 : ℕ) : ℝ)) * v0 ≤ ∑ k, Y k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    push_cast
    linarith
  have hb := hdet P' (N + 1) Y νs hY hYind hYlaw (by push_cast; exact hνs)
  calc P'.real {ω | τ ≤ ∑ k, Y k ω}
      ≤ P'.real {ω | (((N + 1 : ℕ) : ℝ)) * v0 ≤ ∑ k, Y k ω} := measureReal_mono hsub
    _ ≤ Real.exp (-c * (((N + 1 : ℕ) : ℝ))) := hb
    _ = Real.exp (-c * ((N : ℝ) + 1)) := by push_cast; rfl

/-! ## Target 5 -/

/-- **Retained power ≥ 1 - mean-square phase residual.** -/
theorem mx_retained_power_lb' {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {r : ℝ → ℝ} (hr : Measurable r)
    (hr2 : Integrable (fun t => r t ^ 2) ρ) :
    1 - ∫ t, r t ^ 2 ∂ρ ≤ ‖∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ‖ ^ 2 := by
  exact mx_retained_power_lb hr hr2

/-- **`lsResid` is the least-squares residual after removing phase offset and frequency.** -/
theorem mx_ls_residual_min {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    (∀ a b : ℝ, lsResid φ ≤ ∫ t in (0 : ℝ)..1, (φ t - a - b * t) ^ 2) ∧
      ∃ a b : ℝ, ∫ t in (0 : ℝ)..1, (φ t - a - b * t) ^ 2 = lsResid φ := by
  exact ⟨mx_lsResid_le hφ, mx_lsResid_attained hφ⟩

/-- **Expected least-squares phase residual under Brownian frequency wandering is 1/420** (unit segment, unit
diffusion; `(2π)² w T³/420` after scaling). -/
theorem mx_brownian_ls_residual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) :
    ∫ ω, lsResid (ibPhase B ω) ∂P = 1 / 420 := by
  obtain ⟨hm, hc, hi, hK⟩ := mx_ibPhase_hyps (P := P) B hB hmeasB hcont
  rw [mx_expected_lsResid_ibK (P := P) (ibPhase B) hm hc hi hK, mx_c1Expr_eq]

/-- **`T_*`**: `T(1 - (2π)² w T³/420)` is maximised exactly at `T_*³ = 105/(4π² w)`, keeps 3/4 of the power,
`2.65/w < T_*³ < 2.67/w`, and the variance `2 w T_*³/3` of the segment-mean frequency step in squared bins of `1/T_*`
lies in `(1.33², 1.34²)` for every `w`. -/
theorem mx_tstar {w Ts : ℝ} (hw : 0 < w) (hTs : 0 < Ts) (h : Ts ^ 3 = 105 / (4 * π ^ 2 * w)) :
    (∀ T : ℝ, 0 < T → T * (1 - residVar w T) ≤ Ts * (1 - residVar w Ts) ∧
      (T ≠ Ts → T * (1 - residVar w T) < Ts * (1 - residVar w Ts))) ∧
    1 - residVar w Ts = 3 / 4 ∧ 2.65 / w < Ts ^ 3 ∧ Ts ^ 3 < 2.67 / w ∧
    (1.33 : ℝ) ^ 2 < 2 * w * Ts ^ 3 / 3 ∧ 2 * w * Ts ^ 3 / 3 < (1.34 : ℝ) ^ 2 := by
  have hπ : 0 < π := Real.pi_pos
  have hres : ∀ T : ℝ, residVar w T = (π ^ 2 * w / 105) * T ^ 3 := by
    intro T; unfold residVar; ring
  have hA : 0 < π ^ 2 * w / 105 := by positivity
  have h' : Ts ^ 3 = 1 / (4 * (π ^ 2 * w / 105)) := by
    rw [h]; field_simp
  have hkept := mx_tstar_kept hA h'
  have hform : Ts ^ 3 = (105 / (4 * π ^ 2)) / w := by
    rw [h]; field_simp
  have hform2 : 2 * w * Ts ^ 3 / 3 = 35 / (2 * π ^ 2) := by
    rw [h]; field_simp; ring
  obtain ⟨c1, c2⟩ := mx_tstar_const
  obtain ⟨s1, s2⟩ := mx_step_const
  refine ⟨fun T hT => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres, hres]
    exact ⟨(mx_tstar_max hA hTs h' hT).1, (mx_tstar_max hA hTs h' hT).2⟩
  · rw [hres]; exact hkept
  · rw [hform]; exact div_lt_div_of_pos_right c1 hw
  · rw [hform]; exact div_lt_div_of_pos_right c2 hw
  · rw [hform2]; exact s1
  · rw [hform2]; exact s2

/-- **Segment-mean step variance 2/3** (unit span) for any process with the covariance `1 - |s - u|` of unit-span
Brownian increments. -/
theorem mx_step_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → ℝ → ℝ) (hmeas : Measurable (Function.uncurry ξ)) (hcont : ∀ ω, Continuous (ξ ω))
    (hint : Integrable (fun p : Ω × ℝ => ξ p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∫ ω, ξ ω s * ξ ω u ∂P = stepK s u) :
    ∫ ω, (∫ t in (0 : ℝ)..1, ξ ω t) ^ 2 ∂P = 2 / 3 := by
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∫ ω, ξ ω s * ξ ω u ∂P = stepK s u := hK
  obtain ⟨-, h⟩ := mx_expect_sq_int (P := P) ξ hmeas hcont hint stepK hK (fun _ => 1) continuous_const
  simp only [one_mul] at h
  rw [h]
  exact mx_stepK_int

end GwPaper.Mx

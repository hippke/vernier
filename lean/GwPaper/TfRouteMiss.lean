-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwReach.Design
import GwPaper.TaMain
import GwPaper.TdMain
import GwPaper.TcRuleT

/-!
# Tf package `TfRouteMiss` (route, `hmiss` and measurability `hm` of `design_guarantee`)

`tf_hmiss`: the miss probability of the rule template at orientation `c` (executed threshold `P.x k ≤ x k`, the MISS
threshold; second design) is at most `tfMissFun` at its offset.
`tf_hm`: `tfMissFun` is measurable in the offset. `tf_hm_shift`: `s ↦ tfMissFun .. (ruleOff A O hF s θ)` is measurable.

Proof plan of `tf_hmiss` (~90 lines). `intro θ c k hk u`; `unfold tfMissFun`; `split_ifs with hc`; else-branch:
`prob_le_one` (`(Pθ θ c)` is a probability measure). Main branch: obtain `⟨lam, hlaw, hlo⟩ := hsig k hk θ c hc u`.
Set `δ := ruleOff (A k) (O k) hF (sh k u) θ`, `Δ := (θ : Fin 3 → ℝ) - ruleT ...`. (1) `Δ = (A k) *ᵥ δ`
(`unfold ruleT ruleOff GwReach.cellRep`, `Matrix.mulVec_sub`, `Matrix.mulVec_mulVec`, `Matrix.mul_nonsing_inv _
(isUnit_iff_ne_zero.2 (hA k))`, `Matrix.one_mulVec`, `abel`; Tc's `tc_ruleT_eq` states exactly this). (2) metric:
`hgen k hk δ` gives `qform (phaseMetric ..) Δ ≤ amp k * (μ k * (sqn δ / (5/4)))` (`ring_nf` on `4 μ/5 · s = μ (s/(5/4))`).
(3) `ta_retained_cubic (G k) (sg k) (vw k) (ww k) (tm k) (hw k hk) Δ (Z k θ u) (cZ k θ u) (amp k) (μ k) (σ k)
(sqn δ / (5/4)) (hamp k) (hμ k) (hσ k) (by positivity [sqn ≥ 0: Finset.sum_nonneg, sq_nonneg]) hmet (hZ k hk θ u)`
gives `retCos2 (latMis ..) ≤ retPow ..`. (4) `lamStage ≥ 0` (`GwQ1.gOrient_nonneg`, `hL`, `sq_nonneg D`), so
`lamLo := lamStage (L k) D c * retCos2 (latMis ..) ≤ lamStage · retPow ≤ lam` (`mul_le_mul_of_nonneg_left`), and
`0 ≤ lamLo` (`ta_retCos2_mem`). (5) `exact td_miss_le_guard (Pθ θ c) _ ((hSm k _).comp measurable_prodMk_left)
(dk k) (hdk k) lam hlaw lamLo h0 hle (x k) (P.x k) (hx k) (hPx k)`.
Proof plan of `tf_hm_shift` (~10 lines): `ruleOff A O hF s θ = GwReach.cellRep hF (A⁻¹ *ᵥ (θ - O) - s)` (`rfl`);
`(tf_hm d hd x L D c amp μ σ hx hL hamp hμ hσ).comp ((GwReach.measurable_offset hF hFm (A⁻¹ *ᵥ (θ - O))))` (check the
exact form of `GwReach.measurable_offset`: it is the measurability of `u ↦ cellRep hF (θ' - u)`, as used by the first
design's `tf_hoff`).
Proof plan of `tf_hm` (~40 lines): `unfold tfMissFun; split_ifs`; constant 1 is measurable; else the map is
`(fun t => ENNReal.ofReal (ncCdf ..)) ∘ (fun δ => sqn δ / (5/4))`, the first factor `Monotone` by `td_missfun_mono`
(hence `Monotone.measurable`), the second continuous (`continuous_finset_sum`, `continuous_apply`, `.pow`, `.div_const`).
-/

open MeasureTheory Real PruneTree Matrix
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem tf_hmiss {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]
    (P : RSearch (U × N) (Fin 3 → ℝ)) (K : ℕ) (Box : Set (Fin 3 → ℝ))
    (Pθ : Box → ℝ → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ k, (A k).det ≠ 0) (O : ℕ → Fin 3 → ℝ)
    {F : Set (Fin 3 → ℝ)} (hF : GwReach.IsFundCell bccHom F) (sh : ℕ → U → Fin 3 → ℝ)
    (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (hPx : ∀ k, P.x k ≤ x k)
    {γs ιs : Type*} (G : ℕ → Finset γs) (sg : ℕ → γs → Finset ιs) (vw : ℕ → γs → ℝ)
    (ww : ℕ → γs → ιs → ℝ) (hw : ∀ k ≤ K, IsWeights (G k) (sg k) (vw k) (ww k)) (tm : ℕ → γs → ιs → ℝ)
    (L amp μ σ : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k) (hamp : ∀ k, 0 ≤ amp k) (hμ : ∀ k, 0 ≤ μ k)
    (hσ : ∀ k, 0 ≤ σ k) (D : ℝ)
    (hgen : ∀ k ≤ K, ∀ y, qform (phaseMetric (G k) (sg k) (vw k) (ww k) (tm k)) ((A k).mulVec y) ≤
      amp k * (4 * μ k / 5 * sqn y))
    (Z : ℕ → Box → U → γs → ιs → ℝ) (cZ : ℕ → Box → U → γs → ℝ)
    (hZ : ∀ k ≤ K, ∀ θ u, msPhase (G k) (sg k) (vw k) (ww k) (Z k θ u) (cZ k θ u) ≤ amp k * σ k ^ 2)
    (hsig : ∀ k ≤ K, ∀ (θ : Box) (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 → ∀ u, ∃ lam : ℝ≥0,
      (Pθ θ c).map (fun n => P.S k (ruleT (A k) (O k) hF (sh k u) θ) (u, n)) = ncxD (dk k) lam ∧
      lamStage (L k) D c * retPow (G k) (sg k) (vw k) (ww k) (fun g i => 2 * π *
        cubicPhase ((θ : Fin 3 → ℝ) - ruleT (A k) (O k) hF (sh k u) θ) (tm k g i) + Z k θ u g i) ≤ lam)
    (hSm : ∀ k v, Measurable (P.S k v)) :
    ∀ (θ : Box) (c : ℝ) k, k ≤ K → ∀ u,
      Pθ θ c {n | P.S k (ruleT (A k) (O k) hF (sh k u) θ) (u, n) < P.x k} ≤
        tfMissFun (dk k) (x k) (L k) D c (amp k) (μ k) (σ k) (ruleOff (A k) (O k) hF (sh k u) θ) := by
  intro θ c k hk u
  unfold tfMissFun
  split_ifs with hc
  swap
  · exact prob_le_one
  obtain ⟨lam, hlaw, hlo⟩ := hsig k hk θ c hc u
  set δ := ruleOff (A k) (O k) hF (sh k u) θ with hδ
  have hΔ : (θ : Fin 3 → ℝ) - ruleT (A k) (O k) hF (sh k u) θ = (A k) *ᵥ δ := by
    have h := tc_ruleT_eq (A k) (hA k) (O k) hF (sh k u) (θ : Fin 3 → ℝ)
    have h2 : ruleT (A k) (O k) hF (sh k u) θ =
        (O k) + (A k) *ᵥ (bccHom (GwReach.cellIdx hF ((A k)⁻¹ *ᵥ ((θ : Fin 3 → ℝ) - O k) - sh k u)) + sh k u) := rfl
    rw [h2, h]
    simp only [hδ, ruleOff]
    abel
  have hsq : 0 ≤ sqn δ / (5 / 4) := by
    unfold sqn
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hmet : qform (phaseMetric (G k) (sg k) (vw k) (ww k) (tm k))
      ((θ : Fin 3 → ℝ) - ruleT (A k) (O k) hF (sh k u) θ) ≤ amp k * (μ k * (sqn δ / (5 / 4))) := by
    rw [hΔ]
    have := hgen k hk δ
    calc _ ≤ _ := this
      _ = _ := by ring
  have hret := ta_retained_cubic (G k) (sg k) (vw k) (ww k) (tm k) (hw k hk)
    ((θ : Fin 3 → ℝ) - ruleT (A k) (O k) hF (sh k u) θ) (Z k θ u) (cZ k θ u) (amp k) (μ k) (σ k)
    (sqn δ / (5 / 4)) (hamp k) (hμ k) (hσ k) hsq hmet (hZ k hk θ u)
  have hlamst : 0 ≤ lamStage (L k) D c := by
    unfold lamStage
    have := GwQ1.gOrient_nonneg c
    have := hL k
    positivity
  have hmem := ta_retCos2_mem (latMis (amp k) (μ k) (σ k) (sqn δ / (5 / 4)))
  have h0 : 0 ≤ lamStage (L k) D c * retCos2 (latMis (amp k) (μ k) (σ k) (sqn δ / (5 / 4))) :=
    mul_nonneg hlamst hmem.1
  have hle : lamStage (L k) D c * retCos2 (latMis (amp k) (μ k) (σ k) (sqn δ / (5 / 4))) ≤ lam :=
    le_trans (mul_le_mul_of_nonneg_left hret hlamst) hlo
  exact td_miss_le_guard (Pθ θ c) _ ((hSm k _).comp measurable_prodMk_left)
    (dk k) (hdk k) lam hlaw _ h0 hle (x k) (P.x k) (hx k) (hPx k)

theorem tf_hm (d : ℕ) (hd : 1 ≤ d) (x L D c amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hamp : 0 ≤ amp)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) : Measurable (tfMissFun d x L D c amp μ σ) := by
  by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
  · have hmono := td_missfun_mono d hd x L D c amp μ σ hx hL hamp hμ hσ
    have hcont : Continuous fun δ : Fin 3 → ℝ => sqn δ / (5 / 4) := by
      unfold sqn
      fun_prop
    have : tfMissFun d x L D c amp μ σ =
        (fun t => ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ t)) x)) ∘
          (fun δ : Fin 3 → ℝ => sqn δ / (5 / 4)) := by
      funext δ
      simp [tfMissFun, hc]
    rw [this]
    exact hmono.measurable.comp hcont.measurable
  · have : tfMissFun d x L D c amp μ σ = fun _ => 1 := by
      funext δ
      simp [tfMissFun, hc]
    rw [this]
    exact measurable_const

theorem tf_hm_shift (A : Matrix (Fin 3) (Fin 3) ℝ) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F) (θ : Fin 3 → ℝ)
    (d : ℕ) (hd : 1 ≤ d) (x L D c amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hamp : 0 ≤ amp)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) : Measurable (fun s => tfMissFun d x L D c amp μ σ (ruleOff A O hF s θ)) := by
  have h := tf_hm d hd x L D c amp μ σ hx hL hamp hμ hσ
  exact h.comp (GwReach.measurable_offset hF hFm (A⁻¹ *ᵥ (θ - O)))

end GwPaper.Ct

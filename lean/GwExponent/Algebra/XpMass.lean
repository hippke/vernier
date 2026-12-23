-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpScalar
import GwExponent.Algebra.XpGate

/-!
# Part Xp: footprint mass from a pair-response moment bound (package `XpMass`)

Source: `TREESHARED.md` sect. 4 footprint corollary (counting via Lemma P4) and `CROSSCORR.md` sect. 3 Lemma STIL
(`K_rel` count). Deviation (asked for by the brief): the counting input is the paper's pair-response moment bound
`∫ (response g (s l))^m dμ ≤ F` for every gate `g`, applied to rank-one gates `v vᵀ` (response `⟪v, s⟫²`), instead
of the 8-tensor frame bound (F). For the GW family `m = 6` (`exponent_twelve_gw_footprint`).

* `xp_footSet_measurable`: `xpFootSet T s cap σ` is measurable for measurable `s`
  (finite union over `k` of `{l | σ < ⟪u k, s l⟫²}` or `∅`; `measurableSet_lt`, `Measurable.inner`, `Set.setOf_exists`,
  `MeasurableSet.iUnion`).
* `xp_footSet_measure_le`: `μ(footSet) ≤ Rc F / σ^(m+1)` when `⟪u k, s l⟫² ≤ cap k` for all `k, l` and
  `∑ cap ≤ Rc`.
  Plan: `footSet ⊆ ⋃_{k : σ < cap k} {l | σ < ⟪u k, s l⟫²}`; `measure_biUnion_finset_le`. For each `k`:
  `xp_rankOne_gate (T.u k)` (unit: `T.orth.1 k`) gives `g` with `response g (s l) = ⟪u k, s l⟫²`; Markov
  (`mul_meas_ge_le_lintegral₀` or `meas_ge_le_lintegral_div`) on `ofReal (response^m)` at level `σ^m`:
  `μ{σ < E} ≤ μ{σ^m ≤ E^m} ≤ F/σ^m` (`pow_le_pow_left₀`). Number of terms: caps are `≥ 0` (`μ` is a probability
  measure, so some `l` exists: `nonempty_of_isProbabilityMeasure`-style, `sq_nonneg`), `xp_card_cap_le`:
  `#{k | σ < cap k} ≤ Rc/σ`. Multiply: `(Rc/σ)(F/σ^m) = Rc F/σ^(m+1)` (`pow_succ`, `field_simp`); ENNReal
  bookkeeping with `ENNReal.ofReal_mul`, `ENNReal.ofReal_div_of_pos`, `Finset.sum_const`, `nsmul_eq_mul`.
  If `K` is empty the footprint set is empty.
* `xp_mass_eq`: `Rc F / s*^(m+1) = xpMass Rc F ε H L m` (no hypotheses: `(a/b)⁻¹ = b/a` holds in any field with
  Lean's `x/0 = 0`). Plan: `unfold xpMass xpSStar; rw [div_eq_mul_inv, ← inv_pow, inv_div]; ring`.
-/

open MeasureTheory

namespace GwExponent.Algebra

open GwExponent

/-- The footprint set is the finite union over directions with `σ < cap k` of the one-direction sets. -/
private lemma xp_footSet_eq {d : ℕ} {Λ : Type*} (T : XpPowerTest d) (s : Λ → Sp d)
    (cap : T.K → ℝ) (σ : ℝ) :
    xpFootSet T s cap σ =
      ⋃ k ∈ (Finset.univ.filter fun k => σ < cap k), {l | σ < inner ℝ (T.u k) (s l) ^ 2} := by
  ext l
  simp [xpFootSet]

theorem xp_footSet_measurable {d : ℕ} {Λ : Type*} [MeasurableSpace Λ] (T : XpPowerTest d)
    (s : Λ → Sp d) (hs : Measurable s) (cap : T.K → ℝ) (σ : ℝ) :
    MeasurableSet (xpFootSet T s cap σ) := by
  rw [xp_footSet_eq]
  refine Finset.measurableSet_biUnion _ fun k _ => ?_
  exact measurableSet_lt measurable_const
    (((measurable_const.inner hs)).pow_const 2)

theorem xp_footSet_measure_le {d : ℕ} {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (T : XpPowerTest d) (s : Λ → Sp d) (hs : Measurable s)
    (cap : T.K → ℝ) (hcap : ∀ k l, inner ℝ (T.u k) (s l) ^ 2 ≤ cap k) {Rc F σ : ℝ}
    (hRc : ∑ k, cap k ≤ Rc) (hF : 0 ≤ F) (hσ : 0 < σ) (m : ℕ)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F) :
    μ (xpFootSet T s cap σ) ≤ ENNReal.ofReal (Rc * F / σ ^ (m + 1)) := by
  classical
  have : Nonempty Λ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨l0⟩ := ‹Nonempty Λ›
  have hcap0 : ∀ k, 0 ≤ cap k := fun k => (sq_nonneg _).trans (hcap k l0)
  set A : Finset T.K := Finset.univ.filter fun k => σ < cap k with hA
  -- one direction
  have hone : ∀ k, μ {l | σ < inner ℝ (T.u k) (s l) ^ 2} ≤ ENNReal.ofReal (F / σ ^ m) := by
    intro k
    obtain ⟨g, hg⟩ := xp_rankOne_gate (T.u k) (T.orth.1 k)
    have hσm : 0 < σ ^ m := pow_pos hσ m
    have hmeas : Measurable fun l => ENNReal.ofReal (response g (s l) ^ m) := by
      have : Measurable fun l => response g (s l) := by
        simp_rw [hg]
        exact (measurable_const.inner hs).pow_const 2
      exact ENNReal.measurable_ofReal.comp (this.pow_const m)
    have hsub : {l | σ < inner ℝ (T.u k) (s l) ^ 2} ⊆
        {l | ENNReal.ofReal (σ ^ m) ≤ ENNReal.ofReal (response g (s l) ^ m)} := by
      intro l hl
      simp only [Set.mem_ofPred_eq] at hl ⊢
      rw [hg]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hσ.le hl.le m)
    calc μ {l | σ < inner ℝ (T.u k) (s l) ^ 2}
        ≤ μ {l | ENNReal.ofReal (σ ^ m) ≤ ENNReal.ofReal (response g (s l) ^ m)} := measure_mono hsub
      _ ≤ (∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ) / ENNReal.ofReal (σ ^ m) := by
          apply meas_ge_le_lintegral_div hmeas.aemeasurable
          · simpa using hσm
          · exact ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal F / ENNReal.ofReal (σ ^ m) :=
          ENNReal.div_le_div_right (hmom g) _
      _ = ENNReal.ofReal (F / σ ^ m) := (ENNReal.ofReal_div_of_pos hσm).symm
  have hcard : (A.card : ℝ) ≤ Rc / σ :=
    (xp_card_cap_le cap hcap0 hσ).trans (div_le_div_of_nonneg_right hRc hσ.le)
  calc μ (xpFootSet T s cap σ)
      ≤ ∑ k ∈ A, μ {l | σ < inner ℝ (T.u k) (s l) ^ 2} := by
        rw [xp_footSet_eq]; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ A, ENNReal.ofReal (F / σ ^ m) := Finset.sum_le_sum fun k _ => hone k
    _ = (A.card : ENNReal) * ENNReal.ofReal (F / σ ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (A.card * (F / σ ^ m)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Rc * F / σ ^ (m + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hF' : 0 ≤ F / σ ^ m := div_nonneg hF (pow_pos hσ m).le
        calc (A.card : ℝ) * (F / σ ^ m) ≤ Rc / σ * (F / σ ^ m) :=
              mul_le_mul_of_nonneg_right hcard hF'
          _ = Rc * F / σ ^ (m + 1) := by
              field_simp
              ring

theorem xp_mass_eq (Rc F ε H L : ℝ) (m : ℕ) :
    Rc * F / xpSStar ε H L ^ (m + 1) = xpMass Rc F ε H L m := by
  unfold xpMass xpSStar
  rw [div_eq_mul_inv, ← inv_pow, inv_div]

end GwExponent.Algebra

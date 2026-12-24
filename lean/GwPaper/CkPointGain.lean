-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkLocal
import GwPaper.CkFieldGain
import GwPaper.CkModelGain
import GwPaper.CkAbel
import GwPaper.CiPointProb
import GwPaper.IdQtailMono

/-!
# CkPointGain: power for one source at `θ₀ ∈ ckKin` with amplitude `A`: `≥ B(|A|²)` (U6 Theorem R' per source)

## Plan
1. `ca_shift hX θ₀` gives the M_IQ field `X' = fun θ => X (θ + θ₀)` (`X' 0 = X θ₀` by `zero_add`).
2. Events: `E₁ = {x ≤ |X θ₀ + A|²}`, `E₂ = {|X θ₀ + A|² < x ∧ x ≤ 2F at the step}` (disjoint, measurable:
   `ck_V_measurable`-type facts for `X'`, `ck_stepRule_measurable`); `ck_reject` gives `supTest = 1` on `E₁ ∪ E₂`, so
   `∫⁻ supTest ≥ P E₁ + P E₂` (`lintegral_indicator_one`, `measure_union`).
3. `P E₁ ≥ ofReal (Q(x; |A|²))` (`ci_point_prob`); `P E₂ ≥ ofReal (Σ_a w_a (Q(t_a) - Q(t_{a+1})))` (`ck_field_gain hX'`,
   `ck_model_gain`).
4. `ckB |A|² ≤ Q_121 + Σ w_a (Q_a - Q_{a+1})` by `ck_abel` (`Q` non-increasing in `t`: `GwPaper.Ik.id_Qtail_antitoneOn`,
   `ck_T_mono`, `ck_T_nonneg`; `ckT 121 = xThr`), `ENNReal.ofReal_add`.
Expected 100-180 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma ckpg_twoF_cont : Continuous (twoF : V4 → ℝ) := by
  unfold twoF; fun_prop

private lemma ckpg_twoF_nonneg (A : V4) : 0 ≤ twoF A :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma ckpg_blk_cont (k : Fin 5) : Continuous (fun η : ckNoise → ℝ => ckBlk η k) := by
  unfold ckBlk; fun_prop

private lemma ckpg_V_blk4 (Y : Θ → Ω → V4) (s : Fin 3 → ℝ) (ω : Ω) : ckBlk (ckV Y s ω) 4 = ckXt Y s ω := by
  funext c; simp [ckBlk, ckV]

private lemma ckpg_V_jblk (Y : Θ → Ω → V4) (s : Fin 3 → ℝ) (ω : Ω) : ckJblk (ckV Y s ω) = ckJ Y ω := by
  funext a c
  fin_cases a <;> rfl

private lemma ckpg_unitDir_meas : Measurable (unitDir : V4 → V4) := by
  unfold unitDir twoF
  fun_prop

private lemma ckpg_Tcast_mono {a : ℕ} (ha : a ≤ 120) : ((ckT a : ℚ) : ℝ) ≤ ((ckT (a + 1) : ℚ) : ℝ) :=
  by exact_mod_cast ck_T_mono ha

/-- The step selected by the rule at the shifted field. -/
private def ckpgSig (X : Θ → Ω → V4) (θ₀ : Θ) (A : V4) (ω : Ω) : Fin 3 → ℝ :=
  ckStepRule (X θ₀ ω + A) (ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω))

private lemma ckpg_rule_meas {d : Ω → V4} {g : Ω → Fin 3 → ℝ} (hd : Measurable d) (hg : Measurable g) :
    Measurable (fun ω => ckStepRule (d ω) (g ω)) := by
  have h : Measurable ((fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2) ∘ fun ω => (d ω, g ω)) :=
    Measurable.comp (g := fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2) ck_stepRule_measurable (hd.prodMk hg)
  exact h

theorem ck_point_gain (hX : IsMIQField P X) {θ₀ : Θ} (h0 : θ₀ ∈ ckKin) (A : V4) :
    ENNReal.ofReal (ckB (twoF A)) ≤ ∫⁻ ω, ENNReal.ofReal (supTest xThr (obs1 X θ₀ A ω)) ∂P := by
  classical
  have hP := hX.isProb
  have hX' := ca_shift hX θ₀
  have hxthr : (0 : ℝ) ≤ xThr := by norm_num [xThr]
  -- measurability of the data
  have hd : Measurable (fun ω => X θ₀ ω + A) := (hX.meas θ₀).add_const A
  have hVm : Measurable (ckV (fun θ => X (θ + θ₀)) 0) := ck_V_measurable hX' 0
  have hJ : Measurable (fun ω => ckJ (fun θ => X (θ + θ₀)) ω) := by
    have : (fun ω => ckJ (fun θ => X (θ + θ₀)) ω) = fun ω => ckJblk (ckV (fun θ => X (θ + θ₀)) 0 ω) :=
      funext fun ω => (ckpg_V_jblk _ 0 ω).symm
    rw [this]
    have hc : Continuous (fun η : ckNoise → ℝ => ckJblk η) := by unfold ckJblk ckBlk; fun_prop
    exact hc.measurable.comp hVm
  have hg : Measurable (fun ω => ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω)) := by
    unfold ckG
    refine measurable_pi_iff.2 fun a => ?_
    refine Finset.measurable_sum _ fun c _ => ?_
    refine Measurable.mul ?_ ?_
    · exact (measurable_pi_apply c).comp (ckpg_unitDir_meas.comp hd)
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp hJ)
  have hσ : Measurable (ckpgSig X θ₀ A) :=
    ckpg_rule_meas hd hg
  have hRc : (Set.range (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2)).Countable := ck_stepRule_countable
  have hσR : ∀ ω, ckpgSig X θ₀ A ω ∈ Set.range (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2) :=
    fun ω => ⟨(X θ₀ ω + A, ckG (X θ₀ ω + A) (ckJ (fun θ => X (θ + θ₀)) ω)), rfl⟩
  -- the events
  set E₁ : Set Ω := {ω | xThr ≤ twoF (X θ₀ ω + A)} with hE₁
  set E₂ : Set Ω := {ω | twoF (X θ₀ ω + A) < xThr ∧
    xThr ≤ twoF (ckXt (fun θ => X (θ + θ₀)) (ckpgSig X θ₀ A ω) ω + (Rcov (ckGm (ckpgSig X θ₀ A ω))).mulVec A)} with hE₂
  have hE₁m : MeasurableSet E₁ :=
    measurableSet_le measurable_const (ckpg_twoF_cont.measurable.comp hd)
  have hE₂m : MeasurableSet E₂ := by
    have hXt : ∀ s, Measurable (fun ω => ckXt (fun θ => X (θ + θ₀)) s ω) := by
      intro s
      have : (fun ω => ckXt (fun θ => X (θ + θ₀)) s ω) = fun ω => ckBlk (ckV (fun θ => X (θ + θ₀)) s ω) 4 :=
        funext fun ω => (ckpg_V_blk4 _ s ω).symm
      rw [this]
      exact (ckpg_blk_cont 4).measurable.comp (ck_V_measurable hX' s)
    have hF : ∀ s : Fin 3 → ℝ, MeasurableSet {ω | xThr ≤ twoF (ckXt (fun θ => X (θ + θ₀)) s ω +
        (Rcov (ckGm s)).mulVec A)} := fun s =>
      measurableSet_le measurable_const (ckpg_twoF_cont.measurable.comp ((hXt s).add_const _))
    have heq : E₂ = {ω | twoF (X θ₀ ω + A) < xThr} ∩
        ⋃ s ∈ Set.range (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2),
          (ckpgSig X θ₀ A ⁻¹' {s} ∩ {ω | xThr ≤ twoF (ckXt (fun θ => X (θ + θ₀)) s ω +
            (Rcov (ckGm s)).mulVec A)}) := by
      ext ω
      simp only [hE₂, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, ckpgSig X θ₀ A ω, hσR ω, rfl, h2⟩
      · rintro ⟨h1, s, -, hs, h2⟩
        rw [hs] at *
        exact ⟨h1, by simpa [hs] using h2⟩
    rw [heq]
    refine (measurableSet_lt (ckpg_twoF_cont.measurable.comp hd) measurable_const).inter ?_
    exact MeasurableSet.biUnion hRc fun s _ => (hσ (measurableSet_singleton s)).inter (hF s)
  have hdisj : Disjoint E₁ E₂ := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact absurd h1 (not_le.2 h2.1)
  -- rejection on the union
  have hrej : ∀ ω ∈ E₁ ∪ E₂, ENNReal.ofReal (supTest xThr (obs1 X θ₀ A ω)) = 1 := by
    intro ω hω
    rw [ck_reject hX h0 A ω ?_, ENNReal.ofReal_one]
    rcases hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hlow : P E₁ + P E₂ ≤ ∫⁻ ω, ENNReal.ofReal (supTest xThr (obs1 X θ₀ A ω)) ∂P := by
    have hU : P (E₁ ∪ E₂) = P E₁ + P E₂ := measure_union hdisj hE₂m
    rw [← hU, ← lintegral_indicator_one (hE₁m.union hE₂m)]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ E₁ ∪ E₂
    · rw [Set.indicator_of_mem hω, hrej ω hω]; rfl
    · rw [Set.indicator_of_notMem hω]; simp
  -- bounds of the two events
  have hQ1 : ENNReal.ofReal (GwQ1.Qtail xThr (twoF A)) ≤ P E₁ := ci_point_prob hX hxthr θ₀ A
  have hQ2 : ENNReal.ofReal (∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) *
        (GwQ1.Qtail (ckT a) (twoF A) - GwQ1.Qtail (ckT (a + 1)) (twoF A))) ≤ P E₂ := by
    refine (ck_model_gain A).trans ?_
    have hfg := ck_field_gain hX' A
    simp only [zero_add] at hfg
    exact hfg.trans (le_of_eq rfl)
  -- Abel summation
  have hnn := ckpg_twoF_nonneg A
  have hQa : ∀ a < 121, GwQ1.Qtail (ckT (a + 1)) (twoF A) ≤ GwQ1.Qtail (ckT a) (twoF A) := by
    intro a ha
    exact GwPaper.Ik.id_Qtail_antitoneOn hnn (show ((ckT a : ℚ) : ℝ) ∈ Set.Ici 0 from by
        simpa using (by exact_mod_cast ck_T_nonneg a : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ)))
      (show ((ckT (a + 1) : ℚ) : ℝ) ∈ Set.Ici 0 from by
        simpa using (by exact_mod_cast ck_T_nonneg (a + 1) : (0 : ℝ) ≤ ((ckT (a + 1) : ℚ) : ℝ)))
      (ckpg_Tcast_mono (by omega))
  have hab := ck_abel (fun a => GwQ1.Qtail (ckT a) (twoF A)) hQa
  have h121 : ((ckT 121 : ℚ) : ℝ) = xThr := by norm_num [ckT, xThr]
  have hB : ckB (twoF A) ≤ GwQ1.Qtail xThr (twoF A) + ∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) *
        (GwQ1.Qtail (ckT a) (twoF A) - GwQ1.Qtail (ckT (a + 1)) (twoF A)) := by
    unfold ckB
    simpa [h121] using hab
  calc ENNReal.ofReal (ckB (twoF A))
      ≤ ENNReal.ofReal (GwQ1.Qtail xThr (twoF A) + ∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) *
        (GwQ1.Qtail (ckT a) (twoF A) - GwQ1.Qtail (ckT (a + 1)) (twoF A))) := ENNReal.ofReal_le_ofReal hB
    _ ≤ _ := ENNReal.ofReal_add_le
    _ ≤ P E₁ + P E₂ := add_le_add hQ1 hQ2
    _ ≤ _ := hlow

end GwPaper.Cr

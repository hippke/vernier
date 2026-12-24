-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceSet
import GwPaper.CgFieldBasic

/-!
# CgSupStat: the supremum event is measurable and implies `max_K 2F ≥ u`

* `cg_event_measurable`: `{ω | ofReal u ≤ supStat (obs0 X ω)}` is measurable (countable supremum over `KboxQ`).
* `cg_event_sup`: for `u > 0`, on this event some `θ ∈ K` has `2F(θ) ≥ u` (design notes step 4; only `KboxQ ⊆ Kbox` and
  compactness are needed, NOT density of the rational points).

## Proof plan
* `cg_event_measurable`: `KboxQ` is countable: `KboxQ ⊆ Set.range (fun q : Fin 3 → ℚ => fun i => (q i : ℝ))`
  (`choose` the rational preimages coordinatewise), `Set.countable_range` (`Fin 3 → ℚ` is countable: `inferInstance`),
  `Set.Countable.mono`. Then `Measurable.biSup` (`measurable_biSup`) over the countable set of the maps
  `ω ↦ ofReal (obs0 X ω θ)`, each measurable (`obs0` at fixed `θ` is `twoF (X θ ω)` or `0`: `Set.indicator_apply`, `split_ifs`;
  `twoF` continuous ∘ `hmeas θ`); finally `measurableSet_le measurable_const _`.
* `cg_event_sup`: by contradiction: `∀ θ ∈ K, cgField X ω θ < u`. `cgField X ω` is continuous (`cg_field_contDiff`), so it
  attains its max `M` on the compact nonempty `K` (`cg_kbox_compact.exists_isMaxOn cg_kbox_nonempty`), `M < u`. Every term of the
  supremum is `ofReal (cgField X ω θ) ≤ ofReal M` (`KboxQ ⊆ Kbox`, `obs0` = value on `K`), so `supStat ≤ ofReal M < ofReal u`
  (`iSup₂_le`, `ENNReal.ofReal_lt_ofReal_iff` with `0 < u`), contradiction.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

theorem cg_event_measurable (hmeas : ∀ θ, Measurable (X θ)) (u : ℝ) :
    MeasurableSet {ω | ENNReal.ofReal u ≤ supStat (obs0 X ω)} := by
  have hcount : KboxQ.Countable := by
    apply (Set.countable_range (fun q : Fin 3 → ℚ => fun i => ((q i : ℚ) : ℝ))).mono
    intro θ hθ
    choose q hq using fun i => Set.mem_range.mp (hθ.2 i)
    exact ⟨q, funext fun i => hq i⟩
  have htw : Measurable (fun y : V4 => twoF y) := by
    unfold twoF
    fun_prop
  have hobs : ∀ θ : Θ, Measurable (fun ω => ENNReal.ofReal (obs0 X ω θ)) := by
    intro θ
    apply ENNReal.measurable_ofReal.comp
    unfold obs0
    by_cases hθ : θ ∈ Kbox
    · simp only [Set.indicator_of_mem hθ]
      exact htw.comp (hmeas θ)
    · simp only [Set.indicator_of_notMem hθ]
      exact measurable_const
  have hsup : Measurable (fun ω => supStat (obs0 X ω)) := by
    unfold supStat
    exact Measurable.biSup KboxQ hcount (fun θ _ => hobs θ)
  exact measurableSet_le measurable_const hsup

theorem cg_event_sup (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω)) {u : ℝ} (hu : 0 < u) {ω : Ω}
    (hω : ENNReal.ofReal u ≤ supStat (obs0 X ω)) : ∃ θ ∈ Kbox, u ≤ cgField X ω θ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨θ₀, hθ₀, hmax⟩ :=
    cg_kbox_compact.exists_isMaxOn cg_kbox_nonempty (cg_field_contDiff (hsmooth ω)).continuous.continuousOn
  have hle : supStat (obs0 X ω) ≤ ENNReal.ofReal (cgField X ω θ₀) := by
    unfold supStat
    apply iSup₂_le
    intro θ hθ
    apply ENNReal.ofReal_le_ofReal
    have hK : θ ∈ Kbox := hθ.1
    have e : obs0 X ω θ = cgField X ω θ := by
      simp only [obs0, cgField, Set.indicator_of_mem hK]
    rw [e]
    exact isMaxOn_iff.mp hmax θ hK
  have h2 := hω.trans hle
  rw [ENNReal.ofReal_le_ofReal_iff'] at h2
  have hlt := hcon θ₀ hθ₀
  rcases h2 with h | h
  · linarith
  · linarith

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxChernoff
import GwPaper.MxRatePos

/-!
# MxDetect — detection along the true track: exponentially small below, exponentially sure above (target 4)

**Statements.** Fix a per-segment level `v` and a mean non-centrality `ν ≥ 0`. Let the true track's segment
statistics `Y_0..Y_{M-1}` be independent non-central `χ²₄(ν_g)` (`GwQ1.ncx2`), e.g. `2F` under a signal (paper).
* If `4 + ν < v`: there is `c > 0` (depending only on `v, ν`) such that for EVERY `M` and every such model with
  `Σ ν_g ≤ M ν`: `P(Σ Y_g ≥ M v) ≤ exp(-c M)`.
* If `v < 4 + ν`: there is `c > 0` such that for every `M` and model with `Σ ν_g ≥ M ν`:
  `P(Σ Y_g ≥ M v) ≥ 1 - exp(-c M)`.
The detection boundary `ν = v - 4` does not depend on the number of segments `M = L/T`.

**Proof plan.**
* Vanishing: `c := sigRate v ν θ` with `θ` from `mx_sigRate_pos_upper`; apply `mx_chernoff_upper` (`ν0 = ν`),
  `-(M) * c = -c * M` (`ring_nf`).
* Tends to one: `θ, c` from `mx_sigRate_pos_lower`; `{M v ≤ Σ}ᶜ ⊆ {Σ ≤ M v}`; measurability of the set
  (`measurableSet_le`, `Finset.measurable_sum`); `prob_compl_eq_one_sub` / `measureReal_compl`, then
  `mx_chernoff_lower` and `linarith`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **Below the boundary the true track is missed (exponentially).** -/
theorem mx_detect_vanishes {v ν : ℝ} (hν : 0 ≤ ν) (h : 4 + ν < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : ℕ) (Y : Fin M → Ω → ℝ) (νs : Fin M → ℝ≥0), (∀ g, Measurable (Y g)) → iIndepFun Y P →
      (∀ g, P.map (Y g) = GwQ1.ncx2 (νs g)) → (∑ g, (νs g : ℝ)) ≤ M * ν →
      P.real {ω | (M : ℝ) * v ≤ ∑ g, Y g ω} ≤ Real.exp (-c * M) := by
  obtain ⟨hθpos, hθlt, hc⟩ := mx_sigRate_pos_upper hν h
  refine ⟨sigRate v ν ((v - 4 - ν) / (4 * v)), hc, ?_⟩
  intro Ω _ P _ M Y νs hmeas hind hlaw hν'
  have hb := mx_chernoff_upper (P := P) Y hmeas hind νs hlaw hν' hθpos.le hθlt v
  have he : -(M : ℝ) * sigRate v ν ((v - 4 - ν) / (4 * v)) =
      -sigRate v ν ((v - 4 - ν) / (4 * v)) * M := by ring
  rw [he] at hb
  exact hb

/-- **Above the boundary the true track is detected (exponentially surely).** -/
theorem mx_detect_tends_one {v ν : ℝ} (hν : 0 ≤ ν) (h : v < 4 + ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : ℕ) (Y : Fin M → Ω → ℝ) (νs : Fin M → ℝ≥0), (∀ g, Measurable (Y g)) → iIndepFun Y P →
      (∀ g, P.map (Y g) = GwQ1.ncx2 (νs g)) → (M : ℝ) * ν ≤ ∑ g, (νs g : ℝ) →
      1 - Real.exp (-c * M) ≤ P.real {ω | (M : ℝ) * v ≤ ∑ g, Y g ω} := by
  obtain ⟨θ, hθ, hc⟩ := mx_sigRate_pos_lower hν h
  refine ⟨sigRate v ν θ, hc, ?_⟩
  intro Ω _ P _ M Y νs hmeas hind hlaw hνM
  set S : Set Ω := {ω | (M : ℝ) * v ≤ ∑ g, Y g ω} with hS
  have hSm : MeasurableSet S := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum Finset.univ (fun g _ => hmeas g)
  have hsub : Sᶜ ⊆ {ω | ∑ g, Y g ω ≤ (M : ℝ) * v} := by
    intro ω hω
    simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact le_of_lt hω
  have hb := mx_chernoff_lower (P := P) Y hmeas hind νs hlaw hνM hθ.le v
  have h1 : P.real Sᶜ ≤ Real.exp (-(M : ℝ) * sigRate v ν θ) :=
    (measureReal_mono hsub).trans hb
  have h2 : P.real Sᶜ = 1 - P.real S := by
    rw [measureReal_compl hSm, probReal_univ]
  have he : -(M : ℝ) * sigRate v ν θ = -sigRate v ν θ * M := by ring
  rw [he] at h1
  linarith

end GwPaper.Mx

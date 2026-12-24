-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxRecursion
import GwPaper.MxSubTracks
import GwPaper.MxTrackIndep
import GwPaper.MxMaxMean
import GwPaper.MxChebyshev

/-!
# MxAnyThreshold — the max-plus null statistic grows at least linearly, for ANY threshold (target 4, strong form)

**Statements.** Null model: `X g j` measurable, law `χ²₄`, segment vectors independent across `g = 0..N`, and two
ADJACENT cells `c, c' = c + 1` independent within each segment. For `δ ≥ 1` and `ε > 0`:
* `P(max_j V_N(j) ≥ (N+1)(maxMeanLB - ε)) ≥ 1 - 96/((N+1) ε²)`  (`maxMeanLB ≈ 4.264 > 4`);
* hence every threshold `τ` with false-alarm probability `P(max_j V_N(j) ≥ τ) ≤ α` satisfies
  `τ > (N+1)(maxMeanLB - ε)` as soon as `(N+1) ε² (1 - α) > 96`.
So the per-segment null level of a tracked stage exceeds 4 by a fixed amount however the threshold is set
(union bound or calibration on noise): this is why tracked depth saturates, independently of the union bound.

**Proof plan.**
* `S g ω := max (X g c ω) (X g c' ω)` for `g : Fin (N+1)`: independent (`mx_max_indep`), measurable
  (`Measurable.max`), `MemLp 2` and `E S² ≤ 96` (`mx_max_second_le`), `E S ≥ maxMeanLB` (`mx_max_mean_lb`
  with `hcell g`, `hlaw g c`, `hlaw g c'`).
* `mx_sum_lower_tail` (`M = N+1`, `m = maxMeanLB`, `s2 = 96`) bounds `P(Σ S ≤ (N+1)(m - ε))`.
* For each `ω`, `mx_two_cell_track` gives a track with `trackSum = Σ_{g ∈ range (N+1)} S g ω`
  (`Fin.sum_univ_eq_sum_range` to match `Σ_{g : Fin (N+1)}`), and `mx_trackSum_le_maxplusV` gives a cell `j`
  with `trackSum ≤ V_N(j)`. So `{Σ S > (N+1)(m-ε)} ⊆ event`; `prob_compl_eq_one_sub`/`measureReal_compl`,
  `measureReal_mono`, `not_le`.
* `mx_threshold_lower`: by contradiction (`not_lt`): if `τ ≤ (N+1)(m - ε)` the event at level `(N+1)(m-ε)` is
  contained in the event at `τ`, so `α ≥ 1 - 96/((N+1)ε²)`, contradicting `hN` (`div_lt_iff₀`, `linarith`).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Linear growth of the max-plus null statistic** (two-cell sub-tracks + Chebyshev). -/
theorem mx_null_level_lower {n δ N : ℕ} (hδ : 1 ≤ δ) (X : ℕ → Fin n → Ω → ℝ)
    (hmeas : ∀ g j, Measurable (X g j))
    (hlaw : ∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P)
    (c c' : Fin n) (hcc : (c' : ℤ) = (c : ℤ) + 1)
    (hcell : ∀ g : Fin (N + 1), IndepFun (X g c) (X g c') P) {ε : ℝ} (hε : 0 < ε) :
    1 - 96 / (((N : ℝ) + 1) * ε ^ 2) ≤
      P.real {ω | ∃ j, ((N : ℝ) + 1) * (maxMeanLB - ε) ≤ maxplusV (fun g j => X g j ω) δ N j} := by
  classical
  set S : Fin (N + 1) → Ω → ℝ := fun g ω => max (X g c ω) (X g c' ω) with hS
  have hSm : ∀ g, Measurable (S g) := fun g => (hmeas g c).max (hmeas g c')
  have hSind : iIndepFun S P := mx_max_indep X hind c c'
  have hmom : ∀ g : Fin (N + 1), MemLp (S g) 2 P ∧ ∫ ω, (S g ω) ^ 2 ∂P ≤ 96 := fun g =>
    mx_max_second_le (hmeas g c) (hmeas g c') (hlaw g c) (hlaw g c')
  have hmean : ∀ g : Fin (N + 1), maxMeanLB ≤ ∫ ω, S g ω ∂P := fun g =>
    (mx_max_mean_lb (hmeas g c) (hmeas g c') (hcell g) (hlaw g c) (hlaw g c')).2
  have hcheb := mx_sum_lower_tail (P := P) (Nat.succ_pos N) S hSm hSind (fun g => (hmom g).1) hmean
    (fun g => (hmom g).2) hε
  have hMcast : (((N + 1 : ℕ)) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hMcast] at hcheb
  set A : Set Ω := {ω | ∑ g, S g ω ≤ ((N : ℝ) + 1) * (maxMeanLB - ε)} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le (Finset.measurable_sum _ (fun g _ => hSm g)) measurable_const
  have hsub : Aᶜ ⊆ {ω | ∃ j, ((N : ℝ) + 1) * (maxMeanLB - ε) ≤ maxplusV (fun g j => X g j ω) δ N j} := by
    intro ω hω
    have hω' : ((N : ℝ) + 1) * (maxMeanLB - ε) < ∑ g, S g ω := by
      simpa [hA] using hω
    obtain ⟨t, ht, hts⟩ := mx_two_cell_track (fun g j => X g j ω) hδ N c c' hcc
    have htr : IsTrack δ N t := by simpa [tracks] using ht
    refine ⟨t (Fin.last N), ?_⟩
    have h1 := mx_trackSum_le_maxplusV (fun g j => X g j ω) δ N t htr
    have h2 : ∑ g ∈ Finset.range (N + 1), max (X g c ω) (X g c' ω) = ∑ g, S g ω := by
      rw [← Fin.sum_univ_eq_sum_range (fun g => max (X g c ω) (X g c' ω)) (N + 1)]
    linarith
  have hprob : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hAm
  have hmono : P.real Aᶜ ≤ P.real {ω | ∃ j, ((N : ℝ) + 1) * (maxMeanLB - ε) ≤ maxplusV (fun g j => X g j ω) δ N j} :=
    measureReal_mono hsub
  have hbd : P.real A ≤ 96 / (((N : ℝ) + 1) * ε ^ 2) := hcheb
  linarith

/-- **Every threshold with false-alarm probability `≤ α < 1` is at least `(N+1)(maxMeanLB - ε)`.** -/
theorem mx_threshold_lower {n δ N : ℕ} (hδ : 1 ≤ δ) (X : ℕ → Fin n → Ω → ℝ)
    (hmeas : ∀ g j, Measurable (X g j))
    (hlaw : ∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P)
    (c c' : Fin n) (hcc : (c' : ℤ) = (c : ℤ) + 1)
    (hcell : ∀ g : Fin (N + 1), IndepFun (X g c) (X g c') P) {ε α τ : ℝ} (hε : 0 < ε)
    (hFA : P.real {ω | ∃ j, τ ≤ maxplusV (fun g j => X g j ω) δ N j} ≤ α)
    (hN : 96 < ((N : ℝ) + 1) * ε ^ 2 * (1 - α)) :
    ((N : ℝ) + 1) * (maxMeanLB - ε) < τ := by
  by_contra hcon
  push Not at hcon
  have h1 := mx_null_level_lower (P := P) hδ X hmeas hlaw hind c c' hcc hcell hε
  have hsub : {ω | ∃ j, ((N : ℝ) + 1) * (maxMeanLB - ε) ≤ maxplusV (fun g j => X g j ω) δ N j} ⊆
      {ω | ∃ j, τ ≤ maxplusV (fun g j => X g j ω) δ N j} := by
    rintro ω ⟨j, hj⟩
    exact ⟨j, hcon.trans hj⟩
  have h2 : P.real {ω | ∃ j, ((N : ℝ) + 1) * (maxMeanLB - ε) ≤ maxplusV (fun g j => X g j ω) δ N j} ≤ α :=
    (measureReal_mono hsub).trans hFA
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) * ε ^ 2 := by positivity
  have h3 : 96 / (((N : ℝ) + 1) * ε ^ 2) < 1 - α := by
    rw [div_lt_iff₀ hpos]; linarith
  linarith

end GwPaper.Mx

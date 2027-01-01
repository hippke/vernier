-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxRecursion
import GwPaper.MxTrackCount
import GwPaper.MxTrackIndep
import GwPaper.MxChernoff
import GwPaper.MxRateMono
import GwQ4.CharFun

/-!
# MxNullBound — union–Chernoff bound for the max-plus statistic in noise (target 2)

**Statement.** Let `X g j` (segments `g = 0..N`, cells `j : Fin n`) be measurable, each with law `χ²₄`
(`GwQ1.chi2 1`), and the segment vectors `(X g ·)` independent across `g` (no assumption across cells of one
segment). Then for every per-segment level `v ≥ 4`
`P(max_j V_N(j) ≥ (N+1) v) ≤ n (2δ+1)^N exp(-(N+1) I(v))`, `I(v) = (v-4)/2 - 2 log(v/4)`.

Source: paper; the max-plus ladder notes, §7.1 ("Certification") and §7.4.

**Proof plan.**
* Event rewrite: `{ω | ∃ j, (N+1) v ≤ V_N(j)} = ⋃_{t ∈ tracks δ N n} {ω | (N+1) v ≤ trackSum (X · · ω) t}`
  (`mx_exists_ge_iff`; `Set.ext`, `Set.mem_iUnion₂`).
* `measureReal_mono`/`le_of_eq` then `measureReal_biUnion_finset_le`.
* For each track `t`: apply `mx_chernoff_upper` with `M = N+1`, `Y g = X g (t g)` (independent by
  `mx_track_indep`), `ν = 0` (laws: `hlaw g (t g)` and `GwQ1.ncx2_zero : ncx2 0 = chi2 1`, rewrite backwards),
  `ν0 = 0`, `θ = 1/2 - 2/v` (`0 ≤ θ` from `v ≥ 4`, `θ < 1/2` from `v > 0`), and `mx_sigRate_null`.
  Cast: `((N+1 : ℕ) : ℝ) = (N:ℝ) + 1` (`push_cast`); `trackSum` is `∑ g : Fin (N+1), X g (t g) ω` by `rfl`.
* Sum of a constant over `tracks`: `Finset.sum_const`, `nsmul_eq_mul`, then `mx_card_tracks_le` cast to `ℝ`
  (`Nat.cast_le`, `push_cast`) and `mul_le_mul_of_nonneg_right` with `Real.exp_pos`. Unfold `unionVal`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Target 2: union–Chernoff bound for the max-plus statistic under noise.** -/
theorem mx_null_union_chernoff {n δ N : ℕ} (X : ℕ → Fin n → Ω → ℝ)
    (hmeas : ∀ g j, Measurable (X g j))
    (hlaw : ∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P)
    {v : ℝ} (hv : 4 ≤ v) :
    P.real {ω | ∃ j, ((N : ℝ) + 1) * v ≤ maxplusV (fun g j => X g j ω) δ N j} ≤ unionVal n δ N v := by
  have hv0 : 0 < v := by linarith
  have hθ0 : 0 ≤ 1 / 2 - 2 / v := by
    have : 2 / v ≤ 1 / 2 := by rw [div_le_iff₀ hv0]; linarith
    linarith
  have hθ1 : 1 / 2 - 2 / v < 1 / 2 := by
    have : 0 < 2 / v := by positivity
    linarith
  have hev : {ω | ∃ j, ((N : ℝ) + 1) * v ≤ maxplusV (fun g j => X g j ω) δ N j}
      = ⋃ t ∈ tracks δ N n, {ω | ((N : ℝ) + 1) * v ≤ trackSum (fun g j => X g j ω) t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact mx_exists_ge_iff (fun g j => X g j ω) δ N _
  have hmeasS : ∀ t : Fin (N + 1) → Fin n,
      MeasurableSet {ω | ((N : ℝ) + 1) * v ≤ trackSum (fun g j => X g j ω) t} := by
    intro t
    refine measurableSet_le measurable_const ?_
    unfold trackSum
    exact Finset.measurable_sum _ (fun g _ => hmeas g (t g))
  have hone : ∀ t ∈ tracks δ N n,
      P.real {ω | ((N : ℝ) + 1) * v ≤ trackSum (fun g j => X g j ω) t}
        ≤ Real.exp (-((N : ℝ) + 1) * chiRate v) := by
    intro t _
    have h := mx_chernoff_upper (P := P) (M := N + 1) (fun g ω => X g (t g) ω)
      (fun g => hmeas g (t g)) (mx_track_indep X hind t) (fun _ => 0)
      (fun g => by rw [hlaw g (t g)]; exact (GwQ1.ncx2_zero).symm) (ν0 := 0)
      (by simp) hθ0 hθ1 v
    rw [mx_sigRate_null hv] at h
    simpa [trackSum] using h
  rw [hev]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold unionVal
  have hc : ((tracks δ N n).card : ℝ) ≤ (n : ℝ) * (2 * (δ : ℝ) + 1) ^ N := by
    have := mx_card_tracks_le δ N n
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

end GwPaper.Mx

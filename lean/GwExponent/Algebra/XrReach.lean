-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrTiltAlg

/-!
# Every reachable threshold is the tilted mean of some tilt (package `XrReach`)

Source: G1RC.md sect. 3 ("`Λ'` is increasing with `Λ'(0) = 0`, so `x = Λ'(t_x)` for a unique `t_x`"),
G1CLASS_S.md sect. 4 Case R'. Only existence is needed (no uniqueness, no strict monotonicity).

`xr_reach`: if `T ≥ 0`, `2Taᵢ < 1` for all `i`, and `0 ≤ η ≤ Λ'(T)`, then `Λ'(t) = η` for some `t ∈ [0, T]`.

Proof plan. For `t ∈ [0, T]`: `2taᵢ < 1` (if `aᵢ ≤ 0` then `2taᵢ ≤ 0`; else `2taᵢ ≤ 2Taᵢ`), so every denominator
`1 - 2taᵢ` is positive on `Icc 0 T`: `ContinuousOn (xrCgfD a) (Icc 0 T)` (`continuousOn_finsetSum`,
`ContinuousOn.div`, `continuousOn_const.sub`, `ne_of_gt`). `xr_cgfD_zero`; `intermediate_value_Icc` (`0 ≤ T`) gives
`η ∈ Icc (Λ'(0)) (Λ'(T)) ⊆ Λ' '' Icc 0 T`.
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem xr_reach (a : ι → ℝ) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ i, 2 * T * a i < 1) {η : ℝ}
    (h0 : 0 ≤ η) (hη : η ≤ xrCgfD a T) : ∃ t, 0 ≤ t ∧ t ≤ T ∧ xrCgfD a t = η := by
  /- every denominator `1 - 2 t aᵢ` is positive on `[0, T]` -/
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 < 1 - 2 * t * a i := by
    intro t ht i
    rcases le_total 0 (a i) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h, hT i]
    · nlinarith [mul_nonneg ht.1 (neg_nonneg.2 h)]
  /- `Λ'` is continuous on `[0, T]` -/
  have hcont : ContinuousOn (xrCgfD a) (Set.Icc (0 : ℝ) T) := by
    have h : ∀ i, ContinuousOn (fun t : ℝ => 2 * t * a i ^ 2 / (1 - 2 * t * a i)) (Set.Icc (0 : ℝ) T) := by
      intro i
      refine ContinuousOn.div ?_ ?_ (fun t ht => (hden t ht i).ne')
      · exact ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      · exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
    exact continuousOn_finsetSum Finset.univ (fun i _ => h i)
  /- intermediate value theorem between `Λ'(0) = 0` and `Λ'(T)` -/
  have hmem : η ∈ Set.Icc (xrCgfD a 0) (xrCgfD a T) := by
    rw [xr_cgfD_zero]
    exact ⟨h0, hη⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT0 hcont hmem
  exact ⟨t, ht.1, ht.2, hft⟩

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgNumTau

/-!
# CgBounds: size of the perturbation along the faces and across the box

For `z ∈ Q_ε = [-ε, ε]³`:
* `cg_cgW_bound`: `|⟨z, faceTan J i⟩| ≤ (1 + 10⁻⁶) ε` (the tangent has entries `1`, `≤ 1/τ`, `≤ 5/τ²` in absolute value).
* `cg_dot_diff_bound`: `|⟨z, θ⟩ - ⟨z, θ'⟩| ≤ 1481 ε` for `θ, θ' ∈ K` (coordinate widths `1480`, `1500/τ`, `7500/τ²`).

## Proof plan
* `cg_cgW_bound`: `hz : ∀ c, z c ∈ Icc (-ε) ε` (`Set.mem_univ_pi`), so `|z c| ≤ ε` (`abs_le.mpr`). Unfold `cgW cgDot`,
  `Fin.sum_univ_three`, `abs_add` twice, `abs_mul`. Case `i.1 = 0`: `|faceTan J 0 c|` is `1`, `≤ 1/τ`, `≤ 5/τ²`
  (`simp [faceTan]; split_ifs`), so `≤ ε(1 + 1/τ + 5/τ²) ≤ (1 + 10⁻⁶) ε` by `cg_num_tau.1` and `hε` (`nlinarith`/`gcongr`).
  Case `i.1 ≠ 0`: `faceTan J i = Pi.single i 1`, value `|z i| ≤ ε ≤ (1 + 10⁻⁶) ε`.
* `cg_dot_diff_bound`: `cgDot z θ - cgDot z θ' = Σ_c z c (θ c - θ' c)` (`Finset.sum_sub_distrib`, `mul_sub`); `|θ 0 - θ' 0| ≤ 1480`,
  `|θ 1 - θ' 1| ≤ 1500/τ` (both in `[-θ0/τ, 0]` with `θ0 ≤ 1500`), `|θ 2 - θ' 2| ≤ 7500/τ²` (both in `[0, 5 θ0/τ²]`);
  unpack `Kbox` membership at `i = 0, 1, 2` with `simp [Kbox, loC, hiC, fLo, fHi]`; finish with `cg_num_tau.2`,
  `abs_sub_le_iff`, `div_le_div_of_nonneg_right`, `nlinarith`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Coordinatewise bound: `|∑ z c d c| ≤ ε (|d 0| + |d 1| + |d 2|)` when `|z c| ≤ ε`. -/
private theorem cg_abs_dot3 {ε : ℝ} (hε : 0 ≤ ε) {z d : Θ} (hz : ∀ c, |z c| ≤ ε) :
    |∑ c, z c * d c| ≤ ε * (|d 0| + |d 1| + |d 2|) := by
  rw [Fin.sum_univ_three]
  have h0 : |z 0 * d 0| ≤ ε * |d 0| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz 0) (abs_nonneg _)
  have h1 : |z 1 * d 1| ≤ ε * |d 1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz 1) (abs_nonneg _)
  have h2 : |z 2 * d 2| ≤ ε * |d 2| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz 2) (abs_nonneg _)
  calc |z 0 * d 0 + z 1 * d 1 + z 2 * d 2|
      ≤ |z 0 * d 0 + z 1 * d 1| + |z 2 * d 2| := abs_add_le _ _
    _ ≤ |z 0 * d 0| + |z 1 * d 1| + |z 2 * d 2| := by linarith [abs_add_le (z 0 * d 0) (z 1 * d 1)]
    _ ≤ ε * |d 0| + ε * |d 1| + ε * |d 2| := by linarith
    _ = ε * (|d 0| + |d 1| + |d 2|) := by ring

theorem cg_cgW_bound {ε : ℝ} (hε : 0 ≤ ε) {z : Θ} (hz : z ∈ cgCube ε) (J : Face) (i : FreeIdx J) :
    |cgW J z i| ≤ (1 + 1 / 10 ^ 6) * ε := by
  unfold cgCube at hz
  have hz' : ∀ c, |z c| ≤ ε := fun c => abs_le.mpr (Set.mem_univ_pi.mp hz c)
  have hτ := cg_num_tau
  have hτpos := cg_tauSD_pos
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · subst h0
    show |cgDot z (faceTan J 0)| ≤ _
    have ht : faceTan J 0 =
        ![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] := by
      simp [faceTan]
    rw [ht]
    refine (cg_abs_dot3 hε hz').trans ?_
    have e1 : |(if J 1 = 0 then -(1 / tauSD) else 0)| ≤ 1 / tauSD := by
      split_ifs
      · rw [abs_neg, abs_of_pos (by positivity)]
      · simp only [abs_zero]; positivity
    have e2 : |(if J 2 = 2 then 5 / tauSD ^ 2 else 0)| ≤ 5 / tauSD ^ 2 := by
      split_ifs
      · rw [abs_of_pos (by positivity)]
      · simp only [abs_zero]; positivity
    have key : |(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 0|
        + |(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 1|
        + |(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 2|
        ≤ 1 + 1 / 10 ^ 6 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      rw [abs_one]
      linarith [hτ.1]
    calc ε * (|(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 0|
        + |(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 1|
        + |(![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0] : Θ) 2|)
        ≤ ε * (1 + 1 / 10 ^ 6) := mul_le_mul_of_nonneg_left key hε
      _ = (1 + 1 / 10 ^ 6) * ε := by ring
  · have ht : faceTan J i = Pi.single i 1 := by
      unfold faceTan
      simp [h0]
    show |cgDot z (faceTan J i)| ≤ _
    rw [ht]
    have hval : cgDot z (Pi.single i 1) = z i := by
      simp [cgDot, Pi.single_apply]
    rw [hval]
    calc |z i| ≤ ε := hz' i
      _ ≤ (1 + 1 / 10 ^ 6) * ε := le_mul_of_one_le_left hε (by norm_num)

theorem cg_dot_diff_bound {ε : ℝ} (hε : 0 ≤ ε) {z : Θ} (hz : z ∈ cgCube ε) {θ θ' : Θ} (hθ : θ ∈ Kbox)
    (hθ' : θ' ∈ Kbox) : |cgDot z θ - cgDot z θ'| ≤ 1481 * ε := by
  unfold cgCube at hz
  have hz' : ∀ c, |z c| ≤ ε := fun c => abs_le.mpr (Set.mem_univ_pi.mp hz c)
  have hτ := cg_num_tau
  have hτpos := cg_tauSD_pos
  have key : ∀ x ∈ Kbox, 20 ≤ x 0 ∧ x 0 ≤ 1500 ∧ -(x 0 / tauSD) ≤ x 1 ∧ x 1 ≤ 0 ∧
      0 ≤ x 2 ∧ x 2 ≤ 5 * x 0 / tauSD ^ 2 := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp [loC, hiC, fLo, fHi] at h0 h1 h2
    obtain ⟨h0a, h0b⟩ := h0
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    exact ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := key θ hθ
  obtain ⟨a0', b0', a1', b1', a2', b2'⟩ := key θ' hθ'
  have e1 : θ 0 / tauSD ≤ 1500 / tauSD := by gcongr
  have e1' : θ' 0 / tauSD ≤ 1500 / tauSD := by gcongr
  have e2 : 5 * θ 0 / tauSD ^ 2 ≤ 7500 / tauSD ^ 2 := by
    gcongr
    linarith
  have e2' : 5 * θ' 0 / tauSD ^ 2 ≤ 7500 / tauSD ^ 2 := by
    gcongr
    linarith
  have d0 : |θ 0 - θ' 0| ≤ 1480 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have d1 : |θ 1 - θ' 1| ≤ 1500 / tauSD := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have d2 : |θ 2 - θ' 2| ≤ 7500 / tauSD ^ 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum : |θ 0 - θ' 0| + |θ 1 - θ' 1| + |θ 2 - θ' 2| ≤ 1481 := by
    linarith [hτ.2]
  have hsub : cgDot z θ - cgDot z θ' = ∑ c, z c * (θ - θ') c := by
    unfold cgDot
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  calc |∑ c, z c * (θ - θ') c|
      ≤ ε * (|(θ - θ') 0| + |(θ - θ') 1| + |(θ - θ') 2|) := cg_abs_dot3 hε hz'
    _ ≤ ε * 1481 := by
      apply mul_le_mul_of_nonneg_left _ hε
      simpa [Pi.sub_apply] using hsum
    _ = 1481 * ε := by ring

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxRateMono — the χ²₄ rate I(v) = (v-4)/2 - 2 log(v/4): monotonicity and the root v_δ (target 3)

**Statements.**
* `I(4) = 0`; `I` is continuous on `(0, ∞)` and strictly increasing on `[4, ∞)`; `I(v) → ∞`.
* For every `c > 0` there is exactly one `v > 4` with `I(v) = c` (for `c = log(2δ+1)`, `δ ≥ 1`: `v_δ`).
* For `v ≥ 4` and the root `v_c`: `I(v) < c ↔ v < v_c` and `c < I(v) ↔ v_c < v`.
* The optimal Chernoff parameter for the central case: `sigRate v 0 (1/2 - 2/v) = I(v)` for `v ≥ 4`.

Source: paper; the max-plus ladder notes, §7.4.

**Proof plan.**
* `I(4) = (0)/2 - 2 log 1 = 0` (`Real.log_one`, `norm_num`).
* Continuity: `ContinuousOn.sub`, `Real.continuousOn_log.comp` (`v/4 ≠ 0`), `fun_prop`.
* Strict monotonicity: `strictMonoOn_of_deriv_pos (convex_Ici 4)`; `interior (Ici 4) = Ioi 4`
  (`interior_Ici`); `deriv I v = 1/2 - 2/v > 0` for `v > 4` (`HasDerivAt` of `Real.log (v/4)`:
  `(Real.hasDerivAt_log _).comp`, `HasDerivAt.deriv`).
* `Tendsto I atTop atTop`: `log(v/4) = 2 log √(v/4) ≤ 2(√(v/4) - 1)` (`Real.log_le_sub_one_of_pos`,
  `Real.log_sqrt`), so `I(v) ≥ (v-4)/2 - 4 √(v/4) + 4 = (√v - 2)²/2 - … ` ; simplest: `I(v) ≥ (√v - 4)²/2 - 4`
  for `v ≥ 4` (check by `nlinarith` with `Real.sq_sqrt`), and `√v → ∞` (`Real.tendsto_sqrt_atTop`,
  `tendsto_atTop_add_const_right`, `Filter.tendsto_atTop_mono`).
* Existence: pick `B ≥ 4` with `I(B) > c` (`Filter.tendsto_atTop.1 ... |>.exists_forall_of_atTop`),
  `intermediate_value_Icc (by linarith) (continuousOn on Icc 4 B)` gives `v ∈ [4, B]` with `I v = c`; `v ≠ 4` since
  `I 4 = 0 < c`. Uniqueness: `StrictMonoOn.injOn`.
* Iff lemmas: `StrictMonoOn.lt_iff_lt` with membership in `Ici 4`.
* `sigRate v 0 (1/2 - 2/v)`: `1 - 2(1/2 - 2/v) = 4/v`, `log(4/v) = -log(v/4)` (`Real.log_inv`, `inv_div`),
  `(1/2 - 2/v) v = v/2 - 2` (`field_simp`); the `ν` term vanishes (`zero_mul`, `zero_div`).


-/

noncomputable section

namespace GwPaper.Mx

open Real Set Filter Topology

theorem mx_chiRate_four : chiRate 4 = 0 := by
  unfold chiRate
  norm_num

theorem mx_chiRate_continuousOn : ContinuousOn chiRate (Ioi 0) := by
  unfold chiRate
  refine ContinuousOn.sub ((continuousOn_id.sub continuousOn_const).div_const 2) (ContinuousOn.mul continuousOn_const ?_)
  refine Real.continuousOn_log.comp (continuousOn_id.div_const 4) ?_
  intro v hv
  simp only [mem_Ioi] at hv
  simp only [mem_compl_iff, mem_singleton_iff]
  positivity

private lemma mx_chiRate_hasDerivAt {v : ℝ} (hv : 0 < v) :
    HasDerivAt chiRate (1 / 2 - 2 / v) v := by
  have h1 : HasDerivAt (fun v : ℝ => v / 4) (1 / 4) v := by
    simpa using (hasDerivAt_id v).div_const 4
  have h2 : HasDerivAt (fun v : ℝ => Real.log (v / 4)) ((1 / 4) / (v / 4)) v :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun v : ℝ => (v - 4) / 2 - 2 * Real.log (v / 4))
      (1 / 2 - 2 * ((1 / 4) / (v / 4))) v := by
    have := (((hasDerivAt_id v).sub_const 4).div_const 2).sub (h2.const_mul 2)
    convert this using 1
    funext x; simp
  have h4 : (1 / 2 - 2 * ((1 / 4) / (v / 4)) : ℝ) = 1 / 2 - 2 / v := by
    field_simp
  rw [h4] at h3
  exact h3

theorem mx_chiRate_strictMonoOn : StrictMonoOn chiRate (Ici 4) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 4)
  · intro v hv
    exact (mx_chiRate_hasDerivAt (by simp only [mem_Ici] at hv; linarith)).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ici] at hv
    simp only [mem_Ioi] at hv
    rw [(mx_chiRate_hasDerivAt (by linarith)).deriv]
    have : 2 / v < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith

private lemma mx_chiRate_ge {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v - 2) ^ 2 / 2 ≤ chiRate v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hlog : Real.log (v / 4) = 2 * Real.log (Real.sqrt v / 2) := by
    rw [← Real.log_rpow (by positivity)]
    congr 1
    rw [Real.rpow_two, div_pow, hsq]; norm_num
  have hle := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt v / 2 by positivity)
  unfold chiRate
  rw [hlog]
  nlinarith

theorem mx_chiRate_tendsto : Tendsto chiRate atTop atTop := by
  have h1 : Tendsto (fun v : ℝ => (Real.sqrt v - 2) ^ 2 / 2) atTop atTop := by
    have h : Tendsto (fun v : ℝ => Real.sqrt v - 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ Real.tendsto_sqrt_atTop
    have h' : Tendsto (fun x : ℝ => (x ^ 2) / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num)
    exact h'.comp h
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with v hv
  exact mx_chiRate_ge hv

/-- **Existence and uniqueness of the root above 4.** -/
theorem mx_exists_unique_root {c : ℝ} (hc : 0 < c) : ∃! v, 4 < v ∧ chiRate v = c := by
  obtain ⟨B', hB'⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 mx_chiRate_tendsto (c + 1))
  set M := max B' 4 with hM
  have hMB : chiRate M ≥ c + 1 := hB' M (le_max_left _ _)
  have hcont : ContinuousOn chiRate (Icc 4 M) :=
    mx_chiRate_continuousOn.mono (fun x hx => by simp only [mem_Icc, mem_Ioi] at *; linarith [hx.1])
  have h4M : (4:ℝ) ≤ M := le_max_right _ _
  obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc h4M hcont
    (show c ∈ Icc (chiRate 4) (chiRate M) from ⟨by rw [mx_chiRate_four]; exact hc.le, by linarith⟩)
  have hv4 : 4 < v := by
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h, mx_chiRate_four] at hvc; linarith
    · exact h
  refine ⟨v, ⟨hv4, hvc⟩, ?_⟩
  rintro w ⟨hw4, hwc⟩
  exact mx_chiRate_strictMonoOn.injOn (show w ∈ Ici 4 from hw4.le) (show v ∈ Ici 4 from hv4.le)
    (hwc.trans hvc.symm)

theorem mx_chiRate_lt_iff {c vc v : ℝ} (hvc : 4 < vc) (hroot : chiRate vc = c) (hv : 4 ≤ v) :
    chiRate v < c ↔ v < vc := by
  rw [← hroot]
  exact mx_chiRate_strictMonoOn.lt_iff_lt (show v ∈ Ici 4 from hv) (show vc ∈ Ici 4 from hvc.le)

theorem mx_lt_chiRate_iff {c vc v : ℝ} (hvc : 4 < vc) (hroot : chiRate vc = c) (hv : 4 ≤ v) :
    c < chiRate v ↔ vc < v := by
  rw [← hroot]
  exact mx_chiRate_strictMonoOn.lt_iff_lt (show vc ∈ Ici 4 from hvc.le) (show v ∈ Ici 4 from hv)

/-- The optimal Chernoff parameter `θ = 1/2 - 2/v` turns `sigRate` into the Cramér rate. -/
theorem mx_sigRate_null {v : ℝ} (hv : 4 ≤ v) : sigRate v 0 (1 / 2 - 2 / v) = chiRate v := by
  have hv0 : 0 < v := by linarith
  have h1 : 1 - 2 * (1 / 2 - 2 / v) = 4 / v := by field_simp; ring
  have h2 : Real.log (4 / v) = - Real.log (v / 4) := by
    rw [← Real.log_inv, inv_div]
  unfold sigRate chiRate
  rw [h1, h2]
  field_simp
  ring

end GwPaper.Mx

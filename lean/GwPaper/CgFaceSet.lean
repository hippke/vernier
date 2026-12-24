-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceEmb
import GwPaper.CgNumTau

/-!
# CgFaceSet: the box is compact; face domains are open, bounded, map into the box; local maxima on faces

## Statements
* `cg_kbox_compact`, `cg_kbox_nonempty` (`(20, 0, 0) ∈ K`).
* `cg_faceRelint_sub`: `faceRelint J ⊆ Kbox`; `cg_faceU_mem_kbox`: `v ∈ faceU J → faceEmb J v ∈ Kbox`.
* `cg_faceU_isOpen`, `cg_faceU_measurable`, `cg_faceVol_lt_top` (`faceVol J < ∞`).
* `cg_isLocalMax_face`: if `θ₀ = faceEmb J v₀` (`v₀ ∈ faceU J`) maximises `G - ⟨z,·⟩` over `K`, then `v₀` is a local
  maximum of `v ↦ G (faceEmb J v) - ⟨z, faceEmb J v⟩` (no regularity of `G` needed).

## Proof plan
* `cg_kbox_compact`: `Metric.isCompact_of_isClosed_isBounded`. Closed: `Kbox = ⋂ i, {θ | loC i θ ≤ θ i} ∩ {θ | θ i ≤ hiC i θ}`,
  `isClosed_iInter`, `isClosed_le` with continuity of `loC i`, `hiC i` (`unfold loC hiC; split_ifs <;> fun_prop`).
  Bounded: `Kbox ⊆ Metric.closedBall 0 1500` (`pi_norm_le_iff_of_nonneg`; `|θ 1| ≤ θ 0 / τ ≤ 1500`, `|θ 2| ≤ 5 θ 0/τ² ≤ 1500`
  using `cg_num_tau`, `cg_tauSD_pos`, `θ 0 ∈ [20, 1500]`).
* `cg_kbox_nonempty`: `⟨![20, 0, 0], fun i => by fin_cases i <;> simp [loC, hiC, fLo, fHi] <;> positivity⟩`.
* `cg_faceRelint_sub`: for `θ ∈ faceRelint J` and each `i`, case on `J i`; the equality cases need `loC i θ ≤ hiC i θ`,
  which follows from `θ 0 ≥ 0`: first do `i = 0` (gives `20 ≤ θ 0 ≤ 1500` in all three cases), then `i = 1, 2`.
* `cg_faceU_mem_kbox`: `cg_faceRelint_sub`.
* `cg_faceU_isOpen`: the equality constraints of `faceRelint` hold for every `faceEmb J v` (by `simp [faceEmb, loC, hiC]` per case);
  so `faceU J = ⋂_{i free} {v | loC i (faceEmb J v) < faceEmb J v i ∧ faceEmb J v i < hiC i (faceEmb J v)}`; finite
  intersection of open sets (`isOpen_lt` with `cg_faceEmb_continuous`). Alternatively `IsOpen.preimage` is NOT enough
  (`faceRelint` is not open in `Θ`); prove the set equality first.
* `cg_faceVol_lt_top`: `faceU J ⊆ Set.pi univ (fun _ => Icc (-1500) 1500)` (by `cg_faceEmb_apply_free` and the bound of
  `cg_kbox_compact`), hence bounded; `Bornology.IsBounded.measure_lt_top`; `cg_faceVol_eq`.
* `cg_isLocalMax_face`: `IsLocalMax` = `∀ᶠ v in 𝓝 v₀, g v ≤ g v₀`; use `(cg_faceU_isOpen J).mem_nhds hv₀`, and on `faceU J`
  `hmax (cg_faceU_mem_kbox ..)` (`isMaxOn_iff`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_fs_tau_ge : 3 ≤ tauSD ∧ 5 ≤ tauSD ^ 2 := by
  unfold tauSD
  constructor <;> norm_num

theorem cg_fs_ratio {x : ℝ} (hx : 0 ≤ x) : x / tauSD ≤ x ∧ 5 * x / tauSD ^ 2 ≤ x := by
  obtain ⟨h3, h5⟩ := cg_fs_tau_ge
  constructor
  · exact div_le_self hx (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h5 hx]

theorem cg_fs_loC_cont (i : Fin 3) : Continuous fun θ : Θ => loC i θ := by
  unfold loC
  split_ifs <;> fun_prop

theorem cg_fs_hiC_cont (i : Fin 3) : Continuous fun θ : Θ => hiC i θ := by
  unfold hiC
  split_ifs <;> fun_prop

theorem cg_fs_bounds {θ : Θ} (hθ : θ ∈ Kbox) :
    20 ≤ θ 0 ∧ θ 0 ≤ 1500 ∧ -(θ 0 / tauSD) ≤ θ 1 ∧ θ 1 ≤ 0 ∧ 0 ≤ θ 2 ∧ θ 2 ≤ 5 * θ 0 / tauSD ^ 2 := by
  have h0 : ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ := hθ
  have a := h0 0
  have b := h0 1
  have c := h0 2
  simp only [loC, hiC, fLo, fHi] at a b c
  norm_num at a b c
  exact ⟨a.1, a.2, b.1, b.2, c.1, c.2⟩

theorem cg_fs_coord {θ : Θ} (hθ : θ ∈ Kbox) (i : Fin 3) : |θ i| ≤ 1500 := by
  obtain ⟨a, b, c, d, e, f⟩ := cg_fs_bounds hθ
  obtain ⟨r1, r2⟩ := cg_fs_ratio (by linarith : (0 : ℝ) ≤ θ 0)
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

theorem cg_fs_loC_le_hiC {θ : Θ} (h0 : 0 ≤ θ 0) (i : Fin 3) : loC i θ ≤ hiC i θ := by
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  unfold loC hiC
  rcases h3 i with rfl | rfl | rfl
  · norm_num [fLo, fHi]
  · simp only [ite_true, ite_false, show (1 : Fin 3) ≠ 0 from by decide]
    exact neg_nonpos.mpr (div_nonneg h0 (by linarith [cg_fs_tau_ge]))
  · simp only [show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide, ite_false]
    exact div_nonneg (by linarith) (sq_nonneg _)

theorem cg_fs_faceRelint_bounds {J : Face} {θ : Θ} (hθ : θ ∈ faceRelint J) : 20 ≤ θ 0 ∧ θ 0 ≤ 1500 := by
  have hi : ∀ i, (J i = 0 → θ i = loC i θ) ∧ (J i = 1 → loC i θ < θ i ∧ θ i < hiC i θ) ∧
      (J i = 2 → θ i = hiC i θ) := hθ
  have l0 : loC 0 θ = 20 := by simp [loC, fLo]
  have u0 : hiC 0 θ = 1500 := by simp [hiC, fHi]
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 (J 0) with h | h | h
  · have e := (hi 0).1 h
    rw [l0] at e
    constructor <;> linarith
  · obtain ⟨p, q⟩ := (hi 0).2.1 h
    rw [l0] at p
    rw [u0] at q
    constructor <;> linarith
  · have e := (hi 0).2.2 h
    rw [u0] at e
    constructor <;> linarith


theorem cg_kbox_compact : IsCompact Kbox := by
  have hclosed : IsClosed Kbox := by
    have e : Kbox = ⋂ i : Fin 3, {θ : Θ | loC i θ ≤ θ i ∧ θ i ≤ hiC i θ} := by
      ext θ
      simp [Kbox]
    rw [e]
    exact isClosed_iInter fun i =>
      (isClosed_le (cg_fs_loC_cont i) (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) (cg_fs_hiC_cont i))
  have hbdd : Bornology.IsBounded Kbox := by
    refine (Metric.isBounded_closedBall (x := (0 : Θ)) (r := 1500)).subset ?_
    intro θ hθ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    exact cg_fs_coord hθ i
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

theorem cg_kbox_nonempty : Kbox.Nonempty := by
  refine ⟨![20, 0, 0], fun i => ?_⟩
  have e3 : (![20, 0, 0] : Θ) 1 = 0 := rfl
  have e4 : (![20, 0, 0] : Θ) 2 = 0 := rfl
  have e5 : (![20, 0, 0] : Θ) 0 = 20 := rfl
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl
  · simp only [loC, hiC, fLo, fHi, e5]
    norm_num
  · have e1 : loC 1 ![20, 0, 0] = -(20 / tauSD) := by simp [loC]
    have e2 : hiC 1 ![20, 0, 0] = 0 := by simp [hiC]
    rw [e1, e2, e3]
    exact ⟨neg_nonpos.mpr (div_nonneg (by norm_num) (by linarith [cg_fs_tau_ge])), le_rfl⟩
  · have e1 : loC 2 ![20, 0, 0] = 0 := by simp [loC]
    have e2 : hiC 2 ![20, 0, 0] = 5 * 20 / tauSD ^ 2 := by simp [hiC]
    rw [e1, e2, e4]
    exact ⟨le_rfl, div_nonneg (by norm_num) (sq_nonneg _)⟩

theorem cg_faceRelint_sub (J : Face) : faceRelint J ⊆ Kbox := by
  intro θ hθ
  obtain ⟨a0, b0⟩ := cg_fs_faceRelint_bounds hθ
  have hi : ∀ i, (J i = 0 → θ i = loC i θ) ∧ (J i = 1 → loC i θ < θ i ∧ θ i < hiC i θ) ∧
      (J i = 2 → θ i = hiC i θ) := hθ
  have h0 : (0 : ℝ) ≤ θ 0 := by linarith
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  show ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ
  intro i
  have hL := cg_fs_loC_le_hiC h0 i
  rcases h3 (J i) with h | h | h
  · have e := (hi i).1 h
    rw [e]
    exact ⟨le_rfl, hL⟩
  · obtain ⟨p, q⟩ := (hi i).2.1 h
    exact ⟨p.le, q.le⟩
  · have e := (hi i).2.2 h
    rw [e]
    exact ⟨hL, le_rfl⟩

theorem cg_faceU_mem_kbox (J : Face) {v : FreeIdx J → ℝ} (hv : v ∈ faceU J) : faceEmb J v ∈ Kbox := by
  exact cg_faceRelint_sub J hv

theorem cg_faceU_isOpen (J : Face) : IsOpen (faceU J) := by
  have hsplit : ∀ (v : FreeIdx J → ℝ) (i : Fin 3),
      (J i = 0 → faceEmb J v i = loC i (faceEmb J v)) ∧ (J i = 2 → faceEmb J v i = hiC i (faceEmb J v)) := by
    intro v i
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 (J 0) with h0 | h0 | h0 <;> rcases h3 (J 1) with h1 | h1 | h1 <;>
      rcases h3 (J 2) with h2 | h2 | h2 <;> rcases h3 i with rfl | rfl | rfl <;>
      simp [faceEmb, loC, hiC, fLo, fHi, h0, h1, h2]
  have hS : faceU J = {v : FreeIdx J → ℝ | ∀ i : FreeIdx J,
      loC i.1 (faceEmb J v) < faceEmb J v i.1 ∧ faceEmb J v i.1 < hiC i.1 (faceEmb J v)} := by
    ext v
    constructor
    · intro hv i
      have hR : ∀ j, (J j = 0 → faceEmb J v j = loC j (faceEmb J v)) ∧
          (J j = 1 → loC j (faceEmb J v) < faceEmb J v j ∧ faceEmb J v j < hiC j (faceEmb J v)) ∧
          (J j = 2 → faceEmb J v j = hiC j (faceEmb J v)) := hv
      exact (hR i.1).2.1 i.2
    · intro hv
      show ∀ j, (J j = 0 → faceEmb J v j = loC j (faceEmb J v)) ∧
          (J j = 1 → loC j (faceEmb J v) < faceEmb J v j ∧ faceEmb J v j < hiC j (faceEmb J v)) ∧
          (J j = 2 → faceEmb J v j = hiC j (faceEmb J v))
      intro j
      exact ⟨fun h => (hsplit v j).1 h, fun h => hv ⟨j, h⟩, fun h => (hsplit v j).2 h⟩
  have hc : ∀ j : Fin 3, Continuous fun v : FreeIdx J → ℝ => faceEmb J v j :=
    fun j => (continuous_apply j).comp (cg_faceEmb_continuous J)
  have hl : ∀ j : Fin 3, Continuous fun v : FreeIdx J → ℝ => loC j (faceEmb J v) :=
    fun j => (cg_fs_loC_cont j).comp (cg_faceEmb_continuous J)
  have hh : ∀ j : Fin 3, Continuous fun v : FreeIdx J → ℝ => hiC j (faceEmb J v) :=
    fun j => (cg_fs_hiC_cont j).comp (cg_faceEmb_continuous J)
  have e2 : {v : FreeIdx J → ℝ | ∀ i : FreeIdx J,
      loC i.1 (faceEmb J v) < faceEmb J v i.1 ∧ faceEmb J v i.1 < hiC i.1 (faceEmb J v)} =
      ⋂ i : FreeIdx J, ({v | loC i.1 (faceEmb J v) < faceEmb J v i.1} ∩
        {v | faceEmb J v i.1 < hiC i.1 (faceEmb J v)}) := by
    ext v
    simp
  rw [hS, e2]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt (hl i.1) (hc i.1)).inter (isOpen_lt (hc i.1) (hh i.1))

theorem cg_faceU_measurable (J : Face) : MeasurableSet (faceU J) := by
  exact (cg_faceU_isOpen J).measurableSet

theorem cg_faceVol_lt_top (J : Face) : faceVol J < ⊤ := by
  have hb : Bornology.IsBounded (faceU J) := by
    refine (Metric.isBounded_closedBall (x := (0 : FreeIdx J → ℝ)) (r := 1500)).subset ?_
    intro v hv
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, ← cg_faceEmb_apply_free J v i]
    exact cg_fs_coord (cg_faceU_mem_kbox J hv) i.1
  rw [cg_faceVol_eq]
  exact hb.measure_lt_top

theorem cg_isLocalMax_face (G : Θ → ℝ) (z : Θ) (J : Face) {v₀ : FreeIdx J → ℝ} (hv₀ : v₀ ∈ faceU J)
    (hmax : IsMaxOn (fun θ => G θ - cgDot z θ) Kbox (faceEmb J v₀)) :
    IsLocalMax (fun v => G (faceEmb J v) - cgDot z (faceEmb J v)) v₀ := by
  have hmax' := isMaxOn_iff.1 hmax
  unfold IsLocalMax IsMaxFilter
  filter_upwards [(cg_faceU_isOpen J).mem_nhds hv₀] with v hv
  exact hmax' _ (cg_faceU_mem_kbox J hv)

end GwPaper.Cr

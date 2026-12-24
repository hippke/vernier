-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiKbox

/-!
# CiKboxDense: the rational points of `K` are dense in `K` (package of part Ci)

The supremum statistic `supStat` takes the supremum over `KboxQ` (rational points of `K`, a countable set, so that
`supStat` is measurable). For a continuous path the supremum over `KboxQ` dominates every value on `K` because
`K ⊆ closure KboxQ`.

Statements:
* `ci_kboxQ_subset`: `KboxQ ⊆ Kbox`.
* `ci_kboxQ_countable`: `KboxQ` is countable.
* `ci_kbox_convex`: `K` is convex (all six constraints are affine in `θ`).
* `ci_strict_subset_interior`: points satisfying all constraints strictly lie in `interior K`.
* `ci_kbox_subset_closure`: `K ⊆ closure KboxQ`.

## Proof plan
* `ci_kboxQ_subset`: `fun θ h => h.1`.
* `ci_kboxQ_countable`: `KboxQ ⊆ range (fun q : Fin 3 → ℚ => fun i => (q i : ℝ))` (choose preimages with
  `Classical.choose` / `Set.mem_range` coordinatewise: `θ = fun i => ((h.2 i).choose : ℝ)`, `funext`), and
  `Set.countable_range` (`Fin 3 → ℚ` is countable: `inferInstance`), `Set.Countable.mono`.
* `ci_kbox_convex`: `intro a ha b hb s t hs ht hst i`; `fin_cases i`; unfold `loC hiC`; the constraints are linear:
  e.g. `-( (s•a + t•b) 0 / τ) ≤ (s•a + t•b) 1` from `s*(-(a 0/τ)) + t*(-(b 0/τ)) ≤ s * a 1 + t * b 1`
  (`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`, then `nlinarith [mul_le_mul_of_nonneg_left (ha 1).1 hs, ...]`
  or rewrite the goal as a sum of two scaled inequalities and `linarith`; `5*(·)/τ²` likewise).
* `ci_strict_subset_interior`: the strict set `S = ⋂ i ({loC i θ < θ i} ∩ {θ i < hiC i θ})` is open
  (`isOpen_iInter_of_finite`, `isOpen_lt` with the continuity facts used in `ci_kbox_closed`) and `S ⊆ K`
  (`le_of_lt`); `interior_maximal`.
* `ci_kbox_subset_closure`:
  1. `interior K` is nonempty: the point `![150, -(50/τ), 250/τ²]` satisfies the strict constraints
     (`ci_strict_subset_interior`, `fin_cases`, `norm_num [loC, hiC, tauSD]`).
  2. `Convex.closure_interior_eq_closure_of_nonempty_interior` (Mathlib `Analysis/Convex/Topology`) with
     `ci_kbox_convex` and `ci_kbox_closed.closure_eq` give `K = closure (interior K)`.
  3. The rational points `R = range (fun q : Fin 3 → ℚ => fun i => (q i : ℝ))` are dense in `Θ`
     (`Rat.denseRange_cast` coordinatewise; `DenseRange.piMap` or `dense_pi` / `Dense.pi`-type lemma; if absent:
     `Metric.dense_iff`, approximate each coordinate by `exists_rat_btwn`, sup-norm `dist_pi_lt_iff`).
  4. `Dense.open_subset_closure_inter` with `isOpen_interior`: `interior K ⊆ closure (interior K ∩ R)`, and
     `interior K ∩ R ⊆ KboxQ` (`interior_subset`; membership in `R` gives the rational coordinates).
  5. `closure_mono`, `closure_minimal`/`closure_closure` to conclude `K = closure (interior K) ⊆ closure KboxQ`.

-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cid_tau_pos : 0 < tauSD := by
  unfold tauSD; norm_num

theorem ci_kboxQ_subset : KboxQ ⊆ Kbox := by
  exact fun _ h => h.1

theorem ci_kboxQ_countable : KboxQ.Countable := by
  have h : KboxQ ⊆ Set.range (fun q : Fin 3 → ℚ => fun i => (q i : ℝ)) := by
    intro θ hθ
    refine ⟨fun i => (hθ.2 i).choose, ?_⟩
    funext i
    exact (hθ.2 i).choose_spec
  exact (Set.countable_range _).mono h

theorem ci_kbox_convex : Convex ℝ Kbox := by
  intro a ha b hb s t hs ht hst i
  have hai := ha i
  have hbi := hb i
  have hτ := cid_tau_pos
  fin_cases i
  · simp only [loC, hiC] at hai hbi ⊢
    simp only [Fin.zero_eta, Fin.isValue, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hai hbi ⊢
    have e1 : s * fLo + t * fLo = fLo := by rw [← add_mul, hst, one_mul]
    have e2 : s * fHi + t * fHi = fHi := by rw [← add_mul, hst, one_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hai.1 hs, mul_le_mul_of_nonneg_left hbi.1 ht,
      mul_le_mul_of_nonneg_left hai.2 hs, mul_le_mul_of_nonneg_left hbi.2 ht]
  · simp only [loC, hiC] at hai hbi ⊢
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hai hbi ⊢
    constructor
    · have e : -((s * a 0 + t * b 0) / tauSD) = s * (-(a 0 / tauSD)) + t * (-(b 0 / tauSD)) := by
        ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hai.1 hs, mul_le_mul_of_nonneg_left hbi.1 ht]
    · nlinarith [mul_le_mul_of_nonneg_left hai.2 hs, mul_le_mul_of_nonneg_left hbi.2 ht]
  · simp only [loC, hiC] at hai hbi ⊢
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hai hbi ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hai.1 hs, mul_le_mul_of_nonneg_left hbi.1 ht]
    · have e : 5 * (s * a 0 + t * b 0) / tauSD ^ 2
          = s * (5 * a 0 / tauSD ^ 2) + t * (5 * b 0 / tauSD ^ 2) := by
        ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hai.2 hs, mul_le_mul_of_nonneg_left hbi.2 ht]

theorem ci_strict_subset_interior :
    {θ : Θ | ∀ i, loC i θ < θ i ∧ θ i < hiC i θ} ⊆ interior Kbox := by
  have hl : ∀ i : Fin 3, Continuous (fun θ : Θ => loC i θ) := by
    intro i; fin_cases i <;> simp [loC] <;> fun_prop
  have hh : ∀ i : Fin 3, Continuous (fun θ : Θ => hiC i θ) := by
    intro i; fin_cases i <;> simp [hiC] <;> fun_prop
  have hset : {θ : Θ | ∀ i, loC i θ < θ i ∧ θ i < hiC i θ}
      = ⋂ i : Fin 3, ({θ : Θ | loC i θ < θ i} ∩ {θ : Θ | θ i < hiC i θ}) := by
    ext θ
    simp [forall_and]
  have hopen : IsOpen {θ : Θ | ∀ i, loC i θ < θ i ∧ θ i < hiC i θ} := by
    rw [hset]
    refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
    · exact isOpen_lt (hl i) (continuous_apply i)
    · exact isOpen_lt (continuous_apply i) (hh i)
  exact interior_maximal (fun θ h i => ⟨(h i).1.le, (h i).2.le⟩) hopen

theorem ci_kbox_subset_closure : Kbox ⊆ closure KboxQ := by
  have hτ := cid_tau_pos
  have hne : (interior Kbox).Nonempty := by
    refine ⟨![150, -(50 / tauSD), 250 / tauSD ^ 2], ci_strict_subset_interior ?_⟩
    intro i
    fin_cases i
    · simp [loC, hiC, fLo, fHi]; norm_num
    · simp only [loC, hiC]
      simp
      constructor
      · have : 50 / tauSD < 150 / tauSD := div_lt_div_of_pos_right (by norm_num) hτ
        linarith
      · positivity
    · simp only [loC, hiC]
      simp
      constructor
      · positivity
      · have : 0 < 250 / tauSD ^ 2 := by positivity
        have e : 5 * 150 / tauSD ^ 2 = 3 * (250 / tauSD ^ 2) := by ring
        rw [e]; linarith
  have hK : closure (interior Kbox) = Kbox := by
    rw [ci_kbox_convex.closure_interior_eq_closure_of_nonempty_interior hne]
    exact ci_kbox_closed.closure_eq
  have hR : Dense (Set.pi (Set.univ : Set (Fin 3))
      (fun _ => Set.range ((↑) : ℚ → ℝ))) :=
    dense_pi _ (fun _ _ => Rat.denseRange_cast)
  have h1 := hR.open_subset_closure_inter (isOpen_interior (s := Kbox))
  have h2 : interior Kbox ∩ Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ)) ⊆ KboxQ := by
    intro θ hθ
    exact ⟨interior_subset hθ.1, fun i => hθ.2 i (Set.mem_univ i)⟩
  rw [← hK]
  calc closure (interior Kbox)
      ⊆ closure (closure (interior Kbox ∩ Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ)))) :=
        closure_mono h1
    _ = closure (interior Kbox ∩ Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ))) :=
        closure_closure
    _ ⊆ closure KboxQ := closure_mono h2

end GwPaper.Cr

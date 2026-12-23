-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrAnd1
import GwExponent.Algebra.XrBasic
import GwExponent.Algebra.XrResample

/-!
# Anderson reduction: signal on non-positive eigen-directions never helps (package `XrAnderson`)

Source: G1CLASS_S.md sect. 1 (Anderson reduction) and G1CORNER.md sect. 3 (d) (NSD tests), proved here coordinate by
coordinate from `xr_anderson1` (no multi-dimensional Anderson theorem needed).

* `xr_anderson`: `P_m(η ≤ Y) ≤ P_{m⁺}(η ≤ Y)` with `m⁺ = xrMask a m` (signal kept only where `aᵢ > 0`).
* `xr_nsd`: if all `aᵢ ≤ 0` (negative semidefinite form) then `P_m(η ≤ Y) ≤ P₀(η ≤ Y)` for every signal `m`.

Proof plan. `classical`. For `S : Finset ι` let `mS S i = if i ∈ S ∧ a i ≤ 0 then 0 else m i` (a local `let`/private def).
Claim: `gNull {z | η ≤ Y(z + mS S)} ≤ gNull {z | η ≤ Y(z + mS (insert j S))}` for `j ∉ S`.
If `0 < a j` the two signals agree. Else apply `xr_resample j` to both sides; for fixed `z`, by `xrY_update`-type
algebra (`(update z j y + m') = update (z + m') j (y + m' j)` and `xrY_update`) the `y`-sections are
`{y | s ≤ a j (y + mⱼ)²}` resp. `{y | s ≤ a j y²}` with `s = η - xrY a (update (z + m') j 0)` (the second because
`(mS (insert j S)) j = 0`; note `update (z + m'') j 0` does not depend on `m'' j`, so `s` is the same on both sides);
`xr_anderson1 (a j ≤ 0)`, `lintegral_mono`. `Finset.induction_on` from `S = ∅` (`mS ∅ = m`) to `S = univ`
(`mS univ = xrMask a m`: `funext`, `xrMask`, `not_lt`). Conclude with `xrPm_eq` and `ENNReal.toReal_mono`.
`xr_nsd`: `xrMask a m = 0` when all `aᵢ ≤ 0`; `xrPm_zero`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

private instance : IsProbabilityMeasure (gNull ι) := by
  unfold gNull
  infer_instance

/-- The detection event of the test with the signal `m`, as a subset of coordinate space. -/
private def xrEv (a m : ι → ℝ) (η : ℝ) : Set (ι → ℝ) := {z | η ≤ xrY a (z + m)}

private lemma xrEv_meas (a m : ι → ℝ) (η : ℝ) : MeasurableSet (xrEv a m η) := by
  unfold xrEv
  exact measurableSet_le measurable_const
    ((xrY_continuous a).measurable.comp (measurable_id.add_const m))

/-- Removing the signal on one coordinate with `aⱼ ≤ 0` can only increase the detection probability. -/
private lemma xrEv_step [DecidableEq ι] (a m : ι → ℝ) (η : ℝ) (j : ι) (hj : a j ≤ 0) :
    gNull ι (xrEv a m η) ≤ gNull ι (xrEv a (Function.update m j 0) η) := by
  rw [xr_resample j (xrEv_meas a m η), xr_resample j (xrEv_meas a _ η)]
  refine MeasureTheory.lintegral_mono fun z => ?_
  set c := xrY a (Function.update (z + m) j 0) with hc
  have h1 : {y | Function.update z j y ∈ xrEv a m η} = {y | η - c ≤ a j * (y + m j) ^ 2} := by
    ext y
    simp only [xrEv, Set.mem_ofPred_eq]
    have : Function.update z j y + m = Function.update (z + m) j (y + m j) := by
      ext i
      by_cases h : i = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, xrY_update, ← hc]
    constructor <;> intro h <;> linarith
  have h2 : {y | Function.update z j y ∈ xrEv a (Function.update m j 0) η} =
      {y | η - c ≤ a j * y ^ 2} := by
    ext y
    simp only [xrEv, Set.mem_ofPred_eq]
    have : Function.update z j y + Function.update m j 0 = Function.update (z + m) j y := by
      ext i
      by_cases h : i = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, xrY_update, ← hc]
    constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact xr_anderson1 hj _ _

open Classical in
/-- The signal with the coordinates of `S` that have `aᵢ ≤ 0` removed. -/
private noncomputable def mS (a m : ι → ℝ) (S : Finset ι) : ι → ℝ := fun i => if i ∈ S ∧ a i ≤ 0 then 0 else m i

omit [Fintype ι] in
private lemma mS_insert [DecidableEq ι] (a m : ι → ℝ) (S : Finset ι) (j : ι) (hj : j ∉ S) (haj : a j ≤ 0) :
    mS a m (insert j S) = Function.update (mS a m S) j 0 := by
  ext i
  by_cases h : i = j
  · subst h; simp [mS, haj]
  · simp [mS, h]

omit [Fintype ι] in
private lemma mS_insert_pos [DecidableEq ι] (a m : ι → ℝ) (S : Finset ι) (j : ι) (haj : ¬ a j ≤ 0) :
    mS a m (insert j S) = mS a m S := by
  ext i
  by_cases h : i = j
  · subst h; simp [mS, haj]
  · simp [mS, h]

private lemma xrEv_mS_mono (a m : ι → ℝ) (η : ℝ) (S : Finset ι) :
    gNull ι (xrEv a m η) ≤ gNull ι (xrEv a (mS a m S) η) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : mS a m ∅ = m := by ext i; simp [mS]
    rw [this]
  | insert j S hj ih =>
    refine ih.trans ?_
    by_cases haj : a j ≤ 0
    · rw [mS_insert a m S j hj haj]
      exact xrEv_step a _ η j haj
    · rw [mS_insert_pos a m S j haj]

theorem xr_anderson (a m : ι → ℝ) (η : ℝ) : xrPm a m η ≤ xrPm a (xrMask a m) η := by
  have h := xrEv_mS_mono a m η Finset.univ
  have hmask : mS a m Finset.univ = xrMask a m := by
    ext i
    simp only [mS, xrMask, Finset.mem_univ, true_and]
    by_cases h : a i ≤ 0
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  rw [hmask] at h
  rw [xrPm_eq, xrPm_eq]
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) h

theorem xr_nsd (a m : ι → ℝ) (ha : ∀ i, a i ≤ 0) (η : ℝ) : xrPm a m η ≤ xrP0 a η := by
  have hmask : xrMask a m = 0 := by
    ext i
    simp [xrMask, not_lt.mpr (ha i)]
  rw [← xrPm_zero, ← hmask]
  exact xr_anderson a m η

end GwExponent.Algebra

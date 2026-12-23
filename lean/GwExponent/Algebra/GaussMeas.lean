-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Measurability of machine fibres and the affine closure (package `GaussMeas`)

Source: GE.md Thm 3.3 (the decision event is an event of the data) and Thm 4.2 / sect. 4.4 item 2 (the class of
streaming machines is closed under coordinatewise affine maps `y ↦ x'' + √c y`).

Proof plan.
* `pass_fiber_meas`: induction from the right (`List.reverseRecOn`): `pass (L ++ [j]) x s0 = step (pass L x s0) j (x j)`
  (`List.foldl_append`); the fibre is `⋃_{s'} {pass L · s0 = s'} ∩ (fun x => x j)⁻¹' {a | step s' j a = s}`, a finite union
  (`Set.iUnion` over `Fintype St`, `MeasurableSet.iUnion`, `MeasurableSet.inter`, `measurable_pi_apply`).
* `run_eq_pass`: `M.run order p x = M.pass (List.replicate p order).flatten x M.init` (induction on `p`,
  `Function.iterate_succ_apply'`, `List.foldl_append`).
* `accSet_meas`: `accSet = ⋃_{s, accept s} {run = s}`.
* `transcript_fiber_meas`: `H ⁻¹' {t} = ⋂_i {x | H x i = t i}` (`Set.iInter`, `funext_iff`), each by `pass_fiber_meas`.
* `affine_measSteps`: `{a | step s j (x0 j + c a) = s'}` is the preimage of a measurable set under a continuous map
  (`measurable_const.add (measurable_const.mul measurable_id)`).
* `affine_run`: unfold `run`, `pass`; `List.foldl` congruence (`Function.iterate` congruence by induction on `p`).
-/

open MeasureTheory

namespace GwExponent.Algebra

variable {ι St : Type*} [Fintype ι] [Fintype St] [DecidableEq St]

/-- A pass over a concatenation is the second pass started from the state of the first. -/
private lemma pass_append (M : GMachine ι ℝ St) (A B : List ι) (x : ι → ℝ) (s : St) :
    M.pass (A ++ B) x s = M.pass B x (M.pass A x s) := by
  unfold GMachine.pass
  rw [List.foldl_append]

/-- Splitting off the first coordinate: the fibre of a pass over `j :: L` is a finite union over the state
`s'` reached after reading coordinate `j`. -/
private lemma pass_cons_fiber (M : GMachine ι ℝ St) (j : ι) (L : List ι) (s0 s : St) :
    {x : ι → ℝ | M.pass (j :: L) x s0 = s} =
      ⋃ s' : St, {x : ι → ℝ | M.step s0 j (x j) = s'} ∩ {x : ι → ℝ | M.pass L x s' = s} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨M.step s0 j (x j), rfl, by simpa [GMachine.pass, List.foldl_cons] using h⟩
  · rintro ⟨s', hs', hL⟩
    simpa [GMachine.pass, List.foldl_cons, hs'] using hL

/-- Each fibre of a pass (from any start state) is measurable. -/
theorem pass_fiber_meas (M : GMachine ι ℝ St) (hM : M.MeasSteps) (L : List ι) (s0 s : St) :
    MeasurableSet {x : ι → ℝ | M.pass L x s0 = s} := by
  induction L generalizing s0 with
  | nil =>
    have : {x : ι → ℝ | M.pass [] x s0 = s} = if s0 = s then Set.univ else ∅ := by
      ext x
      by_cases h : s0 = s <;> simp [GMachine.pass, h]
    rw [this]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  | cons j L ih =>
    rw [pass_cons_fiber]
    have hj : Measurable (fun x : ι → ℝ => x j) := measurable_pi_apply j
    refine MeasurableSet.iUnion fun s' => MeasurableSet.inter ?_ (ih s')
    exact hj (hM s0 j s')

/-- Running `p` passes is one pass over the concatenated scan order. -/
theorem run_eq_pass (M : GMachine ι ℝ St) (order : List ι) (p : ℕ) (x : ι → ℝ) :
    M.run order p x = M.pass (List.replicate p order).flatten x M.init := by
  induction p with
  | zero => simp [GMachine.run, GMachine.pass]
  | succ p ih =>
    have h1 : (List.replicate (p + 1) order).flatten = (List.replicate p order).flatten ++ order := by
      simp [List.replicate_succ']
    rw [h1, pass_append, ← ih]
    unfold GMachine.run
    rw [Function.iterate_succ_apply']

/-- The acceptance event is a finite union of fibres of the final state. -/
theorem accSet_meas (M : GMachine ι ℝ St) (hM : M.MeasSteps) (order : List ι) (p : ℕ) :
    MeasurableSet (M.accSet order p) := by
  have : M.accSet order p =
      ⋃ s ∈ {s : St | M.accept s = true}, {x : ι → ℝ | M.pass (List.replicate p order).flatten x M.init = s} := by
    ext x
    simp [GMachine.accSet, run_eq_pass]
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable
    (fun s _ => pass_fiber_meas M hM _ M.init s)

/-- A transcript with each entry a machine state after a fixed scan is measurable. -/
theorem transcript_fiber_meas (M : GMachine ι ℝ St) (hM : M.MeasSteps) {n : ℕ}
    (H : (ι → ℝ) → (Fin n → St)) (hH : ∀ i, ∃ L : List ι, ∀ x, H x i = M.pass L x M.init)
    (t : Fin n → St) : MeasurableSet (H ⁻¹' {t}) := by
  choose L hL using hH
  have : H ⁻¹' {t} = ⋂ i : Fin n, {x : ι → ℝ | M.pass (L i) x M.init = t i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff, hL]
  rw [this]
  exact MeasurableSet.iInter fun i => pass_fiber_meas M hM (L i) M.init (t i)

/-- The affine closure has measurable steps: its transition sets are preimages under an affine map. -/
theorem affine_measSteps (M : GMachine ι ℝ St) (hM : M.MeasSteps) (x0 : ι → ℝ) (c : ℝ) :
    (M.affine x0 c).MeasSteps := by
  intro s j s'
  exact (measurable_const.add (measurable_const.mul measurable_id)) (hM s j s')

/-- Running the affine closure on `y` is running `M` on `x0 + c • y`. -/
theorem affine_run (M : GMachine ι ℝ St) (x0 : ι → ℝ) (c : ℝ) (order : List ι) (p : ℕ) (y : ι → ℝ) :
    (M.affine x0 c).run order p y = M.run order p (fun j => x0 j + c * y j) := by
  have hp : (M.affine x0 c).pass order y = M.pass order (fun j => x0 j + c * y j) := by
    funext s
    rfl
  unfold GMachine.run
  rw [hp]
  rfl

end GwExponent.Algebra

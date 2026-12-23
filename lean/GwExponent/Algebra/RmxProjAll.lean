-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: projecting every mode gives a rank-one tensor (package 3)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (ii): `f_hat := (⊗_C P_C) f` is a single product along the cells.
In the mode model: applying `rmxMode c (a c)` for all cells (any order, each once) gives `⟨⊗ a, T⟩ · ⊗ a`.

## Proof plan
* `rmxProjList_formula` (induction on `l`, using `Nodup`): for `l = c :: l'` with `c ∉ l'`,
  `P_c G x = a c (x c) * ∑ v, a c v * G (update x c v)` with `G = rmxProjList a l' T` given by the induction hypothesis.
  For `c' ∈ l'`: `(update x c v) c' = x c'` (`Function.update_of_ne`), so the prefactor `∏_{c' ∈ l'} a c' (x c')` comes out.
  The filter set for `update x c v` and `l'` equals `{y | (∀ j ∉ c :: l', y j = x j) ∧ y c = v}`; so
  `∑ v, a c v * ∑_{y : agree off l' with update x c v} (∏_{l'} a (y ·)) T y = ∑_{y : agree off c :: l'} a c (y c) * (∏_{l'} ...) T y`
  (`Finset.sum_comm`/`Finset.sum_fiberwise` over `y ↦ y c`). `List.toFinset_cons`, `Finset.prod_insert` (`c ∉ l'.toFinset`).
* `rmxProjList_all`: the formula with `l.toFinset = univ` (`hall`) and the filter equal to `univ` (the condition
  `∀ j ∉ l, ...` is vacuous); compare with `rmxRankOneProj` (`mul_comm`).
* `rmxIsRankOne_rankOneProj`: `⟨∑ y, (∏ c, a c (y c)) * T y, a, rfl⟩`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]

omit [Fintype ι] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- Fibre description: agreeing with `update x c v` off `l` is the same as agreeing with `x` off `c :: l`
and having value `v` at `c` (for `c ∉ l`). -/
private lemma rmxFiber_iff (x : ∀ j, V j) (c : ι) (l : List ι) (hc : c ∉ l) (v : V c) (z : ∀ j, V j) :
    (∀ j, j ∉ l → z j = Function.update x c v j) ↔ ((∀ j, j ∉ c :: l → z j = x j) ∧ z c = v) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hjc : j ≠ c := fun e => hj (e ▸ List.mem_cons_self)
      have hjl : j ∉ l := fun m => hj (List.mem_cons_of_mem c m)
      rw [h j hjl, Function.update_of_ne hjc]
    · have := h c hc
      rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hjc : j = c
    · subst hjc
      rw [Function.update_self]
      exact h2
    · rw [Function.update_of_ne hjc, h1 j (by simp [hjc, hj])]

theorem rmxProjList_formula (a : ∀ c, V c → ℝ) (l : List ι) (hl : l.Nodup) (T : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    rmxProjList a l T x = (∏ c ∈ l.toFinset, a c (x c)) *
      ∑ y ∈ univ.filter (fun y : ∀ j, V j => ∀ j, j ∉ l → y j = x j), (∏ c ∈ l.toFinset, a c (y c)) * T y := by
  induction l generalizing x with
  | nil =>
    have hS : (univ.filter (fun y : ∀ j, V j => ∀ j, j ∉ ([] : List ι) → y j = x j)) = {x} := by
      ext y
      simp [funext_iff]
    rw [show rmxProjList a [] T x = T x from rfl, hS]
    simp
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hc, hl⟩ := hl
    have hcF : c ∉ l.toFinset := by simpa using hc
    -- the prefactor of the cell `c` in the product over `c :: l`
    have hprod : ∀ z : ∀ j, V j, (∏ c' ∈ (c :: l).toFinset, a c' (z c')) =
        a c (z c) * ∏ c' ∈ l.toFinset, a c' (z c') := by
      intro z
      rw [List.toFinset_cons, Finset.prod_insert hcF]
    -- the induction hypothesis at the points `update x c v`
    have hG : ∀ v : V c, rmxProjList a l T (Function.update x c v) =
        (∏ c' ∈ l.toFinset, a c' (x c')) * ∑ z ∈ univ.filter (fun z : (∀ j, V j) => ∀ j, j ∉ l → z j = Function.update x c v j),
          (∏ c' ∈ l.toFinset, a c' (z c')) * T z := by
      intro v
      rw [ih hl (Function.update x c v)]
      congr 1
      apply Finset.prod_congr rfl
      intro c' hc'
      have hne : c' ≠ c := fun h => hcF (h ▸ hc')
      rw [Function.update_of_ne hne]
    -- the sum over the cell `c`: regroup the outer sum over `v` by the value `z c = v`
    have hfib : ∑ v : V c, a c v * ∑ z ∈ univ.filter (fun z : (∀ j, V j) => ∀ j, j ∉ l → z j = Function.update x c v j),
          (∏ c' ∈ l.toFinset, a c' (z c')) * T z
        = ∑ z ∈ univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j), a c (z c) * ((∏ c' ∈ l.toFinset, a c' (z c')) * T z) := by
      rw [← Finset.sum_fiberwise (univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j)) (fun z : (∀ j, V j) => z c)
        (fun z => a c (z c) * ((∏ c' ∈ l.toFinset, a c' (z c')) * T z))]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      have hfilt : univ.filter (fun z : (∀ j, V j) => ∀ j, j ∉ l → z j = Function.update x c v j) =
          (univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j)).filter (fun z : (∀ j, V j) => z c = v) := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro z _
        exact rmxFiber_iff x c l hc v z
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.1 hz).2]
    have key : ∑ v : V c, a c v * ((∏ c' ∈ l.toFinset, a c' (x c')) * ∑ z ∈ univ.filter (fun z : (∀ j, V j) => ∀ j, j ∉ l → z j = Function.update x c v j),
          (∏ c' ∈ l.toFinset, a c' (z c')) * T z)
        = (∏ c' ∈ l.toFinset, a c' (x c')) * ∑ z ∈ univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j),
          a c (z c) * ((∏ c' ∈ l.toFinset, a c' (z c')) * T z) := by
      rw [← hfib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    have hR : ∑ y ∈ univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j),
          (a c (y c) * ∏ c' ∈ l.toFinset, a c' (y c')) * T y
        = ∑ z ∈ univ.filter (fun y : (∀ j, V j) => ∀ j, j ∉ c :: l → y j = x j),
          a c (z c) * ((∏ c' ∈ l.toFinset, a c' (z c')) * T z) :=
      Finset.sum_congr rfl (fun y _ => by ring)
    simp only [rmxProjList, rmxMode, hG, hprod]
    rw [hR, mul_assoc, ← key]

theorem rmxProjList_all (a : ∀ c, V c → ℝ) (l : List ι) (hl : l.Nodup) (hall : ∀ c, c ∈ l)
    (T : (∀ j, V j) → ℝ) : rmxProjList a l T = rmxRankOneProj a T := by
  funext x
  have htf : l.toFinset = univ := by
    ext c
    simp [hall c]
  have hfil : univ.filter (fun y : ∀ j, V j => ∀ j, j ∉ l → y j = x j) = univ := by
    ext y
    simp [hall]
  rw [rmxProjList_formula a l hl T x, htf, hfil]
  unfold rmxRankOneProj
  ring

omit [∀ c, DecidableEq (V c)] in
theorem rmxIsRankOne_rankOneProj (a : ∀ c, V c → ℝ) (T : (∀ j, V j) → ℝ) :
    rmxIsRankOne (rmxRankOneProj a T) := by
  exact ⟨_, a, rfl⟩

end GwExponent.Algebra

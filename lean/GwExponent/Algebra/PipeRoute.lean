-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs

/-!
# Routed banks: the first passing test lies on the fail-assumed list (package `PipeRoute`)

Source: COMPOSE.md Def. 1.4 and the proof of Thm 2.1 ("let j* be the first [passing test]. Every earlier
evaluated test returned 0, so the evaluated sequence up to j* is a prefix of J0(M, U)").

Statements (all for every fuel `N` and history `bs`).
* `pass_mem_failList`: if some executed test passes, then some `j ∈ failList R o N bs` has `T j ω = true`.
* `runList_fst_of_noPass`: if no executed test passes, the executed tests are exactly the fail-assumed list.
* `runList_fst_nonadaptive`: if the router ignores the results (`R o bs` depends on `bs` only through its
  length), the executed tests are the fail-assumed list, whatever the results.

Proof plan. Induction on `N` generalising `bs` (`runList`, `failList` unfold by `simp only [runList, failList]`;
case split on `R o bs`).
* `pass_mem_failList`: `R o bs = some j`. If `T j ω = true`, `j` is the head of `failList`. Otherwise the
  recursive calls of `runList` and `failList` use the same history `bs ++ [false]`; apply the induction
  hypothesis and `List.mem_cons_of_mem`.
* `runList_fst_of_noPass`: no pass forces `T j ω = false` at the head (`List.any_cons`, `Bool.or_eq_false_iff`),
  so both recursions use `bs ++ [false]`.
* `runList_fst_nonadaptive`: prove the stronger claim for two histories of equal length,
  `(runList R T o ω N bs).map Prod.fst = failList R o N bs'` when `bs.length = bs'.length`
  (`List.length_append`), then specialise `bs' = bs`.
-/

open Finset

namespace GwExponent.Algebra

variable {J O Ω : Type*}

theorem pass_mem_failList (R : O → List Bool → Option J) (T : J → Ω → Bool) (o : O) (ω : Ω) :
    ∀ (N : ℕ) (bs : List Bool), (runList R T o ω N bs).any (fun p => p.2) = true →
      ∃ j ∈ failList R o N bs, T j ω = true := by
  intro N
  induction N with
  | zero =>
    intro bs h
    simp [runList] at h
  | succ k ih =>
    intro bs h
    cases hR : R o bs with
    | none => simp [runList, hR] at h
    | some j =>
      simp only [runList, failList, hR, List.any_cons, Bool.or_eq_true] at h ⊢
      by_cases hT : T j ω = true
      · exact ⟨j, by simp, hT⟩
      · have hF : T j ω = false := by simpa using hT
        rw [hF] at h
        obtain ⟨j', hj', hT'⟩ := ih (bs ++ [false]) (by simpa using h)
        exact ⟨j', List.mem_cons_of_mem _ hj', hT'⟩

theorem runList_fst_of_noPass (R : O → List Bool → Option J) (T : J → Ω → Bool) (o : O) (ω : Ω) :
    ∀ (N : ℕ) (bs : List Bool), (runList R T o ω N bs).any (fun p => p.2) = false →
      (runList R T o ω N bs).map Prod.fst = failList R o N bs := by
  intro N
  induction N with
  | zero => intro bs _; simp [runList, failList]
  | succ k ih =>
    intro bs h
    cases hR : R o bs with
    | none => simp [runList, failList, hR]
    | some j =>
      have h' : (T j ω || (runList R T o ω k (bs ++ [T j ω])).any (fun p => p.2)) = false := by
        simpa only [runList, hR, List.any_cons] using h
      rw [Bool.or_eq_false_iff] at h'
      obtain ⟨h1, h2⟩ := h'
      have := ih (bs ++ [T j ω]) h2
      rw [h1] at this
      simp only [runList, failList, hR, List.map_cons, h1]
      rw [this]

theorem runList_fst_nonadaptive (R : O → List Bool → Option J) (T : J → Ω → Bool) (o : O) (ω : Ω)
    (hna : ∀ bs bs' : List Bool, bs.length = bs'.length → R o bs = R o bs') :
    ∀ (N : ℕ) (bs : List Bool), (runList R T o ω N bs).map Prod.fst = failList R o N bs := by
  have key : ∀ (N : ℕ) (bs bs' : List Bool), bs.length = bs'.length →
      (runList R T o ω N bs).map Prod.fst = failList R o N bs' := by
    intro N
    induction N with
    | zero => intro bs bs' _; simp [runList, failList]
    | succ k ih =>
      intro bs bs' hlen
      have hR := hna bs bs' hlen
      cases hR' : R o bs' with
      | none => simp [runList, failList, hR, hR']
      | some j =>
        simp only [runList, failList, hR, hR']
        rw [List.map_cons]
        congr 1
        exact ih _ _ (by simp [hlen])
  intro N bs
  exact key N bs bs rfl

end GwExponent.Algebra

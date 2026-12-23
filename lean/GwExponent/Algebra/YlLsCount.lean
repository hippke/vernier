-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsLocal

/-!
# Local-access systems: halting and crossing bookkeeping (package `YlLsCount`)

Statements (for a configuration `c` whose run halts, `hh : ∃ t, hlt (run c t).1 = true`; `P t := crossB c t = true`).
* `yl_hlt_stable`: once halted the configuration is fixed: `hlt (run c t).1 → t ≤ u → run c u = run c t`.
* `yl_haltT_spec`: `hlt (run c (haltT c)).1 = true` and `hlt (run c t).1 = false` for `t < haltT c`.
* `yl_cross_lt`: a crossing happens before halting: `P t → t < haltT c`.
* `yl_count_after`: `Nat.count P t = nCross c` for `t ≥ haltT c`.
* `yl_crossTime_spec`: for `i < nCross c`: `P (crossTime c i)`, `Nat.count P (crossTime c i) = i`,
  `crossTime c i < haltT c`, and there is no crossing in `[segStart c i, crossTime c i)`.
* `yl_crossTime_eq`: `P t → Nat.count P t = i → crossTime c i = t` (this is `Nat.nth_count`).
* `yl_last_seg`: no crossing at times `≥ segStart c (nCross c)`, and `segStart c (nCross c) ≤ haltT c`.
* `yl_pty_const`: no crossing in `[t, u)` and `t ≤ u` imply `pty (run c u).1 = pty (run c t).1`.

Proof plan.
* `yl_hlt_stable`: induction on `u - t`, `yl_run_succ`, `gstep` with `if_pos`.
* `yl_haltT_spec`: `haltT` is `Nat.find hh` (`dif_pos`, `open Classical`); `Nat.find_spec`, `Nat.find_min`.
* `yl_cross_lt`: if `t ≥ haltT c` the control at `t` is halted (`yl_hlt_stable`), so `crossB c t = false`
  (`crossB`, `Bool.not_true`, `Bool.false_and`).
* `yl_count_after`: `Nat.count_add` / induction with `Nat.count_succ`: no crossing at times `≥ haltT c`.
* `yl_crossTime_spec`: the crossing set is finite (contained in `range (haltT c)`), of size
  `Nat.count P (haltT c) = nCross c` (`Nat.count_eq_card_filter_range`). For `i < nCross c`:
  `Nat.nth_mem_of_lt_card` / `Nat.nth_mem` and `Nat.count_nth` (hypothesis `∀ hf, i < hf.toFinset.card`, obtained from
  `Nat.count_eq_card_filter_range` and `Set.Finite.toFinset` of the filter). `crossTime c i < haltT c` by `yl_cross_lt`.
  No crossing in `[segStart, crossTime)`: for `i = 0`, a crossing at `t < crossTime c 0` would give
  `Nat.count P (t+1) ≥ 1` but `Nat.count P (crossTime c 0) = 0` (`Nat.count_monotone`, `Nat.count_succ`); for `i > 0`,
  a crossing strictly between `crossTime c (i-1)` and `crossTime c i` gives `count ≥ i + 1` at `crossTime c i` likewise.
* `yl_crossTime_eq`: `Nat.nth_count`.
* `yl_last_seg`: a crossing at `t ≥ segStart c (nCross c)` would make `Nat.count P (haltT c) ≥ nCross c + 1`.
  `segStart ≤ haltT`: `crossTime c (nCross c - 1) < haltT c`.
* `yl_pty_const`: induction on `u`; at a non-crossing step either the control is halted (then `run` is fixed,
  `yl_hlt_stable` with one step) or the party does not change (`crossB`, `decide_eq_false_iff_not`, `not_not`).
-/

open Finset

namespace GwExponent.Algebra

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

/-- A halted configuration is a fixed point of `gstep`. -/
private lemma gstep_of_hlt (c : K × (κ → L)) (h : S.hlt c.1 = true) : S.gstep c = c := by
  simp [YlLocSys.gstep, h]

theorem yl_hlt_stable (c : K × (κ → L)) {t u : ℕ} (h : S.hlt (S.run c t).1 = true) (htu : t ≤ u) :
    S.run c u = S.run c t := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [S.yl_run_succ, ih]
    exact S.gstep_of_hlt _ h

theorem yl_haltT_spec (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) :
    S.hlt (S.run c (S.haltT c)).1 = true ∧ ∀ t < S.haltT c, S.hlt (S.run c t).1 = false := by
  classical
  have e : S.haltT c = Nat.find hh := by simp [YlLocSys.haltT, hh]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [e]; exact Nat.find_spec hh
  · rw [e] at ht
    simpa using Nat.find_min hh ht

theorem yl_cross_lt (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) {t : ℕ}
    (ht : S.crossB c t = true) : t < S.haltT c := by
  by_contra hge
  rw [not_lt] at hge
  have h1 := (S.yl_haltT_spec c hh).1
  have h2 : S.hlt (S.run c t).1 = true := by rw [S.yl_hlt_stable c h1 hge]; exact h1
  simp [YlLocSys.crossB, h2] at ht

/-- No crossing at times `≥ haltT c`. -/
private lemma crossB_false_of_ge (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) {t : ℕ}
    (ht : S.haltT c ≤ t) : S.crossB c t = false := by
  by_contra h
  exact absurd (S.yl_cross_lt c hh (by simpa using h)) (not_lt.2 ht)

theorem yl_count_after (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) {t : ℕ}
    (ht : S.haltT c ≤ t) : Nat.count (fun v => S.crossB c v = true) t = S.nCross c := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [Nat.count_succ, ih, S.crossB_false_of_ge c hh ht]
    simp

/-- The number of crossings is at most the cardinality of the (finite) crossing set. -/
private lemma nCross_le_card (c : K × (κ → L))
    (hf : (Set.ofPred (fun v => S.crossB c v = true)).Finite) :
    S.nCross c ≤ hf.toFinset.card :=
  Nat.count_le_card hf _

theorem yl_crossTime_spec (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) {i : ℕ}
    (hi : i < S.nCross c) :
    S.crossB c (S.crossTime c i) = true ∧
      Nat.count (fun v => S.crossB c v = true) (S.crossTime c i) = i ∧
      S.crossTime c i < S.haltT c ∧
      S.segStart c i ≤ S.crossTime c i ∧
      ∀ v, S.segStart c i ≤ v → v < S.crossTime c i → S.crossB c v = false := by
  have hcard : ∀ hf : (Set.ofPred (fun v => S.crossB c v = true)).Finite,
      i < hf.toFinset.card := fun hf => hi.trans_le (S.nCross_le_card c hf)
  have hmem : S.crossB c (S.crossTime c i) = true := Nat.nth_mem _ hcard
  have hcnt : Nat.count (fun v => S.crossB c v = true) (S.crossTime c i) = i :=
    Nat.count_nth hcard
  have hlt : S.crossTime c i < S.haltT c := Nat.nth_lt_of_lt_count hi
  refine ⟨hmem, hcnt, hlt, ?_, ?_⟩
  · unfold YlLocSys.segStart
    split_ifs with h0
    · exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact Nat.nth_lt_nth' (Nat.lt_succ_self j) hcard
  · intro v hv hvt
    by_contra hne
    have hP : S.crossB c v = true := by simpa using hne
    have hge : i ≤ Nat.count (fun v => S.crossB c v = true) v := by
      unfold YlLocSys.segStart at hv
      split_ifs at hv with h0
      · omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hv
        have hcard' : ∀ hf : (Set.ofPred (fun v => S.crossB c v = true)).Finite,
            j < hf.toFinset.card := fun hf => (Nat.lt_succ_self j).trans (hcard hf)
        have := Nat.count_nth_succ (p := fun v => S.crossB c v = true) hcard'
        have hm := Nat.count_monotone (fun v => S.crossB c v = true) hv
        simp only [YlLocSys.crossTime] at hm ⊢
        omega
    have h1 : Nat.count (fun v => S.crossB c v = true) (v + 1) ≤
        Nat.count (fun v => S.crossB c v = true) (S.crossTime c i) :=
      Nat.count_monotone _ hvt
    rw [Nat.count_succ] at h1
    simp [hP] at h1
    omega

theorem yl_crossTime_eq (c : K × (κ → L)) {t i : ℕ} (ht : S.crossB c t = true)
    (hc : Nat.count (fun v => S.crossB c v = true) t = i) : S.crossTime c i = t := by
  subst hc
  exact Nat.nth_count ht

theorem yl_last_seg (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) :
    S.segStart c (S.nCross c) ≤ S.haltT c ∧
      ∀ v, S.segStart c (S.nCross c) ≤ v → S.crossB c v = false := by
  have hseg : ∀ hf : (Set.ofPred (fun v => S.crossB c v = true)).Finite, ∀ j, j < S.nCross c →
      j < hf.toFinset.card := fun hf j hj => hj.trans_le (S.nCross_le_card c hf)
  have hle : S.segStart c (S.nCross c) ≤ S.haltT c := by
    unfold YlLocSys.segStart
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (S.yl_crossTime_spec c hh (i := S.nCross c - 1) (by omega)).2.2.1
  refine ⟨hle, fun v hv => ?_⟩
  by_contra hne
  have hP : S.crossB c v = true := by simpa using hne
  have hvlt := S.yl_cross_lt c hh hP
  have hge : S.nCross c ≤ Nat.count (fun v => S.crossB c v = true) v := by
    unfold YlLocSys.segStart at hv
    split_ifs at hv with h0
    · omega
    · have hspec := S.yl_crossTime_spec c hh (i := S.nCross c - 1) (by omega)
      have hcard' : ∀ hf : (Set.ofPred (fun v => S.crossB c v = true)).Finite,
          S.nCross c - 1 < hf.toFinset.card := fun hf => hseg hf _ (by omega)
      have := Nat.count_nth_succ (p := fun v => S.crossB c v = true) hcard'
      have hm := Nat.count_monotone (fun v => S.crossB c v = true) hv
      simp only [YlLocSys.crossTime] at hm
      have e : S.nCross c - 1 + 1 = S.nCross c := by omega
      rw [e] at this
      omega
  have h1 : Nat.count (fun v => S.crossB c v = true) (v + 1) ≤
      Nat.count (fun v => S.crossB c v = true) (S.haltT c) :=
    Nat.count_monotone _ hvlt
  rw [Nat.count_succ] at h1
  simp [hP] at h1
  have : Nat.count (fun v => S.crossB c v = true) (S.haltT c) = S.nCross c := rfl
  omega

theorem yl_pty_const (c : K × (κ → L)) {t u : ℕ} (htu : t ≤ u)
    (h : ∀ v, t ≤ v → v < u → S.crossB c v = false) :
    S.pty (S.run c u).1 = S.pty (S.run c t).1 := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have ih := ih fun v hv hvu => h v hv (Nat.lt_succ_of_lt hvu)
    have hu' := h u hu (Nat.lt_succ_self u)
    rw [← ih]
    by_cases hl : S.hlt (S.run c u).1 = true
    · rw [S.yl_run_succ, S.gstep_of_hlt _ hl]
    · have hl' : S.hlt (S.run c u).1 = false := by simpa using hl
      simp only [YlLocSys.crossB, hl', Bool.not_false, Bool.true_and, decide_eq_false_iff_not,
        not_not] at hu'
      exact hu'

end YlLocSys

end GwExponent.Algebra

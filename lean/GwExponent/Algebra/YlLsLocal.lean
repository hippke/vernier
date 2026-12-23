-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# Local-access systems: a run that stays in one party only uses that party's memory (package `YlLsLocal`)

Source: LOCALITY.md sect. 1: "While in that interval the head's work can be simulated by the party with no messages."

Statements (`S : YlLocSys K κ L Msg`, configurations `c = (control, memories)`).
* `yl_run_zero`, `yl_run_succ`, `yl_run_add`: `run c 0 = c`, `run c (t+1) = gstep (run c t)`,
  `run (run c t) u = run c (t + u)`; `yl_crossB_add`: `crossB (run c t) u = crossB c (t + u)`.
* `yl_gstep_eq`: `gstep c = ((lstep (k, σ π)).1, update σ π (lstep (k, σ π)).2)` with `π = pty k` (also when halted).
* `yl_run_local`: if the party of the control is `π` at all times `v < u`, then
  `run c u = ((lstep^[u] (k, σ π)).1, update σ π (lstep^[u] (k, σ π)).2)`.
* `yl_run_transfer`: two configurations with the same control `k` and the same memory of `π = pty k`: if the run of
  the first stays in `π` for `v < u`, the controls of both runs agree at all times `v ≤ u`, and the second
  configuration's memories at time `u` are its initial ones with the memory of `π` replaced by the first run's.

Proof plan.
* `yl_run_zero`/`yl_run_succ`/`yl_run_add`: `Function.iterate_zero`, `Function.iterate_succ_apply'`,
  `Function.iterate_add_apply` (note `run c (t + u) = gstep^[u] (gstep^[t] c)`: use `add_comm` and
  `Function.iterate_add_apply`). `yl_crossB_add`: unfold `crossB`, rewrite with `yl_run_add` (and `add_assoc`).
* `yl_gstep_eq`: unfold `gstep`, `lstep`; `split_ifs`; halted case `Function.update_eq_self`.
* `yl_run_local`: induction on `u`. Step: `run c (u+1) = gstep (run c u)`; by IH `run c u = (k_u, update σ π l_u)`;
  the party of `k_u` is `π` (hypothesis at `v = u`), so `(update σ π l_u) π = l_u` (`Function.update_self`) and
  `yl_gstep_eq` gives `(lstep (k_u, l_u)).1` and `update (update σ π l_u) π _ = update σ π _`
  (`Function.update_idem`); `Function.iterate_succ_apply'`.
* `yl_run_transfer`: apply `yl_run_local` to `c` and `u`; for `c'` prove by induction on `v ≤ u` that
  `run c' v = ((lstep^[v] (k, c.2 π)).1, update c'.2 π (lstep^[v] (k, c.2 π)).2)` (same induction as `yl_run_local`,
  the party of the control at time `v < u` is `π` because it equals the control of `c`'s run, which is in `π`;
  the start memories agree by `hl`). Then compare the two closed forms (`Function.update_self` for the memory of `π`).
-/

open Finset

namespace GwExponent.Algebra

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

theorem yl_run_zero (c : K × (κ → L)) : S.run c 0 = c := by
  simp [run]

theorem yl_run_succ (c : K × (κ → L)) (t : ℕ) : S.run c (t + 1) = S.gstep (S.run c t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

theorem yl_run_add (c : K × (κ → L)) (t u : ℕ) : S.run (S.run c t) u = S.run c (t + u) := by
  unfold run
  rw [add_comm t u, Function.iterate_add_apply]

theorem yl_crossB_add (c : K × (κ → L)) (t u : ℕ) : S.crossB (S.run c t) u = S.crossB c (t + u) := by
  unfold crossB
  simp only [yl_run_add, add_assoc]

theorem yl_gstep_eq (c : K × (κ → L)) :
    S.gstep c = ((S.lstep (c.1, c.2 (S.pty c.1))).1,
      Function.update c.2 (S.pty c.1) (S.lstep (c.1, c.2 (S.pty c.1))).2) := by
  unfold gstep lstep
  by_cases h : S.hlt c.1 <;> simp [h]

theorem yl_run_local (c : K × (κ → L)) (π : κ) (u : ℕ) (hπ : ∀ v < u, S.pty (S.run c v).1 = π) :
    S.run c u = ((S.lstep^[u] (c.1, c.2 π)).1, Function.update c.2 π (S.lstep^[u] (c.1, c.2 π)).2) := by
  induction u with
  | zero => simp [yl_run_zero]
  | succ u ih =>
    have hu : S.pty (S.run c u).1 = π := hπ u (Nat.lt_succ_self u)
    have ih' := ih (fun v hv => hπ v (Nat.lt_succ_of_lt hv))
    have hk : S.pty (S.lstep^[u] (c.1, c.2 π)).1 = π := by
      rw [ih'] at hu
      exact hu
    rw [yl_run_succ, ih', yl_gstep_eq]
    dsimp only
    rw [hk, Function.update_self, Function.update_idem, Function.iterate_succ_apply']

theorem yl_run_transfer (c c' : K × (κ → L)) (hk : c'.1 = c.1) (hl : c'.2 (S.pty c.1) = c.2 (S.pty c.1))
    (u : ℕ) (hπ : ∀ v < u, S.pty (S.run c v).1 = S.pty c.1) :
    (∀ v ≤ u, (S.run c' v).1 = (S.run c v).1) ∧
      (S.run c' u).2 = Function.update c'.2 (S.pty c.1) ((S.run c u).2 (S.pty c.1)) := by
  have key : ∀ v, v ≤ u → S.run c' v = ((S.lstep^[v] (c.1, c.2 (S.pty c.1))).1,
      Function.update c'.2 (S.pty c.1) (S.lstep^[v] (c.1, c.2 (S.pty c.1))).2) := by
    intro v
    induction v with
    | zero =>
      intro _
      simp only [yl_run_zero, Function.iterate_zero_apply]
      rw [← hl, Function.update_eq_self]
      exact Prod.ext hk rfl
    | succ v ih =>
      intro hv
      have ihv := ih (Nat.le_of_succ_le hv)
      have hkv : S.pty (S.run c v).1 = S.pty c.1 := hπ v (by omega)
      have hloc := S.yl_run_local c (S.pty c.1) v (fun w hw => hπ w (by omega))
      have hk' : S.pty (S.lstep^[v] (c.1, c.2 (S.pty c.1))).1 = S.pty c.1 := by
        rw [hloc] at hkv
        exact hkv
      rw [yl_run_succ, ihv, yl_gstep_eq]
      dsimp only
      rw [hk', Function.update_self, Function.update_idem, Function.iterate_succ_apply']
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [key v hv, S.yl_run_local c (S.pty c.1) v (fun w hw => hπ w (by omega))]
  · rw [key u le_rfl, S.yl_run_local c (S.pty c.1) u hπ]
    simp

end YlLocSys

end GwExponent.Algebra

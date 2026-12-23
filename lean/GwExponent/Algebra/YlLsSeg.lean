-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsCount

/-!
# Local-access systems: transferring one segment between runs (package `YlLsSeg`)

Source: LOCALITY.md sect. 1 ("A crossing requires the state, direction and a continuation bit").

A segment is the stretch of a run between two crossings; during it the control stays in one party `π`. If two
configurations `c, c'` have the same control and the same memory of `π = pty k`, their segments are identical.

Statements.
* `yl_seg_cross` (segment ending with a crossing at offset `u`): `c'` has no crossing before `u`, a crossing at `u`,
  the same controls at `u` and `u + 1`, and after the crossing `c'`'s memories are its initial ones with the memory
  of `π` replaced by `c`'s; likewise `c`'s own memories off `π` are unchanged.
* `yl_seg_halt` (segment ending by halting at offset `u`, no crossing ever): `c'` has no crossing ever, is halted at
  `u` and has the same control there.

Proof plan.
* `yl_seg_cross`: by `yl_pty_const` (no crossing in `[0, v)`, `v ≤ u`) the party of `c`'s control is `π` at all
  `v ≤ u` (`yl_run_zero`). Apply `yl_run_transfer` with `u + 1` (hypothesis for `v < u + 1`): the controls agree for
  `v ≤ u + 1`, hence `crossB c' v = crossB c v` for `v ≤ u` (`crossB` only reads the controls at `v` and `v + 1`;
  `congrArg`, `simp only [YlLocSys.crossB]` and rewrite). The memory statement for `c'` is the second part of
  `yl_run_transfer`; for `c` use `yl_run_transfer c c` (or `yl_run_local`) and `Function.update` with the memory of
  `π` at time `u + 1`.
* `yl_seg_halt`: `yl_pty_const` for every `v` gives the party `π` at all times; `yl_run_transfer` with `u' = max u v + 1`
  for each `v` gives equal controls at every time, so `crossB c' v = crossB c v = false` and the control at `u` agrees
  (halting is a property of the control).
-/

open Finset

namespace GwExponent.Algebra

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

/-- If the two configurations have the same party-positions up to time `m`, the crossing bits at `v`
(with `v + 1 ≤ m`) agree. -/
private theorem crossB_congr_le (c c' : K × (κ → L)) (m v : ℕ)
    (h : ∀ w ≤ m, (S.run c' w).1 = (S.run c w).1) (hv : v + 1 ≤ m) :
    S.crossB c' v = S.crossB c v := by
  have h1 := h v (by omega)
  have h2 := h (v + 1) hv
  unfold crossB
  rw [h1, h2]

theorem yl_seg_cross (c c' : K × (κ → L)) (hk : c'.1 = c.1) (hl : c'.2 (S.pty c.1) = c.2 (S.pty c.1))
    (u : ℕ) (hno : ∀ v < u, S.crossB c v = false) (hcr : S.crossB c u = true) :
    (∀ v < u, S.crossB c' v = false) ∧ S.crossB c' u = true ∧
      (S.run c' u).1 = (S.run c u).1 ∧ (S.run c' (u + 1)).1 = (S.run c (u + 1)).1 ∧
      S.pty (S.run c u).1 = S.pty c.1 ∧
      (S.run c' (u + 1)).2 = Function.update c'.2 (S.pty c.1) ((S.run c (u + 1)).2 (S.pty c.1)) ∧
      (S.run c (u + 1)).2 = Function.update c.2 (S.pty c.1) ((S.run c (u + 1)).2 (S.pty c.1)) := by
  -- the party of `c` is `π` at all times `v ≤ u`, since there is no crossing before `u`
  have hπ : ∀ v < u + 1, S.pty (S.run c v).1 = S.pty c.1 := fun v hv => by
    have h0 := S.yl_pty_const c (t := 0) (u := v) (Nat.zero_le v) (fun w _ hw => hno w (by omega))
    rwa [S.yl_run_zero] at h0
  obtain ⟨ha, hb⟩ := S.yl_run_transfer c c' hk hl (u + 1) hπ
  have ha' : ∀ w ≤ u + 1, (S.run c' w).1 = (S.run c w).1 := fun w hw => ha w hw
  refine ⟨fun v hv => ?_, ?_, ?_, ?_, hπ u (Nat.lt_succ_self u), hb, ?_⟩
  · rw [S.crossB_congr_le c c' (u + 1) v ha' (by omega)]
    exact hno v hv
  · rw [S.crossB_congr_le c c' (u + 1) u ha' (by omega)]
    exact hcr
  · exact ha u (by omega)
  · exact ha (u + 1) le_rfl
  · exact (S.yl_run_transfer c c rfl rfl (u + 1) hπ).2

theorem yl_seg_halt (c c' : K × (κ → L)) (hk : c'.1 = c.1) (hl : c'.2 (S.pty c.1) = c.2 (S.pty c.1))
    (u : ℕ) (hno : ∀ v, S.crossB c v = false) (hh : S.hlt (S.run c u).1 = true) :
    (∀ v, S.crossB c' v = false) ∧ S.hlt (S.run c' u).1 = true ∧ (S.run c' u).1 = (S.run c u).1 := by
  -- the party of `c` is `π` at all times, since there is no crossing ever
  have hπ : ∀ w, S.pty (S.run c w).1 = S.pty c.1 := fun w => by
    have h0 := S.yl_pty_const c (t := 0) (u := w) (Nat.zero_le w) (fun v _ _ => hno v)
    rwa [S.yl_run_zero] at h0
  -- so the two runs have the same controls at all times
  have ha : ∀ w, (S.run c' w).1 = (S.run c w).1 := fun w =>
    (S.yl_run_transfer c c' hk hl w (fun v _ => hπ v)).1 w le_rfl
  have hc : ∀ v, S.crossB c' v = S.crossB c v := fun v =>
    S.crossB_congr_le c c' (v + 1) v (fun w _ => ha w) le_rfl
  refine ⟨fun v => ?_, ?_, ha u⟩
  · rw [hc v]
    exact hno v
  · rw [ha u]
    exact hh

end YlLocSys

end GwExponent.Algebra

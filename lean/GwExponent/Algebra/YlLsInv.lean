-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsSeg

/-!
# Local-access systems: the segment invariant of the cut-and-paste argument (package `YlLsInv`)

Source: LOCALITY.md sect. 1 ("Each interval is a party, storing its entire tape contents. While in that interval the
head's work can be simulated by the party with no messages. A crossing requires the state, direction ..."). This is
the classical crossing-sequence (cut-and-paste) argument in the language of rectangles.

Setting: `x, y` with equal transcripts (budget `C`), `z = ylMix blk b x y` (block `b` from `y`, the rest from `x`);
`cx = (k0, σ0 x)` etc. The memories of the start configurations are block-local (`hloc`), so
`σ0 z π = σ0 y π` for `π = b` and `σ0 x π` otherwise.

Statements.
* `yl_trans_ncross`: equal transcripts have the same time-out status, equal crossing numbers when there is no time-out,
  equal messages for `i < min C nCross`, and equal outputs when there is no time-out.
* `yl_locsys_inv`: for every `i ≤ min C (nCross cx)` there is a time `tz` with `Nat.count (crossB cz) tz = i`, the first
  `i` crossings of `z` happen before `tz` and carry the messages of `x`, and at time `tz` the control of `z` equals the
  control of `x` (and of `y`) at the start of segment `i`, and the memories of `z` are those of `y` (start of its
  segment `i`) at `b` and those of `x` (start of its segment `i`) elsewhere.

Proof plan for `yl_locsys_inv` (induction on `i`).
* `i = 0`: `tz = 0`, `segStart _ 0 = 0` (`YlLocSys.segStart`, `if_pos`), `yl_run_zero`, `Nat.count_zero`; memories by
  `hloc` (`funext π`; for `π = b` the inputs `z` and `y` agree on block `b`, else `z` and `x` agree on block `π`;
  `ylMix`, `if_pos`/`if_neg`).
* Step `i → i + 1` (`i < C`, `i < nCross cx`; by `yl_trans_ncross` also `i < nCross cy` and `msgAt cy i = msgAt cx i`).
  Let `π` be the party of the common control `k` at the segment starts, `tx = segStart cx i`, `ty = segStart cy i`,
  `ux = crossTime cx i - tx`, `uy = crossTime cy i - ty` (`yl_crossTime_spec`: crossing at `tx + ux`, none in between).
  Work with the shifted configurations `run cx tx`, `run cy ty`, `run cz tz` (`yl_run_add`, `yl_crossB_add`).
  - Case `π ≠ b`: the memory of `π` of `z` equals that of `x`; `yl_seg_cross (run cx tx) (run cz tz) ux`: `z` crosses at
    `tz + ux` and not before (so `Nat.count` stays `i` up to `tz + ux` and `crossTime cz i = tz + ux` by
    `yl_crossTime_eq`), with the control of `x`; `tz' = tz + ux + 1`, `Nat.count` becomes `i + 1`
    (`Nat.count_succ`, `if_pos`). The message of `z` equals the message of `x` (same controls at `tz + ux`, `tz + ux + 1`).
    The memories at `tz'`: `update (mix) π (x's new memory of π)`; `x`'s memories at `segStart cx (i+1) = crossTime cx i + 1`
    are `update (x's memories at tx) π (same)` (last part of `yl_seg_cross`); `y`'s segment `i` also lies in party
    `π ≠ b` (`yl_seg_cross (run cy ty) (run cy ty) uy`, last part), so `y`'s memory of `b` is unchanged; `funext` +
    `Function.update_apply` + `split_ifs`.
  - Case `π = b`: symmetric with `y` in place of `x` (`z`'s memory of `b` equals `y`'s).
  - The control of `y` after its crossing equals that of `x`: both crossing steps start from controls in party `π`
    (`yl_seg_cross`, `pty` part), not halted, change the party, and have the same message (`msgAt cy i = msgAt cx i`);
    the step is `gstep` with `if_neg` (`yl_run_succ`), so its control is `(F k l).1`; apply `hdec`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

theorem yl_trans_ncross (c c' : K × (κ → L)) (C : ℕ) (h : S.trans c C = S.trans c' C) :
    (S.nCross c ≤ C ↔ S.nCross c' ≤ C) ∧
      (S.nCross c ≤ C → S.nCross c' = S.nCross c) ∧
      (∀ i, i < C → i < S.nCross c → i < S.nCross c' ∧ S.msgAt c' i = S.msgAt c i) ∧
      (S.nCross c ≤ C → S.outB (S.run c' (S.haltT c')).1 = S.outB (S.run c (S.haltT c)).1) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hsome : (S.nCross c ≤ C ↔ S.nCross c' ≤ C) := by
    constructor
    · intro hc
      by_contra hc'
      have := h2
      simp only [YlLocSys.trans, if_pos hc, if_neg hc'] at this
      exact Option.some_ne_none _ this
    · intro hc'
      by_contra hc
      have := h2
      simp only [YlLocSys.trans, if_pos hc', if_neg hc] at this
      exact Option.some_ne_none _ this.symm
  have hcomp : ∀ i (hi : i < C), (if i < S.nCross c then some (S.msgAt c i) else none) =
      (if i < S.nCross c' then some (S.msgAt c' i) else none) := fun i hi =>
    congrFun h1 ⟨i, hi⟩
  refine ⟨hsome, fun hc => ?_, fun i hi hic => ?_, fun hc => ?_⟩
  · have hc' := hsome.1 hc
    rcases lt_trichotomy (S.nCross c') (S.nCross c) with hlt | heq | hgt
    · have := hcomp (S.nCross c') (by omega)
      rw [if_pos hlt, if_neg (lt_irrefl _)] at this
      exact absurd this (Option.some_ne_none _)
    · exact heq
    · have := hcomp (S.nCross c) (by omega)
      rw [if_neg (lt_irrefl _), if_pos hgt] at this
      exact absurd this.symm (Option.some_ne_none _)
  · have := hcomp i hi
    rw [if_pos hic] at this
    by_cases hic' : i < S.nCross c'
    · rw [if_pos hic'] at this
      exact ⟨hic', (Option.some_injective _ this).symm⟩
    · rw [if_neg hic'] at this
      exact absurd this (Option.some_ne_none _)
  · have hc' := hsome.1 hc
    have := h2
    simp only [YlLocSys.trans, if_pos hc, if_pos hc'] at this
    exact (Option.some_injective _ this).symm

/-- If `p` fails on `[a, a + u)`, the count does not grow on that stretch. -/
private lemma count_add_none (p : ℕ → Prop) [DecidablePred p] (a u : ℕ) (h : ∀ v < u, ¬ p (a + v)) :
    Nat.count p (a + u) = Nat.count p a := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun v hv => h v (by omega)), if_neg (h u (by omega))]
    simp

/-- A crossing step is a non-halted `F`-step that changes the party. -/
private lemma cross_info (c : K × (κ → L)) (t : ℕ) (h : S.crossB c t = true) :
    S.hlt (S.run c t).1 = false ∧
      (S.run c (t + 1)).1 = (S.F (S.run c t).1 ((S.run c t).2 (S.pty (S.run c t).1))).1 ∧
      S.pty (S.run c (t + 1)).1 ≠ S.pty (S.run c t).1 := by
  simp only [YlLocSys.crossB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨h.1, ?_, h.2⟩
  rw [S.yl_run_succ, YlLocSys.gstep, if_neg (by simp [h.1])]

/-- Decodability: two crossings from the same party with the same message lead to the same control. -/
private lemma cross_ctrl_eq (hdec : S.Decodable) (c c' : K × (κ → L)) (t t' : ℕ)
    (h : S.crossB c t = true) (h' : S.crossB c' t' = true)
    (hp : S.pty (S.run c t).1 = S.pty (S.run c' t').1)
    (hm : S.msg (S.run c t).1 (S.run c (t + 1)).1 = S.msg (S.run c' t').1 (S.run c' (t' + 1)).1) :
    (S.run c (t + 1)).1 = (S.run c' (t' + 1)).1 := by
  obtain ⟨a1, a2, a3⟩ := S.cross_info c t h
  obtain ⟨b1, b2, b3⟩ := S.cross_info c' t' h'
  rw [a2, b2] at hm ⊢
  rw [a2] at a3
  rw [b2] at b3
  exact hdec _ _ _ _ hp a1 b1 a3 b3 hm

/-- Segment `i` of a halting run, seen from its start: no crossing before offset
`crossTime - segStart`, a crossing there, and the times after it. -/
private lemma seg_of (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) (i : ℕ)
    (hi : i < S.nCross c) :
    (∀ v < S.crossTime c i - S.segStart c i, S.crossB (S.run c (S.segStart c i)) v = false) ∧
      S.crossB (S.run c (S.segStart c i)) (S.crossTime c i - S.segStart c i) = true ∧
      S.run (S.run c (S.segStart c i)) (S.crossTime c i - S.segStart c i) = S.run c (S.crossTime c i) ∧
      S.run (S.run c (S.segStart c i)) (S.crossTime c i - S.segStart c i + 1) =
        S.run c (S.crossTime c i + 1) ∧
      S.segStart c (i + 1) = S.crossTime c i + 1 := by
  obtain ⟨hcr, -, -, hle, hno⟩ := S.yl_crossTime_spec c hh hi
  have e : S.segStart c i + (S.crossTime c i - S.segStart c i) = S.crossTime c i := by omega
  refine ⟨fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.yl_crossB_add]; exact hno _ (by omega) (by omega)
  · rw [S.yl_crossB_add, e]; exact hcr
  · rw [S.yl_run_add, e]
  · rw [S.yl_run_add, ← Nat.add_assoc, e]
  · simp [YlLocSys.segStart]

/-- Transfer of one segment to the mixed run `cz`: if `cz` at time `tz` has the control of `D` and the
memory of its party, it crosses at `tz + u` (the crossing number `i`), with `D`'s controls and message. -/
private lemma step_z (cz D : K × (κ → L)) (tz u i : ℕ)
    (hcnt : Nat.count (fun t => S.crossB cz t = true) tz = i)
    (hk : (S.run cz tz).1 = D.1) (hl : (S.run cz tz).2 (S.pty D.1) = D.2 (S.pty D.1))
    (hno : ∀ v < u, S.crossB D v = false) (hcr : S.crossB D u = true) :
    Nat.count (fun t => S.crossB cz t = true) (tz + u + 1) = i + 1 ∧
      S.crossTime cz i = tz + u ∧
      S.msgAt cz i = S.msg (S.run D u).1 (S.run D (u + 1)).1 ∧
      (S.run cz (tz + u + 1)).1 = (S.run D (u + 1)).1 ∧
      (S.run cz (tz + u + 1)).2 =
        Function.update (S.run cz tz).2 (S.pty D.1) ((S.run D (u + 1)).2 (S.pty D.1)) := by
  obtain ⟨hnoz, hcrz, hu, hu1, -, hmem, -⟩ := S.yl_seg_cross D (S.run cz tz) hk hl u hno hcr
  have hcr' : S.crossB cz (tz + u) = true := by rw [← S.yl_crossB_add]; exact hcrz
  have hcnt' : Nat.count (fun t => S.crossB cz t = true) (tz + u) = i := by
    rw [count_add_none _ tz u (fun v hv => by rw [← S.yl_crossB_add, hnoz v hv]; simp), hcnt]
  have hct : S.crossTime cz i = tz + u := S.yl_crossTime_eq cz hcr' hcnt'
  have e1 : S.run cz (tz + u) = S.run (S.run cz tz) u := (S.yl_run_add cz tz u).symm
  have e2 : S.run cz (tz + u + 1) = S.run (S.run cz tz) (u + 1) := by
    rw [S.yl_run_add, Nat.add_assoc]
  refine ⟨?_, hct, ?_, ?_, ?_⟩
  · rw [Nat.count_succ, hcnt', if_pos hcr']
  · rw [YlLocSys.msgAt, hct, e1, e2, hu, hu1]
  · rw [e2, hu1]
  · rw [e2, hmem]

/-- The induction step of `yl_locsys_inv`, for arbitrary configurations `cx, cy, cz`. -/
private lemma inv_step (hdec : S.Decodable) (cx cy cz : K × (κ → L)) (b : κ)
    (hhx : ∃ t, S.hlt (S.run cx t).1 = true) (hhy : ∃ t, S.hlt (S.run cy t).1 = true)
    (C i : ℕ) (hxy : S.trans cx C = S.trans cy C) (hiC : i < C) (hix : i < S.nCross cx) (tz : ℕ)
    (hcnt : Nat.count (fun t => S.crossB cz t = true) tz = i)
    (hprev : ∀ i' < i, S.crossTime cz i' < tz ∧ S.msgAt cz i' = S.msgAt cx i')
    (hctl : (S.run cz tz).1 = (S.run cx (S.segStart cx i)).1)
    (hyctl : (S.run cy (S.segStart cy i)).1 = (S.run cx (S.segStart cx i)).1)
    (hmem : (S.run cz tz).2 = fun π =>
      if π = b then (S.run cy (S.segStart cy i)).2 π else (S.run cx (S.segStart cx i)).2 π) :
    ∃ tz' : ℕ,
      Nat.count (fun t => S.crossB cz t = true) tz' = i + 1 ∧
      (∀ i' < i + 1, S.crossTime cz i' < tz' ∧ S.msgAt cz i' = S.msgAt cx i') ∧
      (S.run cz tz').1 = (S.run cx (S.segStart cx (i + 1))).1 ∧
      (S.run cy (S.segStart cy (i + 1))).1 = (S.run cx (S.segStart cx (i + 1))).1 ∧
      (S.run cz tz').2 = fun π =>
        if π = b then (S.run cy (S.segStart cy (i + 1))).2 π
        else (S.run cx (S.segStart cx (i + 1))).2 π := by
  have hiy := (S.yl_trans_ncross cx cy C hxy).2.2.1 i hiC hix
  have hmsg : S.msgAt cy i = S.msgAt cx i := hiy.2
  obtain ⟨hnox, hcrx, hrx, hrx1, hsx⟩ := S.seg_of cx hhx i hix
  obtain ⟨hnoy, hcry, hry, hry1, hsy⟩ := S.seg_of cy hhy i hiy.1
  rw [hsx, hsy, ← hrx1, ← hry1]
  generalize S.crossTime cx i - S.segStart cx i = ux at hnox hcrx hrx hrx1
  generalize S.crossTime cy i - S.segStart cy i = uy at hnoy hcry hry hry1
  simp only [YlLocSys.msgAt] at hmsg
  rw [← hrx, ← hrx1, ← hry, ← hry1] at hmsg
  generalize S.run cx (S.segStart cx i) = Dx at *
  generalize S.run cy (S.segStart cy i) = Dy at *
  obtain ⟨-, -, -, -, hptx, -, hmemx⟩ := S.yl_seg_cross Dx Dx rfl rfl ux hnox hcrx
  obtain ⟨-, -, -, -, hpty, -, hmemy⟩ := S.yl_seg_cross Dy Dy rfl rfl uy hnoy hcry
  have hyc : (S.run Dy (uy + 1)).1 = (S.run Dx (ux + 1)).1 :=
    S.cross_ctrl_eq hdec Dy Dx uy ux hcry hcrx (by rw [hpty, hptx, hyctl]) hmsg
  have hprev' : ∀ i' < i, S.crossTime cz i' < tz := fun i' h => (hprev i' h).1
  by_cases hπ : S.pty Dx.1 = b
  · have hk : (S.run cz tz).1 = Dy.1 := hctl.trans hyctl.symm
    have hl : (S.run cz tz).2 (S.pty Dy.1) = Dy.2 (S.pty Dy.1) := by
      rw [hmem, hyctl, hπ]; simp
    obtain ⟨c1, c2, c3, c4, c5⟩ := S.step_z cz Dy tz uy i hcnt hk hl hnoy hcry
    refine ⟨tz + uy + 1, c1, fun i' hi' => ?_, by rw [c4, hyc], hyc, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      · exact ⟨(hprev' i' h).trans (by omega), (hprev i' h).2⟩
      · exact ⟨by omega, by rw [c3, hmsg, hrx, hrx1]; rfl⟩
    · rw [c5, hmemx, hmemy, hmem, hyctl, hπ]
      funext ρ
      by_cases hρ : ρ = b
      · subst hρ; simp
      · simp [hρ]
  · have hl : (S.run cz tz).2 (S.pty Dx.1) = Dx.2 (S.pty Dx.1) := by
      rw [hmem]; simp [hπ]
    obtain ⟨c1, c2, c3, c4, c5⟩ := S.step_z cz Dx tz ux i hcnt hctl hl hnox hcrx
    refine ⟨tz + ux + 1, c1, fun i' hi' => ?_, c4, hyc, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      · exact ⟨(hprev' i' h).trans (by omega), (hprev i' h).2⟩
      · exact ⟨by omega, by rw [c3, hrx, hrx1]; rfl⟩
    · rw [c5, hmemx, hmemy, hmem, hyctl]
      funext ρ
      by_cases hρ : ρ = b
      · subst hρ; simp [Ne.symm hπ]
      · by_cases hρ' : ρ = S.pty Dx.1
        · subst hρ'; simp [hρ]
        · simp [hρ, hρ']


theorem yl_locsys_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (hdec : S.Decodable) (blk : ι → κ) (k0 : K)
    (σ0 : (ι → Bool) → κ → L)
    (hloc : ∀ (π : κ) (x y : ι → Bool), (∀ j, blk j = π → x j = y j) → σ0 x π = σ0 y π)
    (hhalt : ∀ x, ∃ t, S.hlt (S.run (k0, σ0 x) t).1 = true) (C : ℕ) (x y : ι → Bool) (b : κ)
    (hxy : S.trans (k0, σ0 x) C = S.trans (k0, σ0 y) C) :
    ∀ i, i ≤ C → i ≤ S.nCross (k0, σ0 x) →
      ∃ tz : ℕ,
        Nat.count (fun t => S.crossB (k0, σ0 (ylMix blk b x y)) t = true) tz = i ∧
        (∀ i' < i, S.crossTime (k0, σ0 (ylMix blk b x y)) i' < tz ∧
          S.msgAt (k0, σ0 (ylMix blk b x y)) i' = S.msgAt (k0, σ0 x) i') ∧
        (S.run (k0, σ0 (ylMix blk b x y)) tz).1 = (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) i)).1 ∧
        (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) i)).1 = (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) i)).1 ∧
        (S.run (k0, σ0 (ylMix blk b x y)) tz).2 = fun π =>
          if π = b then (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) i)).2 π
          else (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) i)).2 π := by
  intro i
  induction i with
  | zero =>
    intro _ _
    refine ⟨0, Nat.count_zero _, fun i' h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_⟩
    · simp [YlLocSys.segStart, S.yl_run_zero]
    · simp [YlLocSys.segStart, S.yl_run_zero]
    · simp only [YlLocSys.segStart, if_true, S.yl_run_zero]
      funext π
      by_cases hπ : π = b
      · subst hπ
        simp only [if_true]
        exact hloc _ _ _ fun j hj => by simp [ylMix, hj]
      · simp only [hπ, if_false]
        exact hloc _ _ _ fun j hj => by simp [ylMix, hj, hπ]
  | succ i ih =>
    intro hiC hix
    obtain ⟨tz, hcnt, hprev, hctl, hyctl, hmem⟩ := ih (by omega) (by omega)
    exact S.inv_step hdec _ _ _ b (hhalt x) (hhalt y) C i hxy (by omega) (by omega) tz hcnt hprev hctl
      hyctl hmem

end YlLocSys

end GwExponent.Algebra

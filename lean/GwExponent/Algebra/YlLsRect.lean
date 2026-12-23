-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlLsInv

/-!
# Local-access systems have rectangle transcripts (package `YlLsRect`)

Source: LOCALITY.md sect. 1 (each interval a party, crossings as messages, "A halt needs only a stop bit and the
output"), STREAMING.md sect. 1 ("Every terminal transcript is a rectangle in block input space").

Statement (`yl_locsys_rect`). For a decodable local-access system, block-local start memories (`hloc`: the memory of
party `π` depends only on the input bits of block `π`), a data-independent start control `k0`, halting on every input,
and every budget `C`: `x ↦ trans (k0, σ0 x) C` is a rectangle transcript for `blk`.

Proof plan. Unfold `RectTranscript`; fix `x y b` with equal transcripts, `z = ylMix blk b x y` (the mixed input of
`RectTranscript` is literally `ylMix blk b x y`, `rfl`). Put `N = nCross cx`.
* Case `N ≤ C` (then `nCross cy = N`, `yl_trans_ncross`). `yl_locsys_inv` with `i = N` gives `tz`. The last segment
  of `x` (and of `y`) has no crossing and ends by halting at `haltT` (`yl_last_seg`, `yl_haltT_spec`); let `π` be the
  party of the common control. If `π ≠ b`, `yl_seg_halt (run cx (segStart cx N)) (run cz tz)` (shifted with
  `yl_run_add`, `yl_crossB_add`) shows that `z` has no crossing after `tz`, halts, and its final control is the final
  control of `x`; hence `nCross cz = N` (`Nat.count` is `N` at `tz` and does not grow; `yl_count_after`), the
  messages agree (from the invariant), and the outcome is `some (outB final)` of `x`. If `π = b`, the same with `y`,
  and the outputs of `x` and `y` agree by `yl_trans_ncross`. Conclude with `Prod.ext` and `funext i` on `Fin C`.
* Case `N > C` (then `nCross cy > C`). `yl_locsys_inv` with `i = C` gives `tz`; segment `C` of `x` (and of `y`) ends with
  a crossing (`yl_crossTime_spec` with `i = C < N`); by `yl_seg_cross` with `x` (if `π ≠ b`) or `y` (if `π = b`), `z`
  crosses at some `tz + u`, so `Nat.count` of `z` reaches `C + 1` before halting (`yl_cross_lt`), `nCross cz > C`,
  and the outcome is `none` as for `x`; the first `C` messages agree by the invariant (all slots are `some`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

/-- If `p` fails on `[a, a + u)`, the count does not grow on that stretch. -/
private lemma count_add_none' (p : ℕ → Prop) [DecidablePred p] (a u : ℕ) (h : ∀ v < u, ¬ p (a + v)) :
    Nat.count p (a + u) = Nat.count p a := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun v hv => h v (by omega)), if_neg (h u (by omega))]
    simp

/-- The last segment of a halting run has no crossing and ends in a halted control. -/
private lemma lastseg_data (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) :
    (∀ v, S.crossB (S.run c (S.segStart c (S.nCross c))) v = false) ∧
      S.hlt (S.run (S.run c (S.segStart c (S.nCross c))) (S.haltT c - S.segStart c (S.nCross c))).1 = true ∧
      S.outB (S.run (S.run c (S.segStart c (S.nCross c))) (S.haltT c - S.segStart c (S.nCross c))).1 =
        S.outB (S.run c (S.haltT c)).1 := by
  obtain ⟨hle, hno⟩ := S.yl_last_seg c hh
  have e : S.segStart c (S.nCross c) + (S.haltT c - S.segStart c (S.nCross c)) = S.haltT c := by omega
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [S.yl_crossB_add]; exact hno _ (by omega)
  · rw [S.yl_run_add, e]; exact (S.yl_haltT_spec c hh).1
  · rw [S.yl_run_add, e]

/-- A run `cz` that at time `tz` is in the situation of a crossing-free halting run `D` ends in the same
halted control, and has no further crossings after `tz`. -/
private lemma end_seg (cz D : K × (κ → L)) (tz u : ℕ) (hh : ∃ t, S.hlt (S.run cz t).1 = true)
    (hk : (S.run cz tz).1 = D.1) (hl : (S.run cz tz).2 (S.pty D.1) = D.2 (S.pty D.1))
    (hno : ∀ v, S.crossB D v = false) (huh : S.hlt (S.run D u).1 = true) :
    S.nCross cz = Nat.count (fun t => S.crossB cz t = true) tz ∧
      (S.run cz (S.haltT cz)).1 = (S.run D u).1 := by
  obtain ⟨hno', hhz', hkz⟩ := S.yl_seg_halt D (S.run cz tz) hk hl u hno huh
  obtain ⟨hhalt, -⟩ := S.yl_haltT_spec cz hh
  constructor
  · set T := max tz (S.haltT cz) with hT
    have h1 : S.nCross cz = Nat.count (fun t => S.crossB cz t = true) T :=
      (S.yl_count_after cz hh (le_max_right _ _)).symm
    have h2 : Nat.count (fun t => S.crossB cz t = true) (tz + (T - tz)) =
        Nat.count (fun t => S.crossB cz t = true) tz :=
      count_add_none' _ tz _ (fun v _ => by rw [← S.yl_crossB_add, hno' v]; simp)
    rw [h1, ← h2]
    congr 1
    omega
  · have hz : S.hlt (S.run cz (tz + u)).1 = true := by rw [← S.yl_run_add]; exact hhz'
    have e1 : S.run cz (max (S.haltT cz) (tz + u)) = S.run cz (S.haltT cz) :=
      S.yl_hlt_stable cz hhalt (le_max_left _ _)
    have e2 : S.run cz (max (S.haltT cz) (tz + u)) = S.run cz (tz + u) :=
      S.yl_hlt_stable cz hz (le_max_right _ _)
    rw [← e1, e2, ← S.yl_run_add, hkz]

/-- A run `cz` that at time `tz` is in the situation of a run `D` crossing at `u` has more than
`count tz` crossings in total. -/
private lemma exceeds (cz D : K × (κ → L)) (tz u : ℕ) (hh : ∃ t, S.hlt (S.run cz t).1 = true)
    (hk : (S.run cz tz).1 = D.1) (hl : (S.run cz tz).2 (S.pty D.1) = D.2 (S.pty D.1))
    (hno : ∀ v < u, S.crossB D v = false) (hcr : S.crossB D u = true) :
    Nat.count (fun t => S.crossB cz t = true) tz < S.nCross cz := by
  obtain ⟨-, hcrz, -⟩ := S.yl_seg_cross D (S.run cz tz) hk hl u hno hcr
  have hc : S.crossB cz (tz + u) = true := by rw [← S.yl_crossB_add]; exact hcrz
  have hlt := S.yl_cross_lt cz hh hc
  calc Nat.count (fun t => S.crossB cz t = true) tz
      ≤ Nat.count (fun t => S.crossB cz t = true) (tz + u) := Nat.count_monotone _ (by omega)
    _ < Nat.count (fun t => S.crossB cz t = true) (tz + u + 1) := Nat.count_lt_count_succ_iff.2 hc
    _ ≤ Nat.count (fun t => S.crossB cz t = true) (S.haltT cz) := Nat.count_monotone _ (by omega)
    _ = S.nCross cz := rfl

/-- Segment `i < nCross c` seen from its start: no crossing before the offset, a crossing at it. -/
private lemma seg_cross_data (c : K × (κ → L)) (hh : ∃ t, S.hlt (S.run c t).1 = true) {i : ℕ}
    (hi : i < S.nCross c) :
    (∀ v < S.crossTime c i - S.segStart c i, S.crossB (S.run c (S.segStart c i)) v = false) ∧
      S.crossB (S.run c (S.segStart c i)) (S.crossTime c i - S.segStart c i) = true := by
  obtain ⟨hcr, -, -, hle, hno⟩ := S.yl_crossTime_spec c hh hi
  have e : S.segStart c i + (S.crossTime c i - S.segStart c i) = S.crossTime c i := by omega
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [S.yl_crossB_add]; exact hno _ (by omega) (by omega)
  · rw [S.yl_crossB_add, e]; exact hcr

theorem yl_locsys_rect {ι : Type*} [Fintype ι] [DecidableEq ι] (hdec : S.Decodable) (blk : ι → κ) (k0 : K)
    (σ0 : (ι → Bool) → κ → L)
    (hloc : ∀ (π : κ) (x y : ι → Bool), (∀ j, blk j = π → x j = y j) → σ0 x π = σ0 y π)
    (hhalt : ∀ x, ∃ t, S.hlt (S.run (k0, σ0 x) t).1 = true) (C : ℕ) :
    RectTranscript blk (fun x => S.trans (k0, σ0 x) C) := by
  intro x y b hxy
  simp only at hxy ⊢
  have key := S.yl_locsys_inv hdec blk k0 σ0 hloc hhalt C x y b hxy
  obtain ⟨hiff, hN, hmsgs, hout⟩ := S.yl_trans_ncross _ _ C hxy
  set z := ylMix blk b x y with hz
  have hzf : (fun j => if blk j = b then y j else x j) = z := rfl
  rw [hzf]
  by_cases hNC : S.nCross (k0, σ0 x) ≤ C
  · -- no time-out: the last segment decides
    obtain ⟨tz, hcnt, hprev, hctl, hyctl, hmem⟩ := key _ hNC le_rfl
    have hNy := hN hNC
    obtain ⟨hnoX, hhltX, houtX⟩ := S.lastseg_data _ (hhalt x)
    obtain ⟨hnoY, hhltY, houtY⟩ := S.lastseg_data _ (hhalt y)
    rw [hNy] at hnoY hhltY houtY
    have hE : S.nCross (k0, σ0 z) = S.nCross (k0, σ0 x) ∧
        S.outB (S.run (k0, σ0 z) (S.haltT (k0, σ0 z))).1 =
          S.outB (S.run (k0, σ0 x) (S.haltT (k0, σ0 x))).1 := by
      by_cases hπ : S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) (S.nCross (k0, σ0 x)))).1 = b
      · have hk : (S.run (k0, σ0 z) tz).1 =
            (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) (S.nCross (k0, σ0 x)))).1 :=
          hctl.trans hyctl.symm
        have hl : (S.run (k0, σ0 z) tz).2
              (S.pty (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) (S.nCross (k0, σ0 x)))).1) =
            (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) (S.nCross (k0, σ0 x)))).2
              (S.pty (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) (S.nCross (k0, σ0 x)))).1) := by
          rw [hmem, hyctl, hπ]; simp
        obtain ⟨e1, e2⟩ := S.end_seg _ _ tz _ (hhalt z) hk hl hnoY hhltY
        exact ⟨e1.trans hcnt, by rw [e2, houtY, hout hNC]⟩
      · have hl : (S.run (k0, σ0 z) tz).2
              (S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) (S.nCross (k0, σ0 x)))).1) =
            (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) (S.nCross (k0, σ0 x)))).2
              (S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) (S.nCross (k0, σ0 x)))).1) := by
          rw [hmem]; simp [hπ]
        obtain ⟨e1, e2⟩ := S.end_seg _ _ tz _ (hhalt z) hctl hl hnoX hhltX
        exact ⟨e1.trans hcnt, by rw [e2, houtX]⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [YlLocSys.trans, hE.1]
      by_cases hi : (i : ℕ) < S.nCross (k0, σ0 x)
      · rw [if_pos hi, if_pos hi, (hprev i hi).2]
      · rw [if_neg hi, if_neg hi]
    · simp only [YlLocSys.trans, hE.1, hE.2]
  · -- time-out: the first `C` crossings of `z` agree with those of `x`, and there is one more
    have hCN : C < S.nCross (k0, σ0 x) := by omega
    have hCy : C < S.nCross (k0, σ0 y) := by
      by_contra h; exact hNC (hiff.2 (by omega))
    obtain ⟨tz, hcnt, hprev, hctl, hyctl, hmem⟩ := key C le_rfl hCN.le
    have hex : C < S.nCross (k0, σ0 z) := by
      by_cases hπ : S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) C)).1 = b
      · obtain ⟨hno, hcr⟩ := S.seg_cross_data _ (hhalt y) hCy
        have hk : (S.run (k0, σ0 z) tz).1 = (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) C)).1 :=
          hctl.trans hyctl.symm
        have hl : (S.run (k0, σ0 z) tz).2 (S.pty (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) C)).1) =
            (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) C)).2
              (S.pty (S.run (k0, σ0 y) (S.segStart (k0, σ0 y) C)).1) := by
          rw [hmem, hyctl, hπ]; simp
        have := S.exceeds _ _ tz _ (hhalt z) hk hl hno hcr
        rwa [hcnt] at this
      · obtain ⟨hno, hcr⟩ := S.seg_cross_data _ (hhalt x) hCN
        have hl : (S.run (k0, σ0 z) tz).2 (S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) C)).1) =
            (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) C)).2
              (S.pty (S.run (k0, σ0 x) (S.segStart (k0, σ0 x) C)).1) := by
          rw [hmem]; simp [hπ]
        have := S.exceeds _ _ tz _ (hhalt z) hctl hl hno hcr
        rwa [hcnt] at this
    refine Prod.ext (funext fun i => ?_) ?_
    · have hi : (i : ℕ) < C := i.2
      have h1 : (i : ℕ) < S.nCross (k0, σ0 x) := by omega
      have h2 : (i : ℕ) < S.nCross (k0, σ0 z) := by omega
      simp only [YlLocSys.trans, if_pos h1, if_pos h2, (hprev i hi).2]
    · have h2 : ¬ S.nCross (k0, σ0 z) ≤ C := by omega
      simp only [YlLocSys.trans, if_neg hNC, if_neg h2]

end YlLocSys

end GwExponent.Algebra

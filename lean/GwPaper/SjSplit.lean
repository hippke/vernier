-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjDefs

/-!
# SjSplit: list facts about splitting complex samples into real coordinates


Statements (`cSplit q = [cRe q, cIm q]`, `cRe (j, δ) = (j, 2δ)`, `cIm (j, δ) = (j, 2δ + 1)`):
* `cRe_inj`, `cIm_inj`, `cRe_ne_cIm`: the coordinates of distinct complex samples are distinct.
* `cRe_mem_flatMap`, `cIm_mem_flatMap`: `cRe q ∈ A.flatMap cSplit ↔ q ∈ A` (same for `cIm`).
* `flatMap_cSplit_append`: `(rds ++ [q]).flatMap cSplit = rds.flatMap cSplit ++ [cRe q] ++ [cIm q]`.
* `getElem?_flatMap_cSplit_even`, `getElem?_flatMap_cSplit_odd`: real register `2i` (`2i + 1`) holds
  the real (imaginary) coordinate of complex register `i`.

## Proof plan
* `cRe_inj`: `obtain ⟨j, δ⟩ := q; obtain ⟨j', δ'⟩ := q'`; `simp only [cRe, Prod.mk.injEq, Fin.ext_iff] at h`
  gives `j = j' ∧ 2 * δ = 2 * δ'`; conclude `Prod.ext h.1 (Fin.ext (by omega))`. Same for `cIm_inj`.
* `cRe_ne_cIm`: `intro h`; `have := congrArg (fun c : Coord => c.2.val) h`; `simp [cRe, cIm] at this`;
  `omega` (parity).
* `cRe_mem_flatMap`: `simp only [List.mem_flatMap, cSplit, List.mem_cons, List.not_mem_nil, or_false]`;
  `→`: `⟨q', hq', h | h⟩` gives `q = q'` by `cRe_inj` or a contradiction by `cRe_ne_cIm`;
  `←`: `⟨q, hq, Or.inl rfl⟩`. `cIm_mem_flatMap` symmetric (`(cRe_ne_cIm _ _).symm`).
* `flatMap_cSplit_append`: `simp [List.flatMap_append, cSplit]`.
* `getElem?_flatMap_cSplit_even/odd`: induction on `rds` generalizing `i`. `nil`: `simp`.
  `cons q rds ih`: `List.flatMap_cons`, `cSplit` gives `cRe q :: cIm q :: rds.flatMap cSplit`;
  `cases i`: `i = 0`: `simp`; `i + 1`: `2 * (i + 1) = 2 * i + 2` (`by ring`/`Nat.mul_succ`), then
  `List.getElem?_cons_succ` twice and `ih i`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem cRe_inj {q q' : CPos} (h : cRe q = cRe q') : q = q' := by
  have h1 : q.1 = q'.1 := congrArg (fun c : Coord => c.1) h
  have h2 : q.2.val = q'.2.val := by
    have := congrArg (fun c : Coord => c.2.val) h
    simp only [cRe] at this
    omega
  exact Prod.ext h1 (Fin.ext h2)

theorem cIm_inj {q q' : CPos} (h : cIm q = cIm q') : q = q' := by
  have h1 : q.1 = q'.1 := congrArg (fun c : Coord => c.1) h
  have h2 : q.2.val = q'.2.val := by
    have := congrArg (fun c : Coord => c.2.val) h
    simp only [cIm] at this
    omega
  exact Prod.ext h1 (Fin.ext h2)

theorem cRe_ne_cIm (q q' : CPos) : cRe q ≠ cIm q' := by
  intro h
  have := congrArg (fun c : Coord => c.2.val) h
  simp [cRe, cIm] at this
  omega

theorem cRe_mem_flatMap (A : List CPos) (q : CPos) : cRe q ∈ A.flatMap cSplit ↔ q ∈ A := by
  constructor
  · intro h
    obtain ⟨q', hq', h'⟩ := List.mem_flatMap.mp h
    simp only [cSplit, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h'
    · rw [cRe_inj h']; exact hq'
    · exact absurd h' (cRe_ne_cIm q q')
  · intro h
    exact List.mem_flatMap.mpr ⟨q, h, by simp [cSplit]⟩

theorem cIm_mem_flatMap (A : List CPos) (q : CPos) : cIm q ∈ A.flatMap cSplit ↔ q ∈ A := by
  constructor
  · intro h
    obtain ⟨q', hq', h'⟩ := List.mem_flatMap.mp h
    simp only [cSplit, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h'
    · exact absurd h' (cRe_ne_cIm q' q).symm
    · rw [cIm_inj h']; exact hq'
  · intro h
    exact List.mem_flatMap.mpr ⟨q, h, by simp [cSplit]⟩

theorem flatMap_cSplit_append (rds : List CPos) (q : CPos) :
    (rds ++ [q]).flatMap cSplit = rds.flatMap cSplit ++ [cRe q] ++ [cIm q] := by
  simp [List.flatMap_append, cSplit]

theorem getElem?_flatMap_cSplit_even (rds : List CPos) (i : ℕ) :
    (rds.flatMap cSplit)[2 * i]? = (rds[i]?).map cRe := by
  induction rds generalizing i with
  | nil => simp
  | cons q rds ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [cSplit]
    | succ i =>
      have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [h2]
      simp only [cSplit, List.cons_append, List.nil_append, List.getElem?_cons_succ, ih i]

theorem getElem?_flatMap_cSplit_odd (rds : List CPos) (i : ℕ) :
    (rds.flatMap cSplit)[2 * i + 1]? = (rds[i]?).map cIm := by
  induction rds generalizing i with
  | nil => simp
  | cons q rds ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [cSplit]
    | succ i =>
      have h2 : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [h2]
      simp only [cSplit, List.cons_append, List.nil_append, List.getElem?_cons_succ, ih i]

end GwPaper.Sg

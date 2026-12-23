-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinDefs

/-!
# Window tuples: translation invariance of sortedness, degeneracy, types and gaps (package `WinShift`)

Difficulty: easy.

Statements (all entries `≥ a`, `tshift a l = fun s => l s - a`):
* `mem_wgrid8`: `l ∈ wgrid8 a nA ↔ ∀ k, a ≤ l k ∧ l k < a + nA`.
* `tshift_mem_grid8`: window tuples shift into `grid8 nA`.
* `tshift_injOn`: `tshift a` is injective on tuples with all entries `≥ a` (any length).
* `sorted8_tshift`, `degen8_tshift`, `typ8_tshift`: `Sorted8`, `Degen8`, `Typ8 p i j` are unchanged.
* `tshift_mem_oset5`: an admissible 5-tuple with all entries in the window shifts into `oset5 nA i j`.
Source: proof device for FACTORS Lemma 1.1 (c) (see `WinDefs`): the part-C combinatorics only see differences.

Proof plan.
1. `mem_wgrid8`: `unfold wgrid8`; `Fintype.mem_piFinset`, `Finset.mem_Ico`.
2. `tshift_mem_grid8`: `mem_wgrid8` then `grid8`, `Fintype.mem_piFinset`, `Finset.mem_range`; `omega`
   per entry (`unfold tshift`).
3. `tshift_injOn`: `funext s`; from `congrFun h s` (`l s - a = l' s - a`) and `a ≤ l s`, `a ≤ l' s`: `omega`.
4. `sorted8_tshift`: `unfold Sorted8 tshift`; `forall_congr'` and `omega` with the bounds at
   `k.castSucc`, `k.succ`. `degen8_tshift`: same with `Degen8` (`l k - a = l 0 - a ↔ l k = l 0`, `omega`).
5. `typ8_tshift`: `pdist (tshift a l) k = pdist l k` (`unfold pdist tshift`; `omega` after
   `Nat.min_def` or `simp only [min_def]; split_ifs`), and `tshift a l 7 - tshift a l 0 = l 7 - l 0`
   (`omega`); then `unfold Typ8` and rewrite (`simp only [hpd, hdiam]`).
6. `tshift_mem_oset5`: `unfold oset5 grid5` (`Finset.mem_filter`, `Fintype.mem_piFinset`, `Finset.mem_range`):
   entries `x s - a < nA` (`omega`); `Sorted5` as in step 4; `gap5 (tshift a x) = gap5 x`
   (`funext s`, `unfold gap5 tshift`, `omega` with the two bounds), so `GapOK` transfers by rewriting.

Tested proofs (designer) of two of the statements:
`
-- mem_wgrid8
  unfold wgrid8; simp [Fintype.mem_piFinset, Finset.mem_Ico]
-- typ8_tshift
  have hpd : ∀ k, pdist (tshift a l) k = pdist l k := by
    intro k; unfold pdist tshift; have := hl k; have := hl 0; have := hl 7; omega
  have hd : tshift a l 7 - tshift a l 0 = l 7 - l 0 := by unfold tshift; have := hl 0; have := hl 7; omega
  unfold Typ8; simp only [hpd, hd]
`
-/

open Finset

namespace GwExponent.Algebra

theorem mem_wgrid8 {a nA : ℕ} {l : Fin 8 → ℕ} : l ∈ wgrid8 a nA ↔ ∀ k, a ≤ l k ∧ l k < a + nA := by
  unfold wgrid8; simp [Fintype.mem_piFinset, Finset.mem_Ico]

theorem tshift_mem_grid8 {a nA : ℕ} {l : Fin 8 → ℕ} (hl : l ∈ wgrid8 a nA) : tshift a l ∈ grid8 nA := by
  rw [mem_wgrid8] at hl
  simp only [grid8, tshift, Fintype.mem_piFinset, Finset.mem_range]
  intro k
  have := hl k
  omega

theorem tshift_injOn {k : ℕ} (a : ℕ) : Set.InjOn (tshift (k := k) a) {l | ∀ s, a ≤ l s} := by
  intro l hl l' hl' h
  simp only [Set.mem_ofPred_eq] at hl hl'
  funext s
  have h1 := congrFun h s
  have a1 := hl s
  have a2 := hl' s
  simp only [tshift] at h1
  omega

theorem sorted8_tshift {a : ℕ} {l : Fin 8 → ℕ} (hl : ∀ k, a ≤ l k) : Sorted8 (tshift a l) ↔ Sorted8 l := by
  simp only [Sorted8, tshift]
  refine forall_congr' fun k => ?_
  have h1 := hl k.castSucc
  have h2 := hl k.succ
  omega

theorem degen8_tshift {a : ℕ} {l : Fin 8 → ℕ} (hl : ∀ k, a ≤ l k) : Degen8 (tshift a l) ↔ Degen8 l := by
  simp only [Degen8, tshift]
  refine forall_congr' fun k => ?_
  have h0 := hl 0
  have h7 := hl 7
  have hk := hl k
  omega

theorem typ8_tshift {a : ℕ} {l : Fin 8 → ℕ} (hl : ∀ k, a ≤ l k) (p : Fin 8) (i j : ℕ) :
    Typ8 p i j (tshift a l) ↔ Typ8 p i j l := by
  have hpd : ∀ k, pdist (tshift a l) k = pdist l k := by
    intro k
    simp only [pdist, tshift]
    have := hl k
    have := hl 0
    have := hl 7
    omega
  have hd : tshift a l 7 - tshift a l 0 = l 7 - l 0 := by
    simp only [tshift]
    have := hl 0
    have := hl 7
    omega
  simp only [Typ8, hpd, hd]

theorem tshift_mem_oset5 {n a nA i j : ℕ} {x : Fin 5 → ℕ} (hx : x ∈ oset5 n i j)
    (hw : ∀ s, a ≤ x s ∧ x s < a + nA) : tshift a x ∈ oset5 nA i j := by
  obtain ⟨-, hs, hg⟩ := Finset.mem_filter.1 hx
  have hgap : gap5 (tshift a x) = gap5 x := by
    funext s
    simp only [gap5, tshift]
    have h1 := hw s.succ
    have h2 := hw s.castSucc
    omega
  have hsort : Sorted5 (tshift a x) := by
    intro s
    simp only [tshift]
    have := hs s
    have h1 := hw s.succ
    have h2 := hw s.castSucc
    omega
  simp only [oset5, Finset.mem_filter, grid5, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun s => ?_, hsort, ?_⟩
  · simp only [tshift]
    have := hw s
    omega
  · rw [hgap]
    exact hg

end GwExponent.Algebra

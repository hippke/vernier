-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcChains

/-!
# Part Lc: every evaluated template has a passing, evaluated ancestor chain (package `LcLadderWitness`)

Statement (`lc_ladder_witness`): under `L.CapRule`, for `k ≤ K` and `v ∈ L.lcEval k x` there is a chain
`cl ∈ L.lcAnc k v` all of whose gates pass at `x`, are evaluated (`∈ L.lcEvalGates x`) and have stage `< k`.
(The activation witness of the positive-activation model: a child is evaluated only after its parent survived.)

Proof plan: induction on `k`.
* `k = 0`: `v ∈ L.lcEval 0 x = L.bank 0` (`lc_eval_zero`), take `cl = ∅` (`lc_mem_anc_zero`); vacuous members.
* `k + 1 ≤ K`: `lc_eval_succ`; the `if` condition holds (else the set is empty, `Finset.not_mem_empty`), so
  `Finset.mem_biUnion` gives `p ∈ lcSurv k (lcEval k x) x \ lcDeclared …` with `v ∈ L.ch k p`; then `p ∈ lcEval k x`
  and `(L.gate k p).Pass 0 x` (`Finset.mem_sdiff`, `Ladder.lcSurv`, `Finset.mem_filter`), `p ∈ L.bank k`
  (`lc_eval_sub_bank`). IH at `k` (`k ≤ K`) gives `cl'`. Take `cl = insert (lcGi k p false) cl'`
  (`lc_mem_anc_succ`). New member: passes by `lc_bank_false` (`k ≤ K`), evaluated by `lc_mem_evalGates`
  (`(lcFin K k : ℕ) = k` via `lc_lcFin_val`, the flag is `false`), stage `k < k + 1`. Old members: IH, stage `< k`.
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_ladder_witness (hR : L.CapRule) (x : Sp d) {k : ℕ} (hk : k ≤ K) {v : V}
    (hv : v ∈ L.lcEval k x) :
    ∃ cl ∈ L.lcAnc k v, ∀ i ∈ cl, (L.lcBank i).Pass 0 x ∧ i ∈ L.lcEvalGates x ∧ (i.1 : ℕ) < k := by
  induction k generalizing v with
  | zero =>
    refine ⟨∅, ?_, by simp⟩
    rw [L.lc_eval_zero] at hv
    exact (L.lc_mem_anc_zero v ∅).2 ⟨hv, rfl⟩
  | succ k ih =>
    have hkK : k ≤ K := by omega
    rw [L.lc_eval_succ] at hv
    split_ifs at hv with hc
    · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
      have hpE : p ∈ L.lcEval k x ∧ (L.gate k p).Pass 0 x := by
        simpa [Ladder.lcSurv, Finset.mem_filter] using hp1
      obtain ⟨cl', hcl', hall⟩ := ih hkK hpE.1
      refine ⟨insert (lcGi k p false) cl', ?_, ?_⟩
      · exact (L.lc_mem_anc_succ k v _).2 ⟨p, L.lc_eval_sub_bank hR k x hpE.1, hvp, cl', hcl', rfl⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · refine ⟨?_, ?_, ?_⟩
          · rw [L.lc_bank_false hkK]; exact hpE.2
          · rw [L.lc_mem_evalGates]
            refine ⟨?_, fun h => by simp [lcGi] at h⟩
            show p ∈ L.lcEval ((lcFin K k : Fin (K + 1)) : ℕ) x
            rw [lc_lcFin_val hkK]; exact hpE.1
          · show ((lcFin K k : Fin (K + 1)) : ℕ) < k + 1
            rw [lc_lcFin_val hkK]; omega
        · obtain ⟨h1, h2, h3⟩ := hall i hi
          exact ⟨h1, h2, by omega⟩
    · exact absurd hv (Finset.notMem_empty _)

end Ladder

end GwPaper.Lc

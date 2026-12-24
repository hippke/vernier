-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderWitness
import GwPaper.LcUnionChains

/-!
# Part Lc: a cap declaration is witnessed by an overflow clause (package `LcLadderDecl`)

Statement (`lc_decl_witness`): under `L.CapRule`, if at a stage `k ≤ K` some survivor is declared, then a clause of
`L.lcDeclCl k` holds at `x` with all its gates evaluated: the union of passing full chains of `c + 1` evaluated
survivors of one tile, where `L.cap k = some c`.

Proof plan. `hR.2.2 k S st` with `S = L.lcSurv k (L.lcEval k x) x` gives `c` with `L.cap k = some c` and a tile `t`
with `c < #(S.filter (tile · = t))`. `Finset.exists_subset_card_eq` gives `C ⊆ S.filter (tile · = t)` with
`#C = c + 1`. Then `C ⊆ L.bank k` (`Ladder.lcSurv` ⊆ `lcEval k x` ⊆ `bank k`, `lc_eval_sub_bank`) and
`#(C.image L.tile) ≤ 1` (all values equal `t`: `Finset.card_le_one`, `Finset.mem_image`), so
`C ∈ ((L.bank k).powersetCard (c+1)).filter _` (`Finset.mem_powersetCard`). For `v ∈ C` (evaluated, passing),
`lc_ladder_witness` gives a chain `a v` (choose with `Classical.choose` or `fun v => if h : v ∈ C then … else ∅`);
`f v := insert (lcGi k v false) (a v) ∈ L.lcFull k v` (`Finset.mem_image`). `lc_mem_unionChains` puts
`C.biUnion f ∈ L.lcUnionChains k C`, hence in `L.lcDeclCl k` (unfold, `rw [hcap]`, `Finset.mem_biUnion`).
Members pass and are evaluated: new members by `lc_bank_false`, `lc_mem_evalGates`, `lc_lcFin_val`; chain members
by `lc_ladder_witness`.
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_decl_witness (hR : L.CapRule) (x : Sp d) {k : ℕ} (hk : k ≤ K)
    (hD : (L.lcDeclared k (L.lcEval k x) x).Nonempty) :
    ∃ cl ∈ L.lcDeclCl k, ∀ i ∈ cl, (L.lcBank i).Pass 0 x ∧ i ∈ L.lcEvalGates x := by
  classical
  set E := L.lcEval k x with hE
  set S := L.lcSurv k E x with hS
  obtain ⟨c, hcap, t, hc⟩ := hR.2.2 k S _ hD
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  have hCS : ∀ v ∈ C, v ∈ E ∧ (L.gate k v).Pass 0 x ∧ L.tile v = t := by
    intro v hv
    have := Finset.mem_filter.1 (hCsub hv)
    have h2 := Finset.mem_filter.1 this.1
    exact ⟨h2.1, h2.2, this.2⟩
  have hw : ∀ v, ∃ a : Finset (LcIdx K V), v ∈ C →
      a ∈ L.lcAnc k v ∧ ∀ i ∈ a, (L.lcBank i).Pass 0 x ∧ i ∈ L.lcEvalGates x ∧ (i.1 : ℕ) < k := by
    intro v
    by_cases hv : v ∈ C
    · obtain ⟨a, ha, h⟩ := L.lc_ladder_witness hR x hk (hCS v hv).1
      exact ⟨a, fun _ => ⟨ha, h⟩⟩
    · exact ⟨∅, fun h => absurd h hv⟩
  choose a ha using hw
  have hf : ∀ v ∈ C, insert (lcGi k v false) (a v) ∈ L.lcFull k v := by
    intro v hv
    exact Finset.mem_image.2 ⟨a v, (ha v hv).1, rfl⟩
  have hmem := L.lc_mem_unionChains k C _ hf
  refine ⟨C.biUnion (fun v => insert (lcGi k v false) (a v)), ?_, ?_⟩
  · unfold lcDeclCl
    rw [hcap]
    simp only
    refine Finset.mem_biUnion.2 ⟨C, ?_, hmem⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun v hv => L.lc_eval_sub_bank hR k x (hCS v hv).1, hCcard⟩, ?_⟩
    apply Finset.card_le_one.2
    intro u hu w hw'
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.1 hw'
    rw [(hCS v1 hv1).2.2, (hCS v2 hv2).2.2]
  · intro i hi
    obtain ⟨v, hv, hi⟩ := Finset.mem_biUnion.1 hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨?_, ?_⟩
      · rw [L.lc_bank_false hk]; exact (hCS v hv).2.1
      · rw [L.lc_mem_evalGates]
        refine ⟨?_, fun h => by simp [lcGi] at h⟩
        show v ∈ L.lcEval ((lcFin K k : Fin (K + 1)) : ℕ) x
        rw [lc_lcFin_val hk]; exact (hCS v hv).1
    · exact ⟨(ha v hv).2 i hi |>.1, (ha v hv).2 i hi |>.2.1⟩

end Ladder

end GwPaper.Lc

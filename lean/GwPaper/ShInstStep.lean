-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShInsts

/-!
# ShInstStep: one step of instant-level predictability (pure list lemma)


Statement `insts_step`: let `U, V` be position lists, `P = lpad (instsOf U)` (instants of `U` in
first-occurrence order, then the rest). Suppose `U[n] = t`, all positions of `U.take n` lie in the
first `i` instants of `P`, `t`'s instant does not, and `V.take (n+1) = U.take (n+1)`. Then
`(lpad (instsOf V)).take (i+1) = P.take (i+1)`.

## Proof plan
Let `P = lpad (instsOf U)`, `J = instsOf (U.take n)`.
1. `hJP : J <+: P` from `instsOf_take_prefix U n` and `prefix_lpad`; `hPnd : P.Nodup`
   (`Prog.lpad_nodup (nodup_instsOf U)`).
2. `hJsub : ∀ b ∈ J, b ∈ P.take i`: `mem_instsOf` gives `(b, a) ∈ U.take n`, apply `hin`.
3. `hJlen : J.length ≤ i`: by contradiction; if `i < J.length`, then `J[i]? = P[i]?`
   (`J = P.take J.length`, `take_length_of_prefix`, `List.getElem?_take`), so `P[i]? = some b` with
   `b ∈ J ⊆ P.take i`, contradicting `Prog.not_mem_take_of_getElem? hPnd`.
4. `ht1 : t.1 ∉ J` (else `t.1 ∈ P.take i` by `hJsub`).
5. `J' := instsOf (U.take (n+1)) = J ++ [t.1]` (`instsOf_take_succ`, `Prog.addNew`, `if_neg ht1`).
   `hJ'P : J' <+: P` (`instsOf_take_prefix` + `prefix_lpad`), so `P[J.length]? = some t.1`
   (`take_length_of_prefix`, `List.getElem?_take`, `List.getElem?_append_right`/`concat`).
6. `J.length = i`: if `J.length < i` then `t.1 ∈ P.take i` (`Prog.mem_take_of_getElem?`), contra `hout`.
7. Hence `P.take (i+1) = J'` (`take_length_of_prefix hJ'P` with `J'.length = i + 1`).
8. For `V`: `instsOf (V.take (n+1)) = J'` (rewrite with `hUV`); `J' <+: lpad (instsOf V)` likewise;
   so `(lpad (instsOf V)).take (i+1) = J'` by `take_length_of_prefix`. Combine with 7.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] [Fintype B] {r : ℕ}

theorem insts_step (U V : List (B × Fin r)) (n i : ℕ) (t : B × Fin r) (hn : U[n]? = some t)
    (hUV : V.take (n + 1) = U.take (n + 1))
    (hin : ∀ s ∈ U.take n, s.1 ∈ (lpad (instsOf U)).take i)
    (hout : t.1 ∉ (lpad (instsOf U)).take i) :
    (lpad (instsOf V)).take (i + 1) = (lpad (instsOf U)).take (i + 1) := by
  set P := lpad (instsOf U) with hP
  set J := instsOf (U.take n) with hJ
  have hJP : J <+: P := (instsOf_take_prefix U n).trans (prefix_lpad _)
  have hPnd : P.Nodup := Prog.lpad_nodup (nodup_instsOf U)
  have hJsub : ∀ b ∈ J, b ∈ P.take i := by
    intro b hb
    obtain ⟨a, ha⟩ := (mem_instsOf _ _).mp hb
    exact hin (b, a) ha
  have hJtake : P.take J.length = J := take_length_of_prefix hJP
  have hJlen : J.length ≤ i := by
    by_contra hlt
    push_neg at hlt
    have h1 : J[i]? = P[i]? := by
      rw [← hJtake, List.getElem?_take_of_lt hlt]
    have h2 : J[i]? = some J[i] := List.getElem?_eq_getElem hlt
    rw [h2] at h1
    exact Prog.not_mem_take_of_getElem? hPnd h1.symm (hJsub _ (List.getElem_mem hlt))
  have ht1 : t.1 ∉ J := fun h => hout (hJsub _ h)
  have hJ' : instsOf (U.take (n + 1)) = J ++ [t.1] := by
    rw [instsOf_take_succ U n t hn]
    unfold addNew
    rw [if_neg ht1]
  have hJ'P : J ++ [t.1] <+: P := hJ' ▸ (instsOf_take_prefix U (n + 1)).trans (prefix_lpad _)
  have hlen' : (J ++ [t.1]).length = J.length + 1 := by simp
  have hT : P.take (J.length + 1) = J ++ [t.1] := by
    have := take_length_of_prefix hJ'P
    rwa [hlen'] at this
  have hPget : P[J.length]? = some t.1 := by
    have h1 : (P.take (J.length + 1))[J.length]? = P[J.length]? :=
      List.getElem?_take_of_lt (Nat.lt_succ_self _)
    rw [hT] at h1
    rw [← h1]
    simp
  have hJeq : J.length = i := by
    by_contra hne
    exact hout (Prog.mem_take_of_getElem? hPget (by omega))
  have hV : instsOf (V.take (n + 1)) = J ++ [t.1] := by rw [hUV]; exact hJ'
  have hJ'V : J ++ [t.1] <+: lpad (instsOf V) :=
    hV ▸ (instsOf_take_prefix V (n + 1)).trans (prefix_lpad _)
  have hT2 : (lpad (instsOf V)).take (J.length + 1) = J ++ [t.1] := by
    have := take_length_of_prefix hJ'V
    rwa [hlen'] at this
  rw [hJeq] at hT hT2
  rw [hT2, hT]

end GwPaper.Sg

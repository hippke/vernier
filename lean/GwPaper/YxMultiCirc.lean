-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCircSubst
import GwPaper.YxDefs

/-!
# Yx: several circuits on disjoint input blocks (deterministic layer of `multiTest`) (package)

`mtStack Q K N0 R0 k` runs the circuits `Q 0, ..., Q (k-1)`, copy `i` reading its input `p` at `mtIn K N0 R0 i p`, and
records the (sanitised) output `0` of each copy. Its size is `∑_{i<k} |Q i|`; on any input `x` with
`x (K N0 + K R0) = false` its output `i` equals `(Q i).out (x ∘ mtIn K N0 R0 i) 0` (no well-formedness of `Q i` is
needed: forward gate references read `false` both in `Q i` and in the stack, and an output referring to a missing gate
is replaced by the `false` input). `multiTest` then evaluates the combiner on these outputs. Checked by `#eval`
(four kinds of copies, including an output that refers to a missing gate, `K ≤ 4`, all inputs).

Proof plan.
* Sizes: induction on `k`; `mtStack` step gates are `((Q k).subst ⟨prev, []⟩ σ).gates` of length `prev.length + |Q k|`
  (`yw_subst_size`, `Circ.size`); `Finset.sum_range_succ`. Outputs length: `List.length_append`.
* `yx_mtStack_outs_lt`: induction; old outputs stay below the (longer) length; the new output is `.gt (off + g)` only
  when `g < |Q k|`.
* `yx_mtStack_out`: induction on `k`. For `i < k` (old copy): `yw_wval_append` (the old output refers to a gate
  `< prev.length` by `yx_mtStack_outs_lt`), `List.getD_append`. For `i = k`: write the gate list as
  `(Q k).subst ⟨prev, []⟩ σ` and use `yw_subst_out` with `σ i = .inp (mtIn ..)` (`hσ` trivial) — but on the
  output wire `mtOut` instead of `outs.map remap`: case on `(Q k).outs[0]?`: `.inp i` (`wval` of `.inp`), `.gt g` with
  `g < |Q k|` (this is `Wire.remap σ prev.length (.gt g)`, so `yw_subst_out`'s computation applies; equivalently the
  private fold lemma reproved here: `gvals x (prev ++ map remap gs) = gvals x prev ++ gvals (x ∘ mtIn) gs`), `.gt g` with
  `g ≥ |Q k|` (both sides `false`: `List.getD_eq_default` with `yw_gvals_length`, and `hx`), `none` (both `false`).
* `yx_multiTest_size`: `yw_subst_size`, `yx_mtStack_length`. `yx_multiTest_out`: `yw_subst_out` (hσ from
  `yx_mtStack_outs_lt` and `List.getD_mem`/default `.inp`), `Circ.out` of `Fc` with the input function
  `fun i => if i < K then (stack output i) else x (K N0 + K R0)`; `yx_mtStack_out` and `hx`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private theorem yx_getD_wire (l : List Wire) (d : Wire) (i : ℕ) (hd : ∀ g, d ≠ Wire.gt g) (n : ℕ)
    (hn : ∀ w ∈ l, ∀ g, w = Wire.gt g → g < n) : ∀ g, l.getD i d = Wire.gt g → g < n := by
  intro g hg
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h] at hg
    exact hn _ (List.getElem_mem h) g hg
  · rw [List.getD_eq_default _ _ (by omega)] at hg
    exact absurd hg (hd g)

theorem yx_mtStack_length (Q : ℕ → Circ) (K N0 R0 k : ℕ) :
    (mtStack Q K N0 R0 k).1.length = ∑ i ∈ Finset.range k, (Q i).size := by
  induction k with
  | zero => simp [mtStack]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have := yw_subst_size (Q k) ⟨(mtStack Q K N0 R0 k).1, []⟩ (fun i => .inp (mtIn K N0 R0 k i))
    simp only [Circ.size] at this
    simpa [mtStack, Circ.size] using this

theorem yx_mtStack_outs_length (Q : ℕ → Circ) (K N0 R0 k : ℕ) : (mtStack Q K N0 R0 k).2.length = k := by
  induction k with
  | zero => simp [mtStack]
  | succ k ih => simp [mtStack, ih]

theorem yx_mtStack_outs_lt (Q : ℕ → Circ) (K N0 R0 k : ℕ) :
    ∀ w ∈ (mtStack Q K N0 R0 k).2, ∀ g, w = Wire.gt g → g < (mtStack Q K N0 R0 k).1.length := by
  induction k with
  | zero => simp [mtStack]
  | succ k ih =>
    have hl : (mtStack Q K N0 R0 (k + 1)).1.length =
        (mtStack Q K N0 R0 k).1.length + (Q k).size := by
      have := yw_subst_size (Q k) ⟨(mtStack Q K N0 R0 k).1, []⟩ (fun i => .inp (mtIn K N0 R0 k i))
      simpa [mtStack, Circ.size] using this
    intro w hw g hg
    rw [hl]
    simp only [mtStack, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · have := ih w hw g hg
      omega
    · subst hw
      unfold mtOut at hg
      split at hg
      · cases hg
      · rename_i g' _
        split at hg
        · cases hg
          omega
        · cases hg
      · cases hg

private theorem yx_mt_gate_val (Q : ℕ → Circ) (K N0 R0 k : ℕ) (x : ℕ → Bool) (g : ℕ) :
    (gvals x (mtStack Q K N0 R0 (k + 1)).1).getD ((mtStack Q K N0 R0 k).1.length + g) false =
      (gvals (fun p => x (mtIn K N0 R0 k p)) (Q k).gates).getD g false := by
  have h := yw_subst_out (⟨(Q k).gates, [Wire.gt g]⟩ : Circ) ⟨(mtStack Q K N0 R0 k).1, []⟩
    (fun i => .inp (mtIn K N0 R0 k i)) (by intro i g h; cases h) x 0
  simpa [Circ.out, Circ.subst, Circ.size, mtStack, wval, Wire.remap] using h

theorem yx_mtStack_out (Q : ℕ → Circ) (K N0 R0 : ℕ) (x : ℕ → Bool) (hx : x (K * N0 + K * R0) = false)
    (k i : ℕ) (hi : i < k) :
    wval x (gvals x (mtStack Q K N0 R0 k).1) ((mtStack Q K N0 R0 k).2.getD i (Wire.inp (K * N0 + K * R0))) =
      (Q i).out (fun p => x (mtIn K N0 R0 i p)) 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlen := yx_mtStack_outs_length Q K N0 R0 k
    have hgates : (mtStack Q K N0 R0 (k + 1)).1 = (mtStack Q K N0 R0 k).1 ++
        ((Q k).gates.map (Gate.remap (fun i => .inp (mtIn K N0 R0 k i)) (mtStack Q K N0 R0 k).1.length)) := rfl
    have houts : (mtStack Q K N0 R0 (k + 1)).2 = (mtStack Q K N0 R0 k).2 ++
        [mtOut (Q k) K N0 R0 k (mtStack Q K N0 R0 k).1.length] := rfl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [houts, hgates, List.getD_append _ _ _ _ (by omega)]
      rw [yw_wval_append _ _ _ _
        (yx_getD_wire _ _ i (fun g h => by cases h) _ (yx_mtStack_outs_lt Q K N0 R0 k))]
      exact ih hlt
    · subst heq
      rw [houts, List.getD_append_right _ _ _ _ (by omega)]
      have : i - (mtStack Q K N0 R0 i).2.length = 0 := by omega
      rw [this]
      simp only [List.getD_cons_zero]
      unfold mtOut
      unfold Circ.out
      cases hc : (Q i).outs[0]? with
      | none => simpa [wval] using hx
      | some w =>
        cases w with
        | inp j => simp [wval]
        | gt g =>
          simp only
          by_cases hg : g < (Q i).size
          · rw [if_pos hg]
            simp only [wval]
            exact yx_mt_gate_val Q K N0 R0 i x g
          · rw [if_neg hg]
            simp only [wval]
            rw [hx, List.getD_eq_default _ _ (by rw [yw_gvals_length]; simpa [Circ.size] using hg)]

theorem yx_multiTest_size (Q : ℕ → Circ) (Fc : Circ) (K N0 R0 : ℕ) :
    (multiTest Q Fc K N0 R0).C.size = ∑ i ∈ Finset.range K, (Q i).size + Fc.size := by
  have := yw_subst_size Fc ⟨(mtStack Q K N0 R0 K).1, (mtStack Q K N0 R0 K).2⟩
    (fun i => if i < K then (mtStack Q K N0 R0 K).2.getD i (.inp (K * N0 + K * R0))
        else .inp (K * N0 + K * R0))
  simp only [Circ.size] at this
  show (Fc.subst _ _).gates.length = _
  simp only [Circ.size] at this ⊢
  rw [this, yx_mtStack_length]
  rfl

theorem yx_multiTest_out (Q : ℕ → Circ) (Fc : Circ) (K N0 R0 : ℕ) (x : ℕ → Bool)
    (hx : x (K * N0 + K * R0) = false) :
    (multiTest Q Fc K N0 R0).C.out x 0 =
      Fc.out (fun i => if i < K then (Q i).out (fun p => x (mtIn K N0 R0 i p)) 0 else false) 0 := by
  have hlen := yx_mtStack_outs_length Q K N0 R0 K
  show (Fc.subst _ _).out x 0 = _
  rw [yw_subst_out]
  · congr 1
    funext i
    by_cases hi : i < K
    · simp only [if_pos hi]
      exact yx_mtStack_out Q K N0 R0 x hx K i hi
    · simp only [if_neg hi, wval]
      exact hx
  · intro i g h
    by_cases hi : i < K
    · simp only [if_pos hi] at h
      exact yx_getD_wire _ _ i (fun g h => by cases h) _ (yx_mtStack_outs_lt Q K N0 R0 K) g h
    · simp only [if_neg hi] at h
      cases h

end GwPaper.Yw

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabInterp
import GwExponent.Algebra.SpineChainSupp

/-!
# Chain terms as sums over down-paths (package `StabPathSum`)

Source: STABLE.md Thm 3.1 (iii) and Thm 3.3 ("grouping parse trees by (level-d occurrence, its reduced path, placement)"); MLS Lemma 3.1.
For every circuit (no hypothesis) and every nonempty chain `c`, `T_c` is the sum over all down-paths `ρ` from the output of the path chain
values `pcOut C ρ c` (the spine recursion of `spMul`/`spStop` with the heavy factor fixed by the path).

Proof plan. Generalise to gates: for `k`, `L ≥ k + 1`, `I`, `n0`, nonempty `ch`:
`spv ((spI j).val C.gates k) I n0 ch w = ∑_{ρ ∈ blists L} pc C ρ (k+1) (.gate k) I n0 ch w`, by strong induction on `k`
(`Interp.val_eq_step`): `add`: `spv` of a sum is the sum (`spI.add`), `blists (L)` splits into `[]` (contributes `0`) and
`false :: ρ'`, `true :: ρ'` (`blists`, `Finset.sum_insert`, `Finset.sum_union` with disjoint images, `Finset.sum_image` by `List.cons`
injectivity), induction for the operand (`L - 1 ≥ k' + 1`; invalid operands read `zero`, whose chain value is `0`, and `pc` gives `0`).
`mul`: unfold `spMul`/`spStop`; for each `I₁` the heavy side is fixed, the other side contributes its component (`stab_spI_opd_fst`),
the `spStop` cases match the `if`-cases of `pc`: recursion (induction), component at the last level (only `ρ' = []` contributes:
`Finset.sum_ite_eq`), next level `spv p S |S| rest` (induction). Paths longer than needed give `0` (they never exhaust). Then the output:
`chainTerm C c = spv ((spI j).run C) univ j c` and `Interp.run_eq_opd`; case on `C.out`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the chain semantics is `spMul`. -/
private theorem spI_mul_apply {j : ℕ} (p q : SpVal ι j) : (spI j).mul p q = spMul p q := rfl

/-- The empty path is one of the paths of every `blists L`. -/
private theorem pathSum_nil_mem (L : ℕ) : ([] : List Bool) ∈ blists L := by
  cases L <;> simp [blists]

/-- Splitting a sum over `blists (L + 1)` according to the first letter of the path. -/
private theorem pathSum_blists_succ (f : List Bool → ℝ) (L : ℕ) :
    ∑ ρ ∈ blists (L + 1), f ρ = f [] + (∑ ρ ∈ blists L, f (false :: ρ)) + ∑ ρ ∈ blists L, f (true :: ρ) := by
  have hdisj : Disjoint ((blists L).image (List.cons false)) ((blists L).image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hy
    simp at hb
  have hnot : ([] : List Bool) ∉ (blists L).image (List.cons false) ∪ (blists L).image (List.cons true) := by
    simp
  rw [blists, Finset.sum_insert hnot, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  all_goals first
    | ring
    | (intro x _ y _ h; simpa using h)

/-- The empty path contributes nothing. -/
private theorem pathSum_pc_nil {j : ℕ} (C : Circuit ι) (pos : ℕ) (o : Opd ι) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (w : Fin j → ι) : pc C [] pos o I n0 ch w = 0 := by
  cases ch <;> simp [pc]

/-- Operand values: the chain value of an operand read at position `k` is the sum over down-paths, given the
statement for all earlier gates `k' < k`. -/
private theorem pathSum_opd {j : ℕ} (C : Circuit ι) (k L : ℕ)
    (ih : ∀ k' < k, ∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
      (w : Fin j → ι),
      spv ((spI j).val C.gates k') I n0 (S :: rest) w = ∑ ρ ∈ blists L, pc C ρ k (.gate k') I n0 (S :: rest) w)
    (o : Opd ι) (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
    (w : Fin j → ι) :
    spv ((spI j).opd ((spI j).pre C.gates k) o) I n0 (S :: rest) w =
      ∑ ρ ∈ blists L, pc C ρ k o I n0 (S :: rest) w := by
  cases o with
  | var i =>
    have h0 : ∀ ρ, pc C ρ k (.var i) I n0 (S :: rest) w = 0 := by
      intro ρ; cases ρ <;> simp [pc]
    simp [h0, spv, Interp.opd, spI]
  | const c =>
    have h0 : ∀ ρ, pc C ρ k (.const c) I n0 (S :: rest) w = 0 := by
      intro ρ; cases ρ <;> simp [pc]
    simp [h0, spv, Interp.opd, spI]
  | gate k' =>
    by_cases hk : k' < k
    · rw [Interp.opd_pre_gate, if_pos hk]
      exact ih k' hk I n0 S rest w
    · rw [Interp.opd_pre_gate, if_neg hk]
      have h0 : ∀ ρ, pc C ρ k (.gate k') I n0 (S :: rest) w = 0 := by
        intro ρ
        cases ρ with
        | nil => simp [pc]
        | cons s ρ => simp [pc, hk]
      simp [h0, spv, spI]

/-- Stopping sum at the last chain level, `rest = []`: the paths that stop at the component of the set `S`. -/
private theorem pathSum_stop_nil {j : ℕ} (C : Circuit ι) (k L : ℕ) (o : Opd ι)
    (hO : ∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (w : Fin j → ι),
      spv ((spI j).opd ((spI j).pre C.gates k) o) I n0 (S :: rest) w =
        ∑ ρ ∈ blists L, pc C ρ k o I n0 (S :: rest) w)
    (I1 S : Finset (Fin j)) (n0 : ℕ) (w : Fin j → ι) :
    ∑ ρ ∈ blists L, (if 2 * n0 < 3 * I1.card then pc C ρ k o I1 n0 [S] w
      else if I1 = S then (if ρ = [] then compO C j k o S w else 0) else 0)
      = spStop ((spI j).opd ((spI j).pre C.gates k) o) I1 n0 S [] w := by
  unfold spStop
  by_cases h1 : 2 * n0 < 3 * I1.card
  · simp only [h1, if_true]
    exact (hO I1 n0 S [] w).symm
  · by_cases h2 : I1 = S
    · subst h2
      have hfst := congrFun (stab_spI_opd_fst C (j := j) k o I1) w
      simp [h1, Finset.sum_ite_eq', pathSum_nil_mem L, spv, hfst]
    · simp [h1, h2]


/-- Stopping sum at a chain level followed by `T :: rest`: the paths that recurse into the next chain level. -/
private theorem pathSum_stop_cons {j : ℕ} (C : Circuit ι) (k L : ℕ) (o : Opd ι)
    (hO : ∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (w : Fin j → ι),
      spv ((spI j).opd ((spI j).pre C.gates k) o) I n0 (S :: rest) w =
        ∑ ρ ∈ blists L, pc C ρ k o I n0 (S :: rest) w)
    (I1 S T : Finset (Fin j)) (rest : List (Finset (Fin j))) (n0 : ℕ) (w : Fin j → ι) :
    ∑ ρ ∈ blists L, (if 2 * n0 < 3 * I1.card then pc C ρ k o I1 n0 (S :: T :: rest) w
      else if I1 = S then pc C ρ k o S S.card (T :: rest) w else 0)
      = spStop ((spI j).opd ((spI j).pre C.gates k) o) I1 n0 S (T :: rest) w := by
  unfold spStop
  by_cases h1 : 2 * n0 < 3 * I1.card
  · simp only [h1, if_true]
    exact (hO I1 n0 S (T :: rest) w).symm
  · by_cases h2 : I1 = S
    · subst h2
      simp only [h1, if_false, if_true]
      exact (hO I1 I1.card T rest w).symm
    · simp [h1, h2]

/-- Gate values: the chain value of gate `k` is the sum over down-paths of length `≤ L`, for every position `pos > k`
(strong induction on `k`). -/
private theorem pathSum_gate {j : ℕ} (C : Circuit ι) (k : ℕ) :
    ∀ L, k + 1 ≤ L → ∀ pos, k < pos → ∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j))
      (rest : List (Finset (Fin j))) (w : Fin j → ι),
      spv ((spI j).val C.gates k) I n0 (S :: rest) w = ∑ ρ ∈ blists L, pc C ρ pos (.gate k) I n0 (S :: rest) w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro L hL pos hpos I n0 S rest w
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have ihL : ∀ k' < k, ∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
      (w : Fin j → ι),
      spv ((spI j).val C.gates k') I n0 (S :: rest) w = ∑ ρ ∈ blists L', pc C ρ k (.gate k') I n0 (S :: rest) w :=
    fun k' hk' I n0 S rest w => ih k' hk' L' (by omega) k (by omega) I n0 S rest w
  rcases hg : C.gates[k]? with _ | g
  · have hk : C.gates.length ≤ k := by
      by_contra h
      push_neg at h
      rw [List.getElem?_eq_getElem h] at hg
      cases hg
    have h1 : ∀ ρ, pc C ρ pos (.gate k) I n0 (S :: rest) w = 0 := by
      intro ρ
      cases ρ with
      | nil => simp [pc]
      | cons s ρ => simp [pc, hg]
    rw [Interp.val_of_le _ _ hk]
    simp [h1, spv, spI]
  · have hk : k < C.gates.length := by
      by_contra h
      push_neg at h
      rw [List.getElem?_eq_none h] at hg
      cases hg
    have hgk : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg
      exact Option.some.inj hg
    rw [Interp.val_eq_step _ _ hk, hgk]
    cases g with
    | add a b =>
      have hpc : ∀ s ρ, pc C (s :: ρ) pos (.gate k) I n0 (S :: rest) w =
          pc C ρ k (if s then b else a) I n0 (S :: rest) w := by
        intro s ρ
        simp [pc, hpos, hg]
      have e1 : ∑ ρ ∈ blists L', pc C (false :: ρ) pos (.gate k) I n0 (S :: rest) w =
          spv ((spI j).opd ((spI j).pre C.gates k) a) I n0 (S :: rest) w := by
        rw [pathSum_opd C k L' ihL a I n0 S rest w]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [hpc]
        rfl
      have e2 : ∑ ρ ∈ blists L', pc C (true :: ρ) pos (.gate k) I n0 (S :: rest) w =
          spv ((spI j).opd ((spI j).pre C.gates k) b) I n0 (S :: rest) w := by
        rw [pathSum_opd C k L' ihL b I n0 S rest w]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [hpc]
        rfl
      rw [pathSum_blists_succ, pathSum_pc_nil, zero_add, e1, e2]
      rfl
    | mul a b =>
      rw [pathSum_blists_succ, pathSum_pc_nil, zero_add]
      have hA := pathSum_opd C k L' ihL a
      have hB := pathSum_opd C k L' ihL b
      simp only [pc, hpos, hg, Bool.false_eq_true, ite_false, ite_true, if_true, if_false,
        Interp.step, spv, spI_mul_apply, spMul]
      rw [← Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun I1 _ => ?_)
      rcases rest with _ | ⟨T, rest⟩
      · by_cases hc : (I \ I1).card ≤ I1.card
        · simp only [hc, ite_true, ite_false, if_true, if_false, add_zero, zero_add, ← Finset.sum_mul]
          rw [pathSum_stop_nil C k L' a hA I1 S n0 w, stab_spI_opd_fst]
        · simp only [hc, ite_true, ite_false, if_true, if_false, add_zero, zero_add, ← Finset.mul_sum]
          rw [pathSum_stop_nil C k L' b hB (I \ I1) S n0 w, stab_spI_opd_fst]
      · by_cases hc : (I \ I1).card ≤ I1.card
        · simp only [hc, ite_true, ite_false, if_true, if_false, add_zero, zero_add, ← Finset.sum_mul]
          rw [pathSum_stop_cons C k L' a hA I1 S T rest n0 w, stab_spI_opd_fst]
        · simp only [hc, ite_true, ite_false, if_true, if_false, add_zero, zero_add, ← Finset.mul_sum]
          rw [pathSum_stop_cons C k L' b hB (I \ I1) S T rest n0 w, stab_spI_opd_fst]

theorem stab_pathSum_val (C : Circuit ι) {j : ℕ} (k : ℕ) (L : ℕ) (hL : k + 1 ≤ L) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (hch : ch ≠ []) (w : Fin j → ι) :
    spv ((spI j).val C.gates k) I n0 ch w = ∑ ρ ∈ blists L, pc C ρ (k + 1) (.gate k) I n0 ch w := by
  cases ch with
  | nil => exact absurd rfl hch
  | cons S rest => exact pathSum_gate C k L hL (k + 1) (by omega) I n0 S rest w

theorem stab_chainTerm_pathSum (C : Circuit ι) {j : ℕ} (c : List (Finset (Fin j))) (hc : c ≠ []) (L : ℕ)
    (hL : C.size + 1 ≤ L) (w : Fin j → ι) :
    chainTerm C c w = ∑ ρ ∈ blists L, pcOut C ρ c w := by
  cases c with
  | nil => exact absurd rfl hc
  | cons S rest =>
    exact pathSum_opd C C.size L
      (fun k' hk' I n0 S rest w => pathSum_gate C k' L (by omega) C.size hk' I n0 S rest w)
      C.out univ j S rest w

end GwExponent.Algebra

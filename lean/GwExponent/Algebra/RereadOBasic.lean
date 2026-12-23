-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# Oblivious programs: running, hard-wiring, pipelines, switch counts (package `RereadOBasic`)

Source: REREAD.md sect. 2 (model), Thm 2 Step 2 ("M_c, M with X_C = c hard-wired, is oblivious and never probes C");
PIPE2.md sect. 2 (two-order streaming pipeline: the state at the end of a pass is the start of the next);
`Streaming/Defs.lean` (`Machine.run`, `switches`).

Statements.
* `runFrom_append`: running `P ++ Q` is running `P`, then `Q`.
* `run_hardwire`: `(O.hardwire C c).run x = O.run (merge C c x)`; `acc_hardwire` likewise.
* `reads_hardwire`: `(O.hardwire C c).reads = O.reads.filter (· ∉ C)`.
* `pipeline_run`: the run of a pipeline is the fold of the passes `ML.1.pass ML.2`.
* `pipeline_reads`: `(pipeline i S a).reads = (S.map Prod.snd).flatten`.
* `pipeline_replicate_acc`: `p` copies of `(M, order)` give exactly `M.acc order p` (consistency with
  `Streaming.Main`).
* `switches_append_le`: `switches blk (L₁ ++ L₂) ≤ switches blk L₁ + switches blk L₂ + 1`.
* `switches_flatten_le`: `switches blk Ls.flatten + 1 ≤ ∑_{L ∈ Ls} (switches blk L + 1)` (as a list sum).

Proof plan.
* `runFrom_append`: induction on `P` generalising `s` (`runFrom`, `List.cons_append`).
* `run_hardwire`: prove `∀ P s, runFrom x (P.map g) s = runFrom (merge C c x) P s` (`g` the map in `hardwire`) by
  induction on `P`: case `af.1 = none`: same instruction, `bitAt` of `none` is `false` both sides; case `some j`,
  `j ∈ C`: internal step applies `af.2 s (c j)`, and `bitAt (merge C c x) (some j) = c j` (`merge`, `if_pos`);
  `j ∉ C`: `merge` gives `x j` (`if_neg`). `acc_hardwire`: unfold `acc`, rewrite.
* `reads_hardwire`: induction on `O.prog` (`List.filterMap_cons`, `List.filter_cons`), same case split.
* `pipeline_run`: `runFrom_append` over `List.flatMap_cons`; for one stage, induction on the order
  (`Machine.pass`, `List.foldl_cons`, `bitAt` of `some j`).
* `pipeline_reads`: `List.filterMap` of a `flatMap` of `map (some j, _)` (`List.filterMap_flatMap` or induction).
* `pipeline_replicate_acc`: `pipeline_run` + `List.foldl` over `List.replicate` equals `(M.pass order x)^[p]`
  (induction on `p`, `Function.iterate_succ_apply`, `List.replicate_succ`), then `Machine.run`, `Machine.acc`.
* `switches_append_le`: `switches` counts adjacent unequal pairs in `L.zip L.tail`; `(L₁ ++ L₂).zip (L₁ ++ L₂).tail`
  consists of the pairs of `L₁`, at most one junction pair, the pairs of `L₂`. Easiest: induction on `L₁` using the
  recursion `switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t)` (prove it first,
  as the private `switches_cons_cons` of `Streaming/Simulation.lean`), and `switches blk [a] = 0`, `switches blk [] = 0`.
* `switches_flatten_le` (for `Ls ≠ []`; for `Ls = []` the left side is `1` and the right side `0`): induction on
  `Ls`; singleton `[L]`: `List.flatten_singleton`; `L :: L' :: t`: `List.flatten_cons`, `switches_append_le`, IH on
  `L' :: t`, `List.map_cons`, `List.sum_cons`, `omega`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace OMachine

variable {ι St : Type*}

/-- Running a concatenation is running the first part, then the second. -/
theorem runFrom_append (x : ι → Bool) (P Q : List (Option ι × (St → Bool → St))) (s : St) :
    runFrom x (P ++ Q) s = runFrom x Q (runFrom x P s) := by
  induction P generalizing s with
  | nil => rfl
  | cons af P ih =>
    simp only [List.cons_append, runFrom]
    exact ih _

/-- The instruction that `hardwire C c` puts in place of the instruction `af`. -/
private def hwInstr [DecidableEq ι] (C : Finset ι) (c : ι → Bool)
    (af : Option ι × (St → Bool → St)) : Option ι × (St → Bool → St) :=
  match af.1 with
  | some j => if j ∈ C then ((none : Option ι), fun s _ => af.2 s (c j)) else af
  | none => af

/-- Running the hard-wired program is running the original one with the bits of `C` overwritten by `c`. -/
private lemma runFrom_map_hwInstr [DecidableEq ι] (C : Finset ι) (c x : ι → Bool)
    (P : List (Option ι × (St → Bool → St))) (s : St) :
    runFrom x (P.map (hwInstr C c)) s = runFrom (merge C c x) P s := by
  induction P generalizing s with
  | nil => rfl
  | cons af P ih =>
    obtain ⟨a, f⟩ := af
    cases a with
    | none => simp only [List.map_cons, hwInstr, runFrom, bitAt, ih]
    | some j =>
      by_cases hj : j ∈ C
      · simp [List.map_cons, hwInstr, runFrom, bitAt, ih, merge, hj]
      · simp [List.map_cons, hwInstr, runFrom, bitAt, ih, merge, hj]

/-- The address list of the hard-wired program is the original one with the members of `C` removed. -/
private lemma filterMap_fst_map_hwInstr [DecidableEq ι] (C : Finset ι) (c : ι → Bool)
    (P : List (Option ι × (St → Bool → St))) :
    (P.map (hwInstr C c)).filterMap Prod.fst = (P.filterMap Prod.fst).filter (fun j => decide (j ∉ C)) := by
  induction P with
  | nil => rfl
  | cons af P ih =>
    obtain ⟨a, f⟩ := af
    cases a with
    | none => simp [List.map_cons, hwInstr, ih]
    | some j =>
      by_cases hj : j ∈ C
      · simp [List.map_cons, hwInstr, ih, hj]
      · simp [List.map_cons, hwInstr, ih, hj]

theorem run_hardwire [DecidableEq ι] (C : Finset ι) (c : ι → Bool) (O : OMachine ι St) (x : ι → Bool) :
    (O.hardwire C c).run x = O.run (merge C c x) := by
  exact runFrom_map_hwInstr C c x O.prog O.init

theorem acc_hardwire [DecidableEq ι] (C : Finset ι) (c : ι → Bool) (O : OMachine ι St) (x : ι → Bool) :
    (O.hardwire C c).acc x = O.acc (merge C c x) := by
  unfold acc
  show (if O.accept ((O.hardwire C c).run x) then (1 : ℝ) else 0) =
    if O.accept (O.run (merge C c x)) then 1 else 0
  rw [run_hardwire]

theorem reads_hardwire [DecidableEq ι] (C : Finset ι) (c : ι → Bool) (O : OMachine ι St) :
    (O.hardwire C c).reads = O.reads.filter (fun j => decide (j ∉ C)) := by
  exact filterMap_fst_map_hwInstr C c O.prog

/-- One pass of a streaming machine, written as a program of single reads. -/
private lemma runFrom_map_step (M : Machine ι St) (L : List ι) (x : ι → Bool) (s : St) :
    runFrom x (L.map (fun j => ((some j : Option ι), fun s b => M.step s j b))) s = M.pass L x s := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih => exact ih _

/-- The program of a list of stages is the fold of their passes. -/
private lemma runFrom_flatMap_stages (x : ι → Bool) (S : List (Machine ι St × List ι)) (s : St) :
    runFrom x (S.flatMap (fun ML => ML.2.map (fun j => ((some j : Option ι), fun s b => ML.1.step s j b)))) s
      = S.foldl (fun s ML => ML.1.pass ML.2 x s) s := by
  induction S generalizing s with
  | nil => rfl
  | cons ML S ih =>
    rw [List.flatMap_cons, runFrom_append, runFrom_map_step, List.foldl_cons]
    exact ih _

/-- The address list of a single stage is its order. -/
private lemma filterMap_fst_map_some (L : List ι) (g : ι → St → Bool → St) :
    (L.map (fun j => ((some j : Option ι), g j))).filterMap Prod.fst = L := by
  induction L with
  | nil => rfl
  | cons j L ih => simp [ih]

/-- The address list of a list of stages is the concatenation of their orders. -/
private lemma reads_flatMap_stages (S : List (Machine ι St × List ι)) :
    (S.flatMap (fun ML => ML.2.map (fun j => ((some j : Option ι), fun s b => ML.1.step s j b)))).filterMap
      Prod.fst = (S.map Prod.snd).flatten := by
  induction S with
  | nil => rfl
  | cons ML S ih =>
    rw [List.flatMap_cons, List.filterMap_append, List.map_cons, List.flatten_cons, ih]
    congr 1
    exact filterMap_fst_map_some ML.2 (fun j s b => ML.1.step s j b)

/-- The fold of `p` identical passes is the `p`-fold iterate of one pass. -/
private lemma foldl_replicate_pass (M : Machine ι St) (order : List ι) (x : ι → Bool) (p : ℕ) (s : St) :
    (List.replicate p (M, order)).foldl (fun s ML => ML.1.pass ML.2 x s) s = (M.pass order x)^[p] s := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    simp only [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]
    exact ih _

theorem pipeline_run (init : St) (S : List (Machine ι St × List ι)) (accept : St → Bool)
    (x : ι → Bool) :
    (pipeline init S accept).run x = S.foldl (fun s ML => ML.1.pass ML.2 x s) init := by
  exact runFrom_flatMap_stages x S init

theorem pipeline_reads (init : St) (S : List (Machine ι St × List ι)) (accept : St → Bool) :
    (pipeline init S accept).reads = (S.map Prod.snd).flatten := by
  exact reads_flatMap_stages S

theorem pipeline_replicate_acc (M : Machine ι St) (order : List ι) (p : ℕ) (x : ι → Bool) :
    (pipeline M.init (List.replicate p (M, order)) M.accept).acc x = M.acc order p x := by
  have key : (pipeline M.init (List.replicate p (M, order)) M.accept).run x = M.run order p x := by
    rw [pipeline_run]
    exact foldl_replicate_pass M order x p M.init
  show (if M.accept ((pipeline M.init (List.replicate p (M, order)) M.accept).run x) then (1 : ℝ) else 0) =
    if M.accept (M.run order p x) then 1 else 0
  rw [key]

end OMachine

/-- Recursion of `switches` at the head of a list with at least two entries. -/
private lemma switches_cons_cons' {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (a b : ι) (t : List ι) :
    switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t) := by
  unfold switches
  by_cases h : blk a = blk b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- Prepending one entry adds at most one switch. -/
private lemma switches_cons_le' {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (a : ι) (L : List ι) :
    switches blk (a :: L) ≤ switches blk L + 1 := by
  cases L with
  | nil => simp [switches]
  | cons b t =>
    rw [switches_cons_cons']
    split_ifs <;> omega

/-- Induction on the first list for `switches_append_le`. -/
private lemma switches_append_aux {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (L₂ : List ι) :
    ∀ L₁ : List ι, switches blk (L₁ ++ L₂) ≤ switches blk L₁ + switches blk L₂ + 1
  | [] => by
    have h0 : switches blk ([] : List ι) = 0 := by simp [switches]
    rw [h0]
    show switches blk L₂ ≤ 0 + switches blk L₂ + 1
    omega
  | [a] => by
    have h0 : switches blk [a] = 0 := by simp [switches]
    rw [h0]
    have := switches_cons_le' blk a L₂
    show switches blk (a :: L₂) ≤ 0 + switches blk L₂ + 1
    omega
  | a :: b :: t => by
    have ih : switches blk (b :: (t ++ L₂)) ≤ switches blk (b :: t) + switches blk L₂ + 1 :=
      switches_append_aux blk L₂ (b :: t)
    show switches blk (a :: b :: (t ++ L₂)) ≤ switches blk (a :: b :: t) + switches blk L₂ + 1
    rw [switches_cons_cons', switches_cons_cons']
    split_ifs <;> omega

theorem switches_append_le {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (L₁ L₂ : List ι) :
    switches blk (L₁ ++ L₂) ≤ switches blk L₁ + switches blk L₂ + 1 := by
  exact switches_append_aux blk L₂ L₁

theorem switches_flatten_le {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (Ls : List (List ι))
    (hne : Ls ≠ []) :
    switches blk Ls.flatten + 1 ≤ (Ls.map (fun L => switches blk L + 1)).sum := by
  induction Ls with
  | nil => exact absurd rfl hne
  | cons L Ls ih =>
    cases Ls with
    | nil => simp
    | cons L' t =>
      have ih' := ih (List.cons_ne_nil L' t)
      have h1 := switches_append_le blk L (L' :: t).flatten
      simp only [List.flatten_cons, List.map_cons, List.sum_cons] at ih' h1 ⊢
      omega

end GwExponent.Algebra

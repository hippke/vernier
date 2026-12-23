-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshUnroll
import GwExponent.Algebra.FreshHorizon

/-!
# The run of an adaptive machine step by step (package `RereadRunPath`)

Source: REREAD.md sect. 2 (adaptive machine `a_t(v)`, `δ_t(v, b)`), as `AMachine` of part `Fresh` (step index = time,
every step reads). Input-semantics facts about `M.unroll 0 t M.init` needed by the cache simulation.

Statements (`σ_t = (M.unroll 0 t M.init).eval x`, `P_t = (M.unroll 0 t M.init).path x`).
* `unroll_eval_succ`: `σ_{t+1}` from `σ_t`: unchanged if halted; `(state, true)` if `query = none`;
  `(step t s (x j), false)` if `query t s = some j`.
* `unroll_path_succ`: `P_{t+1} = P_t ++ [(j, x j)]` if `σ_t` is not halted and `query t σ_t.1 = some j`, else `P_{t+1} = P_t`.
* `unroll_path_prefix`: `t ≤ T → P_t <+: P_T`.
* `unroll_path_length`: `σ_t.2 = false → P_t.length = t`.

Proof plan.
* `unroll_eval_succ`, `unroll_path_succ`: `AMachine.unroll_add M 0 t 1 M.init` (FreshUnroll), then
  `QTree.eval_bind` / `QTree.path_bind` (FreshTreeBasic); the continuation is `leaf σ_t` (halted: path `[]`) or
  `M.unroll t 1 σ_t.1`, which unfolds (`AMachine.unroll`) to `leaf (s, true)` or
  `node j (leaf (step t s false, false)) (leaf (step t s true, false))`; `QTree.eval`, `QTree.path`, `cases x j`.
* `unroll_path_prefix`: as `AMachine.unroll_reads_prefix` (FreshHorizon) but for `path`: induction on `T - t` with
  `unroll_path_succ` (`List.IsPrefix.trans`, `List.prefix_append`).
* `unroll_path_length`: `AMachine.unroll_reads_length_of_not_halted` and `QTree.reads = (path).map Prod.fst`
  (`List.length_map`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace AMachine

variable {ι St : Type*}

theorem unroll_eval_succ (M : AMachine ι St) (x : ι → Bool) (t : ℕ) :
    (M.unroll 0 (t + 1) M.init).eval x =
      (if ((M.unroll 0 t M.init).eval x).2 then (M.unroll 0 t M.init).eval x else
        match M.query t ((M.unroll 0 t M.init).eval x).1 with
        | none => (((M.unroll 0 t M.init).eval x).1, true)
        | some j => (M.step t ((M.unroll 0 t M.init).eval x).1 (x j), false)) := by
  rw [M.unroll_add 0 t 1 M.init, QTree.eval_bind]
  rcases hσ : (M.unroll 0 t M.init).eval x with ⟨st, b⟩
  cases b with
  | true => simp [QTree.eval]
  | false =>
    simp only [Bool.false_eq_true, ite_false, zero_add]
    cases hq : M.query t st with
    | none => simp [unroll, hq, QTree.eval]
    | some i => cases hxi : x i <;> simp [unroll, hq, QTree.eval, hxi]

theorem unroll_path_succ (M : AMachine ι St) (x : ι → Bool) (t : ℕ) :
    (M.unroll 0 (t + 1) M.init).path x =
      (M.unroll 0 t M.init).path x ++
        (if ((M.unroll 0 t M.init).eval x).2 then [] else
          match M.query t ((M.unroll 0 t M.init).eval x).1 with
          | none => []
          | some j => [(j, x j)]) := by
  rw [M.unroll_add 0 t 1 M.init, QTree.path_bind]
  rcases hσ : (M.unroll 0 t M.init).eval x with ⟨st, b⟩
  cases b with
  | true => simp [QTree.path]
  | false =>
    simp only [Bool.false_eq_true, ite_false, zero_add]
    cases hq : M.query t st with
    | none => simp [unroll, hq, QTree.path]
    | some i => simp [unroll, hq, QTree.path]

theorem unroll_path_prefix (M : AMachine ι St) (x : ι → Bool) {t T : ℕ} (h : t ≤ T) :
    (M.unroll 0 t M.init).path x <+: (M.unroll 0 T M.init).path x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : t + (d + 1) = (t + d) + 1 := by omega
    rw [hs, unroll_path_succ]
    exact ih.trans (List.prefix_append _ _)

theorem unroll_path_length (M : AMachine ι St) (x : ι → Bool) (t : ℕ)
    (h : ((M.unroll 0 t M.init).eval x).2 = false) : ((M.unroll 0 t M.init).path x).length = t := by
  have hl := M.unroll_reads_length_of_not_halted x 0 t M.init h
  unfold QTree.reads at hl
  rwa [List.length_map] at hl

end AMachine

end GwExponent.Algebra

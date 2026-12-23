-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Adaptive SQ algorithms: paths (package `SQTree`)

Source: SQ.md sect. 2.1, proof of Theorem 1 ("by induction on i the run with a_θ asks P_i and receives e_0(P_i),
so it ends with output b_r").

Statements.
* `path_length_le`: a tree of depth `≤ q` asks at most `q` queries on every run.
* `run_congr`, `path_congr`: if two oracles agree on the queries asked on the run with `a`, the runs coincide.
* `depthLe_mono`: `DepthLe` is monotone in `q`.

Proof plan.
* `path_length_le`: induction on the `DepthLe` derivation (`induction h with ...`); leaf: `simp [SQTree.path]`;
  node: `simp [SQTree.path]`, then `Nat.succ_le_succ (ih _)`.
* `path_congr`: induction on `t` (`induction t with | leaf b => rfl | node P k ih => ...`). At `node P k`:
  `SQTree.path`, the hypothesis at the head `P` gives `a' P = a P` (`List.mem_cons_self`), rewrite, then the IH for
  `k (a P)` with the tail hypothesis (`List.mem_cons_of_mem`). `run_congr`: the same induction (or from
  `path_congr`, but the direct induction is simpler).
* `depthLe_mono`: induction on the derivation, generalizing `q'`; at a node `q' = q'' + 1` by
  `obtain ⟨q'', rfl⟩ := Nat.exists_eq_add_of_le ...` (`q + 1 ≤ q'`), then `DepthLe.node`.
-/

open Finset

namespace GwExponent.Algebra

namespace SQTree

variable {Q : Type*}

/-- A run of a depth-`≤ q` tree asks at most `q` queries. -/
theorem path_length_le {t : SQTree Q} {q : ℕ} (h : t.DepthLe q) (a : Q → ℝ) :
    (t.path a).length ≤ q := by
  induction h with
  | leaf b q => simp [SQTree.path]
  | node P k q h ih =>
    simp only [SQTree.path, List.length_cons]
    exact Nat.succ_le_succ (ih (a P))

/-- Two oracles agreeing on the queries asked on the run with `a` give the same query path. -/
theorem path_congr (t : SQTree Q) (a a' : Q → ℝ) (h : ∀ P ∈ t.path a, a' P = a P) :
    t.path a' = t.path a := by
  induction t with
  | leaf b => rfl
  | node P k ih =>
    have hP : a' P = a P := h P (by simp [SQTree.path])
    simp only [SQTree.path]
    rw [hP]
    congr 1
    exact ih (a P) (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

/-- Two oracles agreeing on the queries asked on the run with `a` give the same output. -/
theorem run_congr (t : SQTree Q) (a a' : Q → ℝ) (h : ∀ P ∈ t.path a, a' P = a P) :
    t.run a' = t.run a := by
  induction t with
  | leaf b => rfl
  | node P k ih =>
    have hP : a' P = a P := h P (by simp [SQTree.path])
    simp only [SQTree.run]
    rw [hP]
    exact ih (a P) (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

/-- `DepthLe` is monotone in the depth bound. -/
theorem depthLe_mono {t : SQTree Q} {q q' : ℕ} (h : t.DepthLe q) (hq : q ≤ q') : t.DepthLe q' := by
  induction h generalizing q' with
  | leaf b q => exact DepthLe.leaf b q'
  | node P k q h ih =>
    cases q' with
    | zero => omega
    | succ q'' => exact DepthLe.node P k q'' (fun v => ih v (by omega))

end SQTree

end GwExponent.Algebra

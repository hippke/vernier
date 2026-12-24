-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgLinear

/-!
# Classical circuits act on states by permuting the basis (package `QgClassicalRun`)

Statements. For a classical circuit `C` run as a quantum circuit:
* `(C.toQ.run ψ) y = ψ (C.reverse.act y)` (pointwise formula);
* `C.toQ.run (ket x) = ket (C.act x)`;
* `C.toQ.length = C.length`.

Source: standard.

Proof plan.
1. Induction on `C` generalising `ψ`: `CCircuit.toQ`, `List.map_cons`, `Circuit.run` = `List.foldl`;
   one gate: `Gate.apply` (`.cl` case) evaluated at `y` is `ψ (g.act y)` (`PiLp`/`WithLp.toLp` application simp lemmas).
   Then `List.reverse_cons`, `CCircuit.act_append`.
2. On kets: `ket x = EuclideanSpace.single x 1`, `EuclideanSpace.single_apply`; by 1 the value at `y` is
   `if C.reverse.act y = x then 1 else 0`, and `C.reverse.act y = x ↔ y = C.act x` (`CCircuit.act_act_reverse`,
   `CCircuit.act_reverse_act`).
3. `List.length_map`.
-/

namespace GwPaper.Qg

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem CCircuit.run_toQ_apply (C : CCircuit W) (ψ : Qstate W) (y : W → Bool) :
    (C.toQ.run ψ) y = ψ (CCircuit.act C.reverse y) := by
  induction C generalizing ψ y with
  | nil => simp [CCircuit.toQ, Circuit.run, CCircuit.act]
  | cons g C ih =>
    have hrun : (CCircuit.toQ (g :: C)).run ψ = (CCircuit.toQ C).run (Gate.apply (Gate.cl g) ψ) := by
      simp only [CCircuit.toQ, Circuit.run, List.map_cons, List.foldl_cons]
    rw [hrun, ih, List.reverse_cons, CCircuit.act_append]
    simp [CCircuit.act, Gate.apply]

theorem CCircuit.run_toQ_ket (C : CCircuit W) (x : W → Bool) :
    C.toQ.run (ket x) = ket (C.act x) := by
  have hiff : ∀ y : W → Bool, CCircuit.act C.reverse y = x ↔ y = C.act x := by
    intro y
    constructor
    · intro h
      rw [← h, CCircuit.act_act_reverse]
    · intro h
      rw [h, CCircuit.act_reverse_act]
  ext y
  rw [CCircuit.run_toQ_apply]
  simp [ket, PiLp.single_apply, hiff]

theorem CCircuit.length_toQ (C : CCircuit W) : C.toQ.length = C.length := by
  simp [CCircuit.toQ]

end GwPaper.Qg

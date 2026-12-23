-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs
import GwExponent.Algebra.CircInterp

/-!
# The output tensor lies in the gate span (package `TreeGate`, TREE Thm B: `P_j ∈ V([j])`)

For `j ≥ 2`, `P_j = polTensor C j` is in `span_g gateTen C j g`.

Proof plan. `polTensor C j = (polI j).run C univ`, `run_eq_opd`; cases on `C.out`:
`var i`: `polVar i univ w = 0` since `univ ≠ {k}` for `j ≥ 2` (`Finset.card_univ`, `Finset.card_singleton`), take
`c = 0`; `const c`: `polConst c univ w = 0` since `univ ≠ ∅` (`j ≥ 1`); `gate k`: `opd_pre_gate` (CircInterp):
if `k < C.size` take `c = Pi.single ⟨k, _⟩ 1` (`Finset.sum_pi_single'`, `gateTen` unfolds to `(polI j).val … univ`),
else the value is `(polI j).zero univ = 0`, take `c = 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A polarised input vanishes on the full row set when `j ≥ 2` (it is supported on singletons). -/
private theorem polVar_univ_eq_zero {j : ℕ} (hj : 2 ≤ j) (i : ι) (w : Fin j → ι) :
    polVar i (univ : Finset (Fin j)) w = 0 := by
  have h : ¬ ∃ k, (univ : Finset (Fin j)) = {k} ∧ w k = i := by
    rintro ⟨k, hk, _⟩
    have hc := congrArg Finset.card hk
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
    omega
  unfold polVar
  rw [if_neg h]

/-- A polarised constant vanishes on the full row set when `j ≥ 1` (it is supported on the empty set). -/
private theorem polConst_univ_eq_zero {j : ℕ} (hj : 1 ≤ j) (c : ℝ) (w : Fin j → ι) :
    polConst c (univ : Finset (Fin j)) w = 0 := by
  have h : (univ : Finset (Fin j)) ≠ ∅ := by
    intro he
    have hc := congrArg Finset.card he
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
    omega
  unfold polConst
  rw [if_neg h]

/-- `P_j = polTensor C j` lies in the span of the gate tensors `gateTen C j` for `j ≥ 2`
(TREE Thm B: `P_j ∈ V([j])`). Output a variable or a constant: the value is `0`; output a gate:
its value is the gate tensor itself (or `0` for an invalid reference). -/
theorem polTensor_inSpan (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) : InSpanG (gateTen C j) (polTensor C j) := by
  have hP : ∀ w, polTensor C j w =
      (polI j).opd ((polI j).pre C.gates C.gates.length) C.out univ w := fun _ => rfl
  cases hO : C.out with
  | var i =>
    refine ⟨0, fun w => ?_⟩
    rw [hP w, hO]
    show polVar i univ w = _
    rw [polVar_univ_eq_zero hj i w]
    simp
  | const c =>
    refine ⟨0, fun w => ?_⟩
    rw [hP w, hO]
    show polConst c univ w = _
    rw [polConst_univ_eq_zero (by omega) c w]
    simp
  | gate k =>
    by_cases hk : k < C.gates.length
    · refine ⟨Pi.single ⟨k, by simpa [Circuit.size] using hk⟩ 1, fun w => ?_⟩
      rw [hP w, hO, Interp.opd_pre_gate, if_pos hk]
      rw [Finset.sum_eq_single (⟨k, by simpa [Circuit.size] using hk⟩ : Fin C.size)]
      · simp only [gateTen, Pi.single_eq_same, one_mul]
      · intro g _ hg
        simp [hg]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine ⟨0, fun w => ?_⟩
      rw [hP w, hO, Interp.opd_pre_gate, if_neg hk]
      simp [polI]

end GwExponent.Algebra

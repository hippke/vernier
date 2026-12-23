-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs

/-!
# Gate spans as subspaces (package `FrSpan`)

Source: BLOCKSYS.md sect. 3, Prop 3 (a) ("sr(p) ≤ max_k dim V(k) ≤ s"): the node spaces of a circuit are the spans of
its `s` gate tensors.

Statements.
* `mem_gateSpan_iff`: `x ∈ gateSpan C k ↔ InSpanG (gateTen C k) x` (coefficient form of part `Tree`).
* `finrank_gateSpan_le`: `dim gateSpan C k ≤ C.size`.

Proof plan.
* `mem_gateSpan_iff`: `Submodule.mem_span_range_iff_exists_fun` gives `x ∈ span (range G) ↔ ∃ c, ∑ g, c g • G g = x`;
  convert between `∑ g, c g • G g = x` (function equality) and `∀ w, x w = ∑ g, c g * G g w` with `funext`,
  `Finset.sum_apply`, `Pi.smul_apply`, `smul_eq_mul` (both directions; `congrFun` for `→`).
* `finrank_gateSpan_le`: `finrank_span_le_card (Set.range (gateTen C k))` gives `≤ (Set.range _).toFinset.card`;
  then `Set.toFinset_range` and `Finset.card_image_le` with `Finset.card_univ`, `Fintype.card_fin`. Alternatively
  `finrank_range_le_card` (Mathlib: `Module.finrank ℝ (span ℝ (Set.range b)) ≤ Fintype.card ι`), then
  `Fintype.card_fin`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in a span of a finite family is a coefficient identity on words (pointwise form). -/
private theorem mem_span_range_iff_coeff {k : ℕ} {s : ℕ} (G : Fin s → (Fin k → ι) → ℝ) (x : (Fin k → ι) → ℝ) :
    x ∈ Submodule.span ℝ (Set.range G) ↔ ∃ c : Fin s → ℝ, ∀ w, x w = ∑ g, c g * G g w := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun w => ?_⟩
    rw [← hc]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun w => ?_⟩
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc]

/-- The gate span `gateSpan C k` consists of the functions that are linear combinations of the gate tensors. -/
theorem mem_gateSpan_iff (C : Circuit ι) (k : ℕ) (x : (Fin k → ι) → ℝ) :
    x ∈ gateSpan C k ↔ InSpanG (gateTen C k) x := by
  unfold gateSpan InSpanG
  exact mem_span_range_iff_coeff (gateTen C k) x

/-- The dimension of the gate span is at most the number of gates `C.size`. -/
theorem finrank_gateSpan_le (C : Circuit ι) (k : ℕ) : Module.finrank ℝ (gateSpan C k) ≤ C.size := by
  unfold gateSpan
  have h : Module.finrank ℝ (Submodule.span ℝ (Set.range (gateTen C k))) ≤ Fintype.card (Fin C.size) :=
    finrank_range_le_card (R := ℝ) (gateTen C k)
  rw [Fintype.card_fin] at h
  exact h

end GwExponent.Algebra

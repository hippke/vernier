-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs

/-!
# Generic facts about circuit interpretations (package `CircInterp`)

Prefix lists, unfolding of gate values, the homomorphism lemma (an operation-preserving map between two
interpretations commutes with evaluation) and the invariant lemma (a predicate closed under the operations holds
for every value). Source: the model of LOWER.md sect. 1.1; no mathematics beyond bookkeeping.

Proof plan.
1. `pre_length`: induction on `t`; `List.length_append`.
2. `pre_getD_of_lt`: for `k < t`, `(pre gs t).getD k = val gs k`. Induction on `t`: for `t + 1`, if `k < t` use
   `List.getD_append` (`k < (pre gs t).length` by step 1) and the IH; if `k = t`, `val gs t` is by definition
   `(pre gs (t+1)).getD t`. `pre_getD_of_le`: `List.getD_eq_default` (`length = t ≤ k`).
3. `val_eq_step`: `val gs k = (pre gs (k+1)).getD k`; unfold `pre`, `List.getD_append_right`
   (index `k - k = 0`), `List.getD_cons_zero`; `gs[k]? = some gs[k]` (`List.getElem?_eq_getElem`).
   `val_of_le`: `gs[k]? = none` (`List.getElem?_eq_none`), same unfolding.
4. `opd_pre_gate`: `opd (pre gs t) (.gate k) = if k < t then val gs k else zero`: steps 2.
5. `pre_map`: induction on `t`; `List.map_append`; the new entry: `cases gs[t]?`, then `cases g` and
   `cases` on the operands; for `gate k` use `List.getD_map` (needs `φ I.zero = J.zero`) — more simply prove
   first `opd_map : J.opd (vs.map φ) a = φ (I.opd vs a)` and `step_map` by cases.
   `run_map`, `val_map`: from `pre_map` and `opd_map` / `List.getD_map`.
6. `pre_induction`: every element of `pre gs t` satisfies `P` (induction on `t`, `List.forall_mem_append`);
   needs `opd_induction : (∀ v ∈ vs, P v) → P (opd vs a)` (`List.getD_eq_getElem?_getD`, `List.getElem?_mem`
   or `List.getD_mem`-style case split; the default value satisfies `P` by `hzero`). `val_induction`,
   `run_induction` follow.
-/

open Finset

namespace GwExponent.Algebra

namespace Interp

variable {ι V W : Type*}

/-- `getD` preserves a predicate that holds for the default and for every list entry. -/
private theorem getD_induction {α : Type*} (P : α → Prop) (l : List α) (n : ℕ) (d : α)
    (hd : P d) (hl : ∀ v ∈ l, P v) : P (l.getD n d) := by
  by_cases h : n < l.length
  · rw [List.getD_eq_getElem l d h]
    exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default l d (by omega)]
    exact hd

/-- Every operand value is built from the default, the inputs, the constants and the given values. -/
private theorem opd_induction (I : Interp ι V) (P : V → Prop) (hzero : P I.zero)
    (hvar : ∀ i, P (I.var i)) (hconst : ∀ c, P (I.const c)) (vs : List V) (hvs : ∀ v ∈ vs, P v)
    (a : Opd ι) : P (I.opd vs a) := by
  cases a with
  | var i => exact hvar i
  | const c => exact hconst c
  | gate k => exact getD_induction P vs k I.zero hzero hvs

/-- Every gate value is built from the default, the inputs, the constants and the given values. -/
private theorem step_induction (I : Interp ι V) (P : V → Prop) (hzero : P I.zero)
    (hvar : ∀ i, P (I.var i)) (hconst : ∀ c, P (I.const c))
    (hadd : ∀ a b, P a → P b → P (I.add a b)) (hmul : ∀ a b, P a → P b → P (I.mul a b))
    (vs : List V) (hvs : ∀ v ∈ vs, P v) (g : Gate ι) : P (I.step vs g) := by
  cases g with
  | add a b =>
    exact hadd _ _ (opd_induction I P hzero hvar hconst vs hvs a)
      (opd_induction I P hzero hvar hconst vs hvs b)
  | mul a b =>
    exact hmul _ _ (opd_induction I P hzero hvar hconst vs hvs a)
      (opd_induction I P hzero hvar hconst vs hvs b)

/-- Every entry of `pre gs t` satisfies `P`. -/
private theorem pre_induction (I : Interp ι V) (P : V → Prop) (hzero : P I.zero)
    (hvar : ∀ i, P (I.var i)) (hconst : ∀ c, P (I.const c))
    (hadd : ∀ a b, P a → P b → P (I.add a b)) (hmul : ∀ a b, P a → P b → P (I.mul a b))
    (gs : List (Gate ι)) (t : ℕ) : ∀ v ∈ I.pre gs t, P v := by
  induction t with
  | zero => intro v hv; simp [Interp.pre] at hv
  | succ t ih =>
    intro v hv
    simp only [Interp.pre, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · exact ih v hv
    · rw [hv]
      cases hg : gs[t]? with
      | none => exact hzero
      | some g => exact step_induction I P hzero hvar hconst hadd hmul _ ih g

/-- Operand values commute with a map that preserves the operations. -/
private theorem opd_map (I : Interp ι V) (J : Interp ι W) (φ : V → W)
    (hvar : ∀ i, φ (I.var i) = J.var i) (hconst : ∀ c, φ (I.const c) = J.const c)
    (hzero : φ I.zero = J.zero) (vs : List V) (a : Opd ι) :
    J.opd (vs.map φ) a = φ (I.opd vs a) := by
  cases a with
  | var i => exact (hvar i).symm
  | const c => exact (hconst c).symm
  | gate k =>
    show (vs.map φ).getD k J.zero = φ (vs.getD k I.zero)
    rw [← hzero]
    exact List.getD_map vs (I.zero) (f := φ)

theorem pre_length (I : Interp ι V) (gs : List (Gate ι)) (t : ℕ) : (I.pre gs t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Interp.pre, ih]

theorem pre_getD_of_lt (I : Interp ι V) (gs : List (Gate ι)) {k t : ℕ} (hk : k < t) :
    (I.pre gs t).getD k I.zero = I.val gs k := by
  induction t with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [Interp.pre, List.getD_append _ _ _ _ (by rw [pre_length]; exact h)]
      exact ih h
    · subst h
      rfl

theorem pre_getD_of_le (I : Interp ι V) (gs : List (Gate ι)) {k t : ℕ} (hk : t ≤ k) :
    (I.pre gs t).getD k I.zero = I.zero := by
  exact List.getD_eq_default _ _ (by rw [pre_length]; exact hk)

theorem val_eq_step (I : Interp ι V) (gs : List (Gate ι)) {k : ℕ} (hk : k < gs.length) :
    I.val gs k = I.step (I.pre gs k) gs[k] := by
  unfold val
  rw [Interp.pre, List.getD_append_right _ _ _ _ (by simp [pre_length]), pre_length, Nat.sub_self,
    List.getD_cons_zero, List.getElem?_eq_getElem hk]

theorem val_of_le (I : Interp ι V) (gs : List (Gate ι)) {k : ℕ} (hk : gs.length ≤ k) :
    I.val gs k = I.zero := by
  unfold val
  rw [Interp.pre, List.getD_append_right _ _ _ _ (by simp [pre_length]), pre_length, Nat.sub_self,
    List.getD_cons_zero, List.getElem?_eq_none hk]

theorem opd_pre_gate (I : Interp ι V) (gs : List (Gate ι)) (t k : ℕ) :
    I.opd (I.pre gs t) (.gate k) = if k < t then I.val gs k else I.zero := by
  split_ifs with h
  · exact pre_getD_of_lt I gs h
  · exact pre_getD_of_le I gs (Nat.le_of_not_lt h)

theorem run_eq_opd (I : Interp ι V) (C : Circuit ι) :
    I.run C = I.opd (I.pre C.gates C.size) C.out := by
  rfl

theorem pre_map (I : Interp ι V) (J : Interp ι W) (φ : V → W)
    (hadd : ∀ a b, φ (I.add a b) = J.add (φ a) (φ b)) (hmul : ∀ a b, φ (I.mul a b) = J.mul (φ a) (φ b))
    (hvar : ∀ i, φ (I.var i) = J.var i) (hconst : ∀ c, φ (I.const c) = J.const c)
    (hzero : φ I.zero = J.zero) (gs : List (Gate ι)) (t : ℕ) :
    J.pre gs t = (I.pre gs t).map φ := by
  have hstep : ∀ vs g, J.step (vs.map φ) g = φ (I.step vs g) := by
    intro vs g
    cases g with
    | add a b => simp [Interp.step, hadd, opd_map I J φ hvar hconst hzero]
    | mul a b => simp [Interp.step, hmul, opd_map I J φ hvar hconst hzero]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Interp.pre, List.map_append]
    rw [ih]
    congr 1
    cases hg : gs[t]? with
    | none => simp [hzero]
    | some g => simp [hstep]

theorem val_map (I : Interp ι V) (J : Interp ι W) (φ : V → W)
    (hadd : ∀ a b, φ (I.add a b) = J.add (φ a) (φ b)) (hmul : ∀ a b, φ (I.mul a b) = J.mul (φ a) (φ b))
    (hvar : ∀ i, φ (I.var i) = J.var i) (hconst : ∀ c, φ (I.const c) = J.const c)
    (hzero : φ I.zero = J.zero) (gs : List (Gate ι)) (k : ℕ) :
    J.val gs k = φ (I.val gs k) := by
  unfold val
  rw [pre_map I J φ hadd hmul hvar hconst hzero gs (k + 1), ← hzero]
  exact List.getD_map _ _ (f := φ)

theorem run_map (I : Interp ι V) (J : Interp ι W) (φ : V → W)
    (hadd : ∀ a b, φ (I.add a b) = J.add (φ a) (φ b)) (hmul : ∀ a b, φ (I.mul a b) = J.mul (φ a) (φ b))
    (hvar : ∀ i, φ (I.var i) = J.var i) (hconst : ∀ c, φ (I.const c) = J.const c)
    (hzero : φ I.zero = J.zero) (C : Circuit ι) :
    J.run C = φ (I.run C) := by
  unfold run
  rw [pre_map I J φ hadd hmul hvar hconst hzero C.gates C.gates.length]
  exact opd_map I J φ hvar hconst hzero _ _

theorem val_induction (I : Interp ι V) (P : V → Prop) (hzero : P I.zero) (hvar : ∀ i, P (I.var i))
    (hconst : ∀ c, P (I.const c)) (hadd : ∀ a b, P a → P b → P (I.add a b))
    (hmul : ∀ a b, P a → P b → P (I.mul a b)) (gs : List (Gate ι)) (k : ℕ) : P (I.val gs k) := by
  unfold val
  exact getD_induction P _ k I.zero hzero (pre_induction I P hzero hvar hconst hadd hmul gs (k + 1))

theorem run_induction (I : Interp ι V) (P : V → Prop) (hzero : P I.zero) (hvar : ∀ i, P (I.var i))
    (hconst : ∀ c, P (I.const c)) (hadd : ∀ a b, P a → P b → P (I.add a b))
    (hmul : ∀ a b, P a → P b → P (I.mul a b)) (C : Circuit ι) : P (I.run C) := by
  unfold run
  exact opd_induction I P hzero hvar hconst _
    (pre_induction I P hzero hvar hconst hadd hmul C.gates C.gates.length) C.out

end Interp

end GwExponent.Algebra

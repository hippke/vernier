-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtBoolLayout

/-!
# Straight-line arithmetic with one threshold simulates Boolean circuits (package `AdtBool`, ADT Prop 2.3, barrier)

Source: `ADT.md` sect. 2, Prop 2.3.

Statement. For a Boolean circuit `B` of size `S` on the bits `x_i`, the `Circ` circuit `arithOf B` (no branching) has
exactly `4 S + 2 |ι|` gates, all its values on the cube lie in `{0,1}` at the designated positions, and it computes
`[B x]` exactly; the threshold `≥ 1/2` of its output is `[B x]`. Hence (`boolean_barrier`) a lower bound `s₀` on the size
of every `Circ` circuit whose threshold at `1/2` computes `F` is a lower bound `4 S + 2|ι| ≥ s₀` for Boolean circuits
computing `F`. An unconditional `n^{2-o(1)}` bound for `Circ` + one threshold would give a superlinear Boolean circuit
lower bound for an explicit function (best known about `3.1 n`). Notes: `3S + 2n` (affine gates); `Circ` has no affine
gate, so NOT costs 2 gates and OR 4; every block is padded to 4 gates to make the layout uniform.

Proof plan (`n = |ι|`, `gs = (arithOf B).gates = inGates ++ arList 0 B.gates`, `I = realI (sgn ∘ x)`).
* `arith_size`: `List.length_append`, `inGates_length`, `arList_length`; `ring`.
* `arith_input_val`: `CircInterp.val_eq_step` at `2q+1` and `2q` (indices `< 2n ≤ |gs|`), `List.getElem_append_left`,
  `inGates_getElem_odd/even`, `Interp.step`, `Interp.opd`, `opd_pre_gate` (`2q < 2q+1`), `realI`; then
  `(sgn b + 1) * (1/2) = if b then 1 else 0` by cases on `b`.
* `arith_block_val` (the invariant), strong induction on `k`: block `k` starts at `base = 2n + 4k`;
  `val_eq_step` at `base + r`, `List.getElem_append_right` (`base + r - 2n = 4k + r`), `arList_getElem` (`0 + k = k`),
  `cases B.gates[k]`; operands `arOpd a`: inputs by `arith_input_val`; wires `wire k'` with `k' < k` by the IH and
  `bPre_getD_stable`; wires with `k' ≥ k` read `0` (`opd_pre_gate`: index `2n+4k'+3 ≥ base + 3 >` current index) and
  `bPre_getD` reads `false` (`List.getD_eq_default`, `bPre_length`). Arithmetic: `a b`, `1 + (-1) a`,
  `a + b + (-1)(a b)` on `{0,1}` values = `&&`, `!`, `||` (cases). `bPre_getD_succ` identifies the Boolean side.
* `arith_wire_val`: `arith_block_val` and `bPre_getD_stable` (`k < S`).
* `arith_simulates`: `cubeFn`, `evalR`, `Interp.run`, `pre_length`; output operand `arOpd B.out`: input → `arith_input_val`;
  wire `k < S` → `arith_wire_val`; wire `k ≥ S` → both sides `0`/`false` (`opd_pre_gate`, `List.getD_eq_default`).
* `arith_threshold`: `thrFun`, `arith_simulates`, cases (`1/2 ≤ 1`, `¬ 1/2 ≤ 0`).
* `boolean_barrier`: apply the hypothesis to `arithOf B` with `arith_threshold`, rewrite with `arith_size`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Index of an input lies below twice the number of inputs. -/
private theorem inIdx_lt (i : ι) : 2 * inIdx i + 1 < 2 * Fintype.card ι := by
  have := (Fintype.equivFin ι i).isLt
  unfold inIdx
  omega

/-- The arithmetisation is the input layer followed by the Boolean blocks. -/
private theorem arith_gates_eq (B : BCirc ι) : (arithOf B).gates = inGates ++ arList 0 B.gates := rfl

/-- Number of gates of the arithmetisation. -/
private theorem arith_length (B : BCirc ι) :
    (arithOf B).gates.length = 2 * Fintype.card ι + 4 * B.size := by
  rw [arith_gates_eq, List.length_append, inGates_length, arList_length]
  rfl

theorem arith_size (B : BCirc ι) : (arithOf B).size = 4 * B.size + 2 * Fintype.card ι := by
  unfold Circuit.size
  rw [arith_length]
  ring

/-- Gate `2 · inIdx i` of the arithmetisation is `x_i + 1`. -/
private theorem arith_get_even (B : BCirc ι) (i : ι) :
    (arithOf B).gates[2 * inIdx i]? = some (Gate.add (Opd.var i) (Opd.const 1)) := by
  unfold inIdx
  have hq : 2 * (Fintype.equivFin ι i).val < (inGates : List (Gate ι)).length := by
    rw [inGates_length]
    have := (Fintype.equivFin ι i).isLt
    omega
  rw [arith_gates_eq, List.getElem?_append_left hq, List.getElem?_eq_getElem hq,
    inGates_getElem_even (Fintype.equivFin ι i) hq]
  simp

/-- Gate `2 · inIdx i + 1` of the arithmetisation is `(x_i + 1) · 1/2`. -/
private theorem arith_get_odd (B : BCirc ι) (i : ι) :
    (arithOf B).gates[2 * inIdx i + 1]? =
      some (Gate.mul (Opd.gate (2 * inIdx i)) (Opd.const (1 / 2))) := by
  unfold inIdx
  have hq : 2 * (Fintype.equivFin ι i).val + 1 < (inGates : List (Gate ι)).length := by
    rw [inGates_length]
    have := (Fintype.equivFin ι i).isLt
    omega
  rw [arith_gates_eq, List.getElem?_append_left hq, List.getElem?_eq_getElem hq,
    inGates_getElem_odd (Fintype.equivFin ι i) hq]

/-- Value of a gate looked up with `gs[m]? = some g`. -/
private theorem val_of_get? {V : Type*} (I : Interp ι V) {gs : List (Gate ι)} {m : ℕ} {g : Gate ι}
    (hg : gs[m]? = some g) : I.val gs m = I.step (I.pre gs m) g := by
  have hlt : m < gs.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hgm : gs[m] = g := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hg)
  rw [Interp.val_eq_step I gs hlt, hgm]

/-- An operand naming a gate below the current position reads that gate's value. -/
private theorem opd_gate_of_lt (y : ι → ℝ) (gs : List (Gate ι)) {m j : ℕ} (h : j < m) :
    (realI y).opd ((realI y).pre gs m) (Opd.gate j) = (realI y).val gs j := by
  rw [Interp.opd_pre_gate, if_pos h]

/-- A gate `x + 0` copies the value of its operand. -/
private theorem val_copy (y : ι → ℝ) {gs : List (Gate ι)} {m j : ℕ} (hj : j < m)
    (hg : gs[m]? = some (Gate.add (Opd.gate j) (Opd.const 0))) :
    (realI y).val gs m = (realI y).val gs j := by
  rw [val_of_get? _ hg, Interp.step, opd_gate_of_lt y gs hj]
  simp [realI, Interp.opd]

/-- The gates of Boolean gate number `k` in the arithmetisation. -/
private theorem arith_get_block (B : BCirc ι) {k r : ℕ} {g : BGate ι} (hg : B.gates[k]? = some g)
    (hr : r < 4) :
    (arithOf B).gates[2 * Fintype.card ι + 4 * k + r]? = (arGate k g)[r]? := by
  have hk : k < B.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hlen : 2 * Fintype.card ι + 4 * k + r - (inGates : List (Gate ι)).length = 4 * k + r := by
    rw [inGates_length]
    omega
  have hlt : 4 * k + r < (arList 0 B.gates).length := by
    rw [arList_length]
    have := B.gates.length
    omega
  rw [arith_gates_eq, List.getElem?_append_right (by rw [inGates_length]; omega), hlen,
    List.getElem?_eq_getElem hlt, arList_getElem 0 B.gates hk hr hlt]
  have hgk : B.gates[k] = g := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hg)
  rw [hgk, Nat.zero_add, List.getElem?_eq_getElem (by rw [arGate_length]; exact hr)]

/-- Truth values as reals: conjunction. -/
private theorem toR_and (p q : Bool) :
    (if (p && q) = true then (1 : ℝ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  cases p <;> cases q <;> simp

/-- Truth values as reals: disjunction. -/
private theorem toR_or (p q : Bool) :
    (if (p || q) = true then (1 : ℝ) else 0) =
      (if p then 1 else 0) + (if q then 1 else 0) - (if p then 1 else 0) * (if q then 1 else 0) := by
  cases p <;> cases q <;> simp

/-- Truth values as reals: negation. -/
private theorem toR_not (p : Bool) :
    (if (!p) = true then (1 : ℝ) else 0) = 1 - (if p then 1 else 0) := by
  cases p <;> simp

theorem arith_input_val (B : BCirc ι) (x : ι → Bool) (i : ι) :
    (realI (fun k => sgn (x k))).val (arithOf B).gates (2 * inIdx i + 1) = if x i then 1 else 0 := by
  have h2 := inIdx_lt i
  rw [val_of_get? _ (arith_get_odd B i), Interp.step,
    opd_gate_of_lt _ _ (by omega : 2 * inIdx i < 2 * inIdx i + 1),
    val_of_get? _ (arith_get_even B i), Interp.step]
  by_cases hxi : x i = true <;> simp [hxi, realI, Interp.opd, sgn] <;> norm_num

/-- Strong induction over the Boolean gates: block `k` computes wire `k` (the first arithmetic gate of the
block is the product, `base = 2|ι| + 4k`). -/
theorem arith_block_val (B : BCirc ι) (x : ι → Bool) {k : ℕ} (hk : k < B.size) :
    (realI (fun k => sgn (x k))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 3) =
      if (bPre x B.gates (k + 1)).getD k false then 1 else 0 := by
  revert hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hk' : k < B.gates.length := hk
  obtain ⟨g, hg⟩ : ∃ g, B.gates[k]? = some g := ⟨B.gates[k], List.getElem?_eq_getElem hk'⟩
  have hgk : B.gates[k] = g := Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans hg)
  have hsucc := bPre_getD_succ x B.gates hk'
  rw [hgk] at hsucc
  rw [hsucc]
  -- operands of block `k`, read at any position `m` of the block
  have hopd : ∀ m, 2 * Fintype.card ι + 4 * k ≤ m → m ≤ 2 * Fintype.card ι + 4 * k + 3 → ∀ a : BOpd ι,
      (realI (fun j => sgn (x j))).opd ((realI (fun j => sgn (x j))).pre (arithOf B).gates m) (arOpd a)
        = if bOpd x (bPre x B.gates k) a then 1 else 0 := by
    intro m h1 h2 a
    cases a with
    | inp i =>
      have hi : 2 * inIdx i + 1 < m := by
        have := inIdx_lt i
        omega
      simp only [arOpd]
      rw [opd_gate_of_lt _ _ hi, arith_input_val]
      by_cases hxi : x i = true <;> simp [bOpd, hxi]
    | wire k' =>
      by_cases hkk : k' < k
      · have hi : 2 * Fintype.card ι + 4 * k' + 3 < m := by omega
        simp only [arOpd]
        have hst := bPre_getD_stable x B.gates (by omega : k' < k' + 1) (by omega : k' + 1 ≤ k)
        rw [opd_gate_of_lt _ _ hi, ih k' hkk (by omega)]
        simp only [bOpd, hst]
      · have hi : ¬ (2 * Fintype.card ι + 4 * k' + 3 < m) := by omega
        simp only [arOpd]
        have hd : (bPre x B.gates k).getD k' false = false :=
          List.getD_eq_default _ _ (by rw [bPre_length]; omega)
        rw [Interp.opd_pre_gate, if_neg hi]
        simp only [bOpd, hd]
        simp [realI]
  cases g with
  | and a b =>
    have g0 : (arithOf B).gates[2 * Fintype.card ι + 4 * k]? =
        some (Gate.mul (arOpd a) (arOpd b)) := by
      simpa [arGate] using arith_get_block B (r := 0) hg (by norm_num)
    have g1 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 1]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k)) (Opd.const 0)) := by
      simpa [arGate] using arith_get_block B (r := 1) hg (by norm_num)
    have g2 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 2]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k + 1)) (Opd.const 0)) := by
      simpa [arGate] using arith_get_block B (r := 2) hg (by norm_num)
    have g3 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 3]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k + 2)) (Opd.const 0)) := by
      simpa [arGate] using arith_get_block B (r := 3) hg (by norm_num)
    have v0 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k) =
        (if bOpd x (bPre x B.gates k) a then (1 : ℝ) else 0) *
          (if bOpd x (bPre x B.gates k) b then (1 : ℝ) else 0) := by
      rw [val_of_get? _ g0, Interp.step, hopd _ le_rfl (by omega) a,
        hopd _ le_rfl (by omega) b]
      rfl
    have v1 := val_copy (fun j => sgn (x j))
      (by omega : 2 * Fintype.card ι + 4 * k < 2 * Fintype.card ι + 4 * k + 1) g1
    have v2 := val_copy (fun j => sgn (x j))
      (by omega : 2 * Fintype.card ι + 4 * k + 1 < 2 * Fintype.card ι + 4 * k + 2) g2
    have v3 := val_copy (fun j => sgn (x j))
      (by omega : 2 * Fintype.card ι + 4 * k + 2 < 2 * Fintype.card ι + 4 * k + 3) g3
    rw [v3, v2, v1, v0, bStep, toR_and]
  | or a b =>
    have g0 : (arithOf B).gates[2 * Fintype.card ι + 4 * k]? =
        some (Gate.mul (arOpd a) (arOpd b)) := by
      simpa [arGate] using arith_get_block B (r := 0) hg (by norm_num)
    have g1 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 1]? =
        some (Gate.mul (Opd.const (-1)) (Opd.gate (2 * Fintype.card ι + 4 * k))) := by
      simpa [arGate] using arith_get_block B (r := 1) hg (by norm_num)
    have g2 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 2]? =
        some (Gate.add (arOpd a) (arOpd b)) := by
      simpa [arGate] using arith_get_block B (r := 2) hg (by norm_num)
    have g3 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 3]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k + 2))
          (Opd.gate (2 * Fintype.card ι + 4 * k + 1))) := by
      simpa [arGate] using arith_get_block B (r := 3) hg (by norm_num)
    have v0 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k) =
        (if bOpd x (bPre x B.gates k) a then (1 : ℝ) else 0) *
          (if bOpd x (bPre x B.gates k) b then (1 : ℝ) else 0) := by
      rw [val_of_get? _ g0, Interp.step, hopd _ le_rfl (by omega) a,
        hopd _ le_rfl (by omega) b]
      rfl
    have v1 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 1) =
        -(realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k) := by
      rw [val_of_get? _ g1, Interp.step, opd_gate_of_lt _ _ (by omega : 2 * Fintype.card ι + 4 * k < 2 * Fintype.card ι + 4 * k + 1)]
      simp [realI, Interp.opd]
    have v2 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 2) =
        (if bOpd x (bPre x B.gates k) a then (1 : ℝ) else 0) +
          (if bOpd x (bPre x B.gates k) b then (1 : ℝ) else 0) := by
      rw [val_of_get? _ g2, Interp.step, hopd _ (by omega) (by omega) a,
        hopd _ (by omega) (by omega) b]
      rfl
    have v3 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 3) =
        (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 2) +
          (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 1) := by
      rw [val_of_get? _ g3, Interp.step,
        opd_gate_of_lt _ _ (by omega : 2 * Fintype.card ι + 4 * k + 2 < 2 * Fintype.card ι + 4 * k + 3),
        opd_gate_of_lt _ _ (by omega : 2 * Fintype.card ι + 4 * k + 1 < 2 * Fintype.card ι + 4 * k + 3)]
      rfl
    rw [v3, v2, v1, v0, bStep, toR_or]
    ring
  | not a =>
    have g0 : (arithOf B).gates[2 * Fintype.card ι + 4 * k]? =
        some (Gate.mul (Opd.const (-1)) (arOpd a)) := by
      simpa [arGate] using arith_get_block B (r := 0) hg (by norm_num)
    have g1 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 1]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k)) (Opd.const 1)) := by
      simpa [arGate] using arith_get_block B (r := 1) hg (by norm_num)
    have g2 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 2]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k + 1)) (Opd.const 0)) := by
      simpa [arGate] using arith_get_block B (r := 2) hg (by norm_num)
    have g3 : (arithOf B).gates[2 * Fintype.card ι + 4 * k + 3]? =
        some (Gate.add (Opd.gate (2 * Fintype.card ι + 4 * k + 2)) (Opd.const 0)) := by
      simpa [arGate] using arith_get_block B (r := 3) hg (by norm_num)
    have v0 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k) =
        -(if bOpd x (bPre x B.gates k) a then (1 : ℝ) else 0) := by
      rw [val_of_get? _ g0, Interp.step, hopd _ le_rfl (by omega) a]
      by_cases h : bOpd x (bPre x B.gates k) a = true <;> simp [h, realI, Interp.opd]
    have v1 : (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 1) =
        (realI (fun j => sgn (x j))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k) + 1 := by
      rw [val_of_get? _ g1, Interp.step, opd_gate_of_lt _ _ (by omega : 2 * Fintype.card ι + 4 * k < 2 * Fintype.card ι + 4 * k + 1)]
      simp [realI, Interp.opd]
    have v2 := val_copy (fun j => sgn (x j))
      (by omega : 2 * Fintype.card ι + 4 * k + 1 < 2 * Fintype.card ι + 4 * k + 2) g2
    have v3 := val_copy (fun j => sgn (x j))
      (by omega : 2 * Fintype.card ι + 4 * k + 2 < 2 * Fintype.card ι + 4 * k + 3) g3
    rw [v3, v2, v1, v0, bStep, toR_not]
    ring

theorem arith_wire_val (B : BCirc ι) (x : ι → Bool) {k : ℕ} (hk : k < B.size) :
    (realI (fun k => sgn (x k))).val (arithOf B).gates (2 * Fintype.card ι + 4 * k + 3) =
      if (bPre x B.gates B.size).getD k false then 1 else 0 := by
  rw [arith_block_val B x hk, bPre_getD_stable x B.gates (by omega : k < k + 1) (by omega : k + 1 ≤ B.size)]

/-- **ADT Prop 2.3 (simulation).** -/
theorem arith_simulates (B : BCirc ι) (x : ι → Bool) :
    cubeFn (arithOf B) x = if B.eval x then 1 else 0 := by
  have hL := arith_length B
  have hS : B.size = B.gates.length := rfl
  show (realI (fun j => sgn (x j))).opd
      ((realI (fun j => sgn (x j))).pre (arithOf B).gates (arithOf B).gates.length) (arOpd B.out) = _
  rw [BCirc.eval]
  generalize hO : B.out = o
  cases o with
  | inp i =>
    have hi : 2 * inIdx i + 1 < (arithOf B).gates.length := by
      have := inIdx_lt i
      omega
    simp only [arOpd, bOpd]
    rw [opd_gate_of_lt _ _ hi, arith_input_val]
    by_cases hxi : x i = true <;> simp [hxi]
  | wire k =>
    simp only [arOpd, bOpd]
    by_cases hk : k < B.size
    · have hi : 2 * Fintype.card ι + 4 * k + 3 < (arithOf B).gates.length := by omega
      rw [opd_gate_of_lt _ _ hi, arith_wire_val B x hk]
      rfl
    · have hi : ¬ (2 * Fintype.card ι + 4 * k + 3 < (arithOf B).gates.length) := by omega
      have hd : (bPre x B.gates B.gates.length).getD k false = false :=
        List.getD_eq_default _ _ (by rw [bPre_length]; omega)
      rw [Interp.opd_pre_gate, if_neg hi]
      simp only [hd]
      simp [realI]

theorem arith_threshold (B : BCirc ι) (x : ι → Bool) :
    thrFun (cubeFn (arithOf B)) (1 / 2) x = if B.eval x then 1 else 0 := by
  unfold thrFun
  rw [arith_simulates]
  cases hb : B.eval x <;> norm_num [hb]

/-- **ADT Prop 2.3 (barrier).** A size lower bound for `Circ` circuits with one threshold at `1/2` computing `F`
is a lower bound `4 S + 2|ι|` for Boolean circuits computing `F`. -/
theorem boolean_barrier (F : (ι → Bool) → ℝ) (s0 : ℕ)
    (hC : ∀ C : Circuit ι, (∀ x, thrFun (cubeFn C) (1 / 2) x = F x) → s0 ≤ C.size)
    (B : BCirc ι) (hB : ∀ x, (if B.eval x then (1 : ℝ) else 0) = F x) :
    s0 ≤ 4 * B.size + 2 * Fintype.card ι := by
  have h := hC (arithOf B) (fun x => by rw [arith_threshold B x]; exact hB x)
  rw [arith_size] at h
  exact h

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgAdder
import GwPaper.QgGadgets

/-!
# Addition and subtraction gadgets (package `QgSub`)

Statements (block `[o, o + Q p)` zero, operand registers separated from it, `Sep`):
* the `add a b` gadget writes `A + B` (adder with carries at `o + p, …, o + 2p`), `6p` gates;
* the `sub a b` gadget writes `A - B`: it copies `¬B` into `[o+p, o+2p)` (CNOT + NOT per bit), then adds with
  carry-in `1` (carries at `o + 2p, …, o + 3p`): `A + ~~~B + 1 = A - B`; `8p + 1` gates;
* both change no wire outside the block.

Source: standard (two's complement subtraction).

Proof plan.
1. `add`: `gAddCore_spec` with `c = o + p`; disjointness from `Sep` and `Q p ≥ 3p + 1` (`Q`, `nlinarith`/`omega` after
   unfolding); frame: outside the block both side conditions hold.
2. `sub`: split the gadget (`CCircuit.act_append`); the copy phase writes `~~~B` into `[o+p, o+2p)` (as in
   `gadget_bnot_spec`, but at offset `o + p`; prove inline by the same induction), leaving `[o, o+p)` and
   `[o+2p, o+3p]` zero; then `gAddCore_spec` with `b := o + p`, `c := o + 2p`, `cin = true`.
3. `A + ~~~B + 1 = A - B`: `BitVec.sub_toAdd`/`BitVec.neg_eq_not_add` (`-B = ~~~B + 1`), `BitVec.add_assoc`.
4. Lengths: `gAddCore_length`, `List.length_flatMap`.
-/

namespace GwPaper.Qg

variable {K : Type*}

private theorem qgs_Q (p : ℕ) : 3 * p + 1 ≤ Q p := by unfold Q; nlinarith

private theorem qgs_blk (p o rbb j : ℕ) (y : ℕ → Bool) (hne : rbb + j ≠ o + p + j) :
    CCircuit.act ([CGate.cnot (rbb + j) (o + p + j), CGate.not (o + p + j)] : CCircuit ℕ) y =
      Function.update y (o + p + j) (!(xor (y (o + p + j)) (y (rbb + j)))) := by
  simp only [CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, hne, ite_false,
    Function.update_self, Function.update_idem]

private theorem qgs_copy (p o rbb : ℕ) (x : ℕ → Bool)
    (hsep : rbb + p ≤ o ∨ o + Q p ≤ rbb) (hQ : 3 * p + 1 ≤ Q p)
    (hz : ∀ j < p, x (o + p + j) = false) :
    ∀ i ≤ p, CCircuit.act ((List.range i).flatMap (fun j => [CGate.cnot (rbb + j) (o + p + j), CGate.not (o + p + j)])) x =
      fun v => if o + p ≤ v ∧ v < o + p + i then !(x (rbb + (v - (o + p)))) else x v := by
  intro i
  induction i with
  | zero => intro _; funext v; simp [CCircuit.act]
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, CCircuit.act_append, ih (by omega)]
    have hne : rbb + i ≠ o + p + i := by omega
    rw [qgs_blk p o rbb i _ hne]
    funext v
    have h1 : (if o + p ≤ rbb + i ∧ rbb + i < o + p + i then !(x (rbb + (rbb + i - (o + p)))) else x (rbb + i)) = x (rbb + i) := by
      rw [if_neg (by omega)]
    have h2 : (if o + p ≤ o + p + i ∧ o + p + i < o + p + i then !(x (rbb + (o + p + i - (o + p)))) else x (o + p + i)) = false := by
      rw [if_neg (by omega)]; exact hz i (by omega)
    simp only [Function.update_apply, h1, h2]
    by_cases hv : v = o + p + i
    · subst hv
      rw [if_pos rfl, if_pos (by omega)]
      simp
    · rw [if_neg hv]
      by_cases hv2 : v = o + p + i
      · exact absurd hv2 hv
      · split_ifs <;> first | rfl | (exfalso; omega)

theorem gadget_add_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hb : Sep p o (rb b)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.add a b)).act x) o = readReg p x (rb a) + readReg p x (rb b) ∧
    ∀ v, (v < o ∨ o + Q p ≤ v) → (gadget p κ o rb (.add a b)).act x v = x v := by
  have hQ := qgs_Q p
  have hg : gadget p κ o rb (.add a b) = gAddCore p o (rb a) (rb b) (o + p) false := rfl
  rw [hg]
  have hz : ∀ j ≤ p, x (o + p + j) = false := fun j hj => (by have := hblk (p + j) (by omega); rwa [← add_assoc] at this)
  have hs := gAddCore_spec p o (rb a) (rb b) (o + p) false x
    (by rcases ha with h | h <;> omega) (by rcases hb with h | h <;> omega)
    (by rcases ha with h | h <;> omega) (by rcases hb with h | h <;> omega) (by omega)
    (fun j hj => hblk j (by omega)) hz
  refine ⟨by simpa using hs.1, ?_⟩
  intro v hv
  exact hs.2 v (by omega) (by omega)


theorem gadget_sub_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hb : Sep p o (rb b)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.sub a b)).act x) o = readReg p x (rb a) - readReg p x (rb b) ∧
    ∀ v, (v < o ∨ o + Q p ≤ v) → (gadget p κ o rb (.sub a b)).act x v = x v := by
  have hQ := qgs_Q p
  have hg : gadget p κ o rb (.sub a b) =
      (List.range p).flatMap (fun j => [CGate.cnot (rb b + j) (o + p + j), CGate.not (o + p + j)]) ++
      gAddCore p o (rb a) (o + p) (o + 2 * p) true := rfl
  rw [hg, CCircuit.act_append]
  have hc := qgs_copy p o (rb b) x hb hQ (fun j hj => (by have := hblk (p + j) (by omega); rwa [← add_assoc] at this)) p le_rfl
  set x' := CCircuit.act ((List.range p).flatMap (fun j => [CGate.cnot (rb b + j) (o + p + j), CGate.not (o + p + j)])) x with hx'
  have hx'out : ∀ v, (v < o + p ∨ o + 2 * p ≤ v) → x' v = x v := by
    intro v hv; rw [hc]; simp only; rw [if_neg (by omega)]
  have hx'B : readReg p x' (o + p) = ~~~(readReg p x (rb b)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_readReg, BitVec.getLsbD_not, getLsbD_readReg, hc]
    simp only
    rw [if_pos (by omega)]
    have : o + p + i - (o + p) = i := by omega
    simp [hi, this]
  have hA : readReg p x' (rb a) = readReg p x (rb a) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_readReg, getLsbD_readReg, hx'out _ (by rcases ha with h | h <;> omega)]
  have hs := gAddCore_spec p o (rb a) (o + p) (o + 2 * p) true x'
    (by rcases ha with h | h <;> omega) (by omega)
    (by rcases ha with h | h <;> omega) (by omega) (by omega)
    (fun j hj => by rw [hx'out _ (by omega)]; exact hblk j (by omega))
    (fun j hj => by rw [hx'out _ (by omega)]; have := hblk (2 * p + j) (by omega); rwa [← add_assoc] at this)
  refine ⟨?_, ?_⟩
  · rw [hs.1, hA, hx'B]
    simp only [if_true]
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    rw [BitVec.add_assoc]
    rfl
  · intro v hv
    rw [hs.2 v (by omega) (by omega), hx'out v (by omega)]

theorem gadget_add_length (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) :
    (gadget p κ o rb (.add a b)).length = 6 * p := by
  have := gAddCore_length p o (rb a) (rb b) (o + p) false
  simpa [gadget] using this

theorem gadget_sub_length (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) :
    (gadget p κ o rb (.sub a b)).length = 8 * p + 1 := by
  have := gAddCore_length p o (rb a) (o + p) (o + 2 * p) true
  simp only [gadget, List.length_append, List.length_flatMap, this]
  have h2 : ∀ j ∈ List.range p, (([CGate.cnot (rb b + j) (o + p + j), CGate.not (o + p + j)] : CCircuit ℕ).length) = 2 := by
    intro j _; rfl
  rw [List.map_congr_left h2]
  simp; omega

end GwPaper.Qg

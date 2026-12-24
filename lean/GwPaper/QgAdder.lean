-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgRegister
import GwPaper.QgCGate

/-!
# The out-of-place ripple-carry adder (package `QgAdder`)

Statement. If the output register `[o, o+p)` and the carry wires `[c, c+p]` are zero and disjoint from each other
and from the operand registers `[a, a+p)`, `[b, b+p)` (which may coincide), then `gAddCore p o a b c cin` (`6p` gates,
plus one NOT if `cin`) writes `a + b + cin (mod 2^p)` into `[o, o+p)`, changes no wire outside `[o, o+p) ∪ [c, c+p]`.

Source: standard ripple-carry adder; carry `c_{j+1} = maj(a_j, b_j, c_j) = a_j b_j ⊕ a_j c_j ⊕ b_j c_j` by three
Toffolis into a fresh wire, sum `o_j = a_j ⊕ b_j ⊕ c_j` by three CNOTs.

Proof plan.
1. Write the circuit as `pre ++ blocks` with `blocks = flatMap` over `j < p`; prove by induction on `i ≤ p` (blocks
   `j < i`, `List.range_succ`, `List.flatMap_append`, `CCircuit.act_append`) the invariant: operand wires unchanged; for
   `j ≤ i` the carry wire `c + j` holds `BitVec.carry j A B cin`; for `j < i` the wire `o + j` holds
   `A_j ⊕ B_j ⊕ carry j`; all other block wires still `0`.  (`A = readReg p x a`, `B = readReg p x b`.)
2. One block (6 gates): `CGate.act`, `Function.update_apply`; the three Toffolis xor `a_j b_j`, `a_j c_j`, `b_j c_j` into
   the zero wire `c+j+1`, which equals `Bool.atLeastTwo` (`BitVec.carry_succ`; `decide`-level Bool identity
   `(a && b) ^^ (a && c) ^^ (b && c) = a.atLeastTwo b c` by `cases a <;> cases b <;> cases c <;> rfl`).
   Disjointness hypotheses give the `≠` facts for `Function.update_of_ne` (`omega`).
3. Final value: `BitVec.eq_of_getLsbD_eq`, `getLsbD_readReg`, and the core lemma `BitVec.getLsbD_add`
   (with carry-in: `BitVec.getLsbD_add_add_bool` or `BitVec.adc` lemmas: `(A + B + ofBool cin).getLsbD j =
   A_j ^^ B_j ^^ carry j A B cin`); `carry 0 _ _ cin = cin` (`BitVec.carry_zero`).
4. Frame: every gate's target is `c + j + 1`, `o + j` or `c` (`CCircuit.act_of_ne_targets`).
5. Length: `List.length_flatMap`, `List.sum_const`-style, `List.length_range`.
-/

namespace GwPaper.Qg


private def adBlk (o a b c j : ℕ) : CCircuit ℕ :=
  [CGate.tof (a + j) (b + j) (c + j + 1), CGate.tof (a + j) (c + j) (c + j + 1),
   CGate.tof (b + j) (c + j) (c + j + 1),
   CGate.cnot (a + j) (o + j), CGate.cnot (b + j) (o + j), CGate.cnot (c + j) (o + j)]

private theorem adBlk_act (o a b c j : ℕ) (y : ℕ → Bool)
    (h1 : a + j ≠ c + j + 1) (h2 : b + j ≠ c + j + 1) (h3 : c + j ≠ c + j + 1)
    (h4 : a + j ≠ o + j) (h5 : b + j ≠ o + j) (h6 : c + j ≠ o + j)
    (h7 : c + j + 1 ≠ o + j) :
    (adBlk o a b c j).act y =
      Function.update (Function.update y (c + j + 1)
        (y (c + j + 1) ^^ (y (a + j) && y (b + j)) ^^ (y (a + j) && y (c + j)) ^^ (y (b + j) && y (c + j))))
        (o + j) (y (o + j) ^^ y (a + j) ^^ y (b + j) ^^ y (c + j)) := by
  have e1 : ¬ (c + j + 1 = a + j ∨ c + j + 1 = b + j) := by omega
  have e2 : ¬ (c + j + 1 = a + j ∨ c + j + 1 = c + j) := by omega
  have e3 : ¬ (c + j + 1 = b + j ∨ c + j + 1 = c + j) := by omega
  simp only [adBlk, CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, e1, e2, e3, h4, h5, h6, ite_false]
  funext w
  by_cases hw : w = o + j
  · subst hw
    simp only [Function.update_apply, if_true, ite_false, h1, h2, h3, h4, h5, h6, h7, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm]
  · by_cases hw2 : w = c + j + 1
    · subst hw2
      simp only [Function.update_apply, if_true, ite_false, h1, h2, h3, h4, h5, h6, h7, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, hw]
    · simp only [Function.update_apply, hw, hw2, ite_false]

theorem gAddCore_spec (p o a b c : ℕ) (cin : Bool) (x : ℕ → Bool)
    (hao : a + p ≤ o ∨ o + p ≤ a) (hbo : b + p ≤ o ∨ o + p ≤ b)
    (hac : a + p ≤ c ∨ c + p + 1 ≤ a) (hbc : b + p ≤ c ∨ c + p + 1 ≤ b) (hoc : o + p ≤ c ∨ c + p + 1 ≤ o)
    (ho : ∀ j < p, x (o + j) = false) (hc : ∀ j ≤ p, x (c + j) = false) :
    readReg p ((gAddCore p o a b c cin).act x) o =
      readReg p x a + readReg p x b + (if cin then 1 else 0) ∧
    ∀ w, (w < o ∨ o + p ≤ w) → (w < c ∨ c + p + 1 ≤ w) → (gAddCore p o a b c cin).act x w = x w := by
  -- state after the optional initial NOT
  set x0 : ℕ → Bool := CCircuit.act (if cin then ([CGate.not c] : CCircuit ℕ) else []) x with hx0def
  have hx0 : ∀ w, w ≠ c → x0 w = x w := by
    intro w hw
    cases cin <;> simp [hx0def, CCircuit.act, CGate.act, Function.update_apply, hw]
  have hx0c : x0 c = cin := by
    have := hc 0 (Nat.zero_le _)
    cases cin <;> simp_all [hx0def, CCircuit.act, CGate.act, Function.update_apply]
  have hgA : gAddCore p o a b c cin =
      (if cin then ([CGate.not c] : CCircuit ℕ) else []) ++ (List.range p).flatMap (adBlk o a b c) := rfl
  set A := readReg p x a with hA
  set B := readReg p x b with hB
  have hAj : ∀ j < p, A.getLsbD j = x (a + j) := by
    intro j hj; rw [hA, getLsbD_readReg]; simp [hj]
  have hBj : ∀ j < p, B.getLsbD j = x (b + j) := by
    intro j hj; rw [hB, getLsbD_readReg]; simp [hj]
  have key : ∀ i, i ≤ p →
      (∀ w, (∀ j < i, w ≠ c + j + 1 ∧ w ≠ o + j) → CCircuit.act ((List.range i).flatMap (adBlk o a b c)) x0 w = x0 w) ∧
      (∀ j ≤ i, CCircuit.act ((List.range i).flatMap (adBlk o a b c)) x0 (c + j) = BitVec.carry j A B cin) ∧
      (∀ j < i, CCircuit.act ((List.range i).flatMap (adBlk o a b c)) x0 (o + j) =
        (A.getLsbD j ^^ B.getLsbD j ^^ BitVec.carry j A B cin)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun w _ => by simp [CCircuit.act], ?_, fun j hj => absurd hj (by omega)⟩
      intro j hj
      have : j = 0 := by omega
      subst this
      simp [CCircuit.act, hx0c]
    | succ i ih =>
      intro hi
      obtain ⟨P1, P2, P3⟩ := ih (by omega)
      set y := CCircuit.act ((List.range i).flatMap (adBlk o a b c)) x0 with hy
      have hF : CCircuit.act ((List.range (i + 1)).flatMap (adBlk o a b c)) x0 = (adBlk o a b c i).act y := by
        rw [List.range_succ, List.flatMap_append, CCircuit.act_append]
        simp [hy]
      have ya : y (a + i) = x (a + i) := by
        rw [P1 _ (fun j hj => by omega), hx0 _ (by omega)]
      have yb : y (b + i) = x (b + i) := by
        rw [P1 _ (fun j hj => by omega), hx0 _ (by omega)]
      have yc : y (c + i) = BitVec.carry i A B cin := P2 i le_rfl
      have yc1 : y (c + i + 1) = false := by
        rw [P1 _ (fun j hj => by omega), hx0 _ (by omega)]
        have := hc (i + 1) (by omega)
        rwa [← add_assoc] at this
      have yo : y (o + i) = false := by
        rw [P1 _ (fun j hj => by omega), hx0 _ (by omega)]
        exact ho i (by omega)
      have hblk := adBlk_act o a b c i y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hcar : BitVec.carry (i + 1) A B cin = (false ^^ (x (a + i) && x (b + i)) ^^
          (x (a + i) && BitVec.carry i A B cin) ^^ (x (b + i) && BitVec.carry i A B cin)) := by
        rw [BitVec.carry_succ, hAj i (by omega), hBj i (by omega)]
        generalize x (a + i) = u
        generalize x (b + i) = v
        generalize BitVec.carry i A B cin = r
        revert u v r; decide
      rw [hF, hblk, ya, yb, yc, yc1, yo]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        have h1 := hw i (by omega)
        rw [Function.update_of_ne h1.2, Function.update_of_ne h1.1]
        exact P1 w (fun j hj => hw j (by omega))
      · intro j hj
        by_cases hji : j = i + 1
        · subst hji
          rw [Function.update_of_ne (by omega), ← add_assoc, Function.update_self, hcar]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact P2 j (by omega)
      · intro j hj
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, hAj j (by omega), hBj j (by omega)]
          generalize x (a + j) = u
          generalize x (b + j) = v
          generalize BitVec.carry j A B cin = r
          revert u v r; decide
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact P3 j (by omega)
  obtain ⟨P1, P2, P3⟩ := key p le_rfl
  have hact : (gAddCore p o a b c cin).act x = CCircuit.act ((List.range p).flatMap (adBlk o a b c)) x0 := by
    rw [hgA, CCircuit.act_append]
  have hcin : (if cin then 1 else 0 : BitVec p) = BitVec.setWidth p (BitVec.ofBool cin) := by
    cases cin
    · simp
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_one, BitVec.getLsbD_setWidth]
      by_cases h0 : i = 0
      · subst h0; simp [hi]
      · simp [h0]
  refine ⟨?_, ?_⟩
  · rw [hact]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_readReg, hcin, BitVec.getLsbD_add_add_bool hi, P3 i hi]
    simp [hi]
  · intro w hw1 hw2
    rw [hact, P1 w (fun j hj => by omega), hx0 w (by omega)]


theorem gAddCore_length (p o a b c : ℕ) (cin : Bool) :
    (gAddCore p o a b c cin).length = 6 * p + (if cin then 1 else 0) := by
  unfold gAddCore
  rw [List.length_append, List.length_flatMap]
  have : ∀ j ∈ List.range p, (([CGate.tof (a + j) (b + j) (c + j + 1), CGate.tof (a + j) (c + j) (c + j + 1),
     CGate.tof (b + j) (c + j) (c + j + 1),
     CGate.cnot (a + j) (o + j), CGate.cnot (b + j) (o + j), CGate.cnot (c + j) (o + j)] : CCircuit ℕ).length) = 6 := by
    intro j _; rfl
  rw [List.map_congr_left this]
  cases cin <;> simp <;> omega

end GwPaper.Qg

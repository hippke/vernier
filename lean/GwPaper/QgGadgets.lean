-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgRegister
import GwPaper.QgCGate

/-!
# Simple gadgets: input copy, constants, shifts, sign test, bitwise gates (package `QgGadgets`)

Statements. Let the block `[o, o + Q p)` be zero and the operand registers `[rb a, rb a + p)` (and `rb b`) be disjoint
from it (`Sep`).  Then the gadget of
* `inp s w` (with `s + w ≤ o`) writes `inWord p x s w`;
* `cnst c` writes `BitVec.ofInt p (κ c)`;
* `sar a k` (`p ≥ 1`) writes `A.sshiftRight k`; `ge0 a` (`p ≥ 1`) writes `if A.msb then 0 else 1`;
* `bnot a`, `band a b`, `bor a b` write `~~~A`, `A &&& B`, `A ||| B`;
and changes no wire outside `[o, o + p)`.  Gate counts: `≤ p`, `≤ p`, `p`, `2`, `2p`, `p`, `3p`.

Source: standard reversible gadgets (the quantum-search notes, sect. 2: "compute-copy-uncompute"; constants "compiled as controls on known
gates": a constant is loaded by NOT gates on the bits that are one).

Proof plan (each item).
1. All gates target `o + j`, `j < p`, and read wires outside the block (`Sep`), except `ge0` whose NOT reads/targets
   `o`.  The gates act on distinct targets, so by induction over `List.range p` (`List.range_succ`,
   `List.map_append`/`List.flatMap_append`, `CCircuit.act_append`) after the gates for `j < i` the wire `o + j` holds
   the intended bit for `j < i` and all other wires are unchanged (`Function.update_apply`, `omega` for `≠`).
2. Bits of the results: `BitVec.getLsbD_sshiftRight` (bit `j` of `A >>> k` (signed) is `A_{j+k}` if `j + k < p`, else
   `msb A = A_{p-1}`; `BitVec.msb_eq_getLsbD_last`), `BitVec.getLsbD_not`, `BitVec.getLsbD_and`, `BitVec.getLsbD_or`
   (`(a ^^ b) ^^ (a && b) = a || b`: `cases a <;> cases b <;> rfl`), `BitVec.getLsbD_ofInt`, `getLsbD_inWord`,
   for `ge0`: bit `0` of `1` (`BitVec.getLsbD_one`) and of `0`.
3. Conclude with `BitVec.eq_of_getLsbD_eq` and `getLsbD_readReg`; frame from `CCircuit.act_of_ne_targets`.
4. Lengths: `List.length_map`, `List.length_flatMap`, `List.length_filter_le`.
-/

namespace GwPaper.Qg

variable {K : Type*}

/-! ### Generic lemma: flat-mapped gadgets with one target per bit -/

private theorem qgg_Q (p : ℕ) : p ≤ Q p := by unfold Q; nlinarith

private theorem qgg_flat_act (p o : ℕ) (f : ℕ → CCircuit ℕ) (g : ℕ → Bool) (x : ℕ → Bool)
    (htar : ∀ j < p, ∀ gt ∈ f j, gt.target = o + j)
    (hread : ∀ j < p, ∀ y : ℕ → Bool, (∀ v, (v < o ∨ o + p ≤ v) → y v = x v) →
      (f j).act y (o + j) = xor (y (o + j)) (g j)) :
    ∀ i ≤ p, CCircuit.act ((List.range i).flatMap f) x =
      fun v => if o ≤ v ∧ v < o + i then xor (x v) (g (v - o)) else x v := by
  intro i
  induction i with
  | zero => intro _; funext v; simp [CCircuit.act]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, CCircuit.act_append, ih']
    funext v
    by_cases hv : v = o + i
    · subst hv
      rw [hread i (by omega) _ (by intro v hv; beta_reduce; rw [if_neg (by omega)])]
      beta_reduce
      rw [if_neg (by omega), if_pos (by omega)]
      simp
    · rw [CCircuit.act_of_ne_targets _ _ _ (by
        intro gt hgt e; exact hv (e.trans (htar i (by omega) gt hgt)))]
      beta_reduce
      split_ifs <;> first | rfl | (exfalso; omega)

private theorem qgg_flat_spec (p o : ℕ) (f : ℕ → CCircuit ℕ) (g : ℕ → Bool) (x : ℕ → Bool)
    (htar : ∀ j < p, ∀ gt ∈ f j, gt.target = o + j)
    (hread : ∀ j < p, ∀ y : ℕ → Bool, (∀ v, (v < o ∨ o + p ≤ v) → y v = x v) →
      (f j).act y (o + j) = xor (y (o + j)) (g j))
    (hblk : ∀ j < Q p, x (o + j) = false) :
    (∀ j < p, CCircuit.act ((List.range p).flatMap f) x (o + j) = g j) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → CCircuit.act ((List.range p).flatMap f) x v = x v := by
  rw [qgg_flat_act p o f g x htar hread p le_rfl]
  have hQ := qgg_Q p
  constructor
  · intro j hj
    simp only
    rw [if_pos (by omega), hblk j (by omega)]
    simp
  · intro v hv
    simp only
    rw [if_neg (by omega)]

private theorem qgg_filter_map {α β : Type*} (l : List α) (P : α → Bool) (h : α → β) :
    (l.filter P).map h = l.flatMap (fun a => if P a = true then [h a] else []) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    by_cases hP : P a = true
    · simp [hP, ih]
    · simp [hP, ih]

private theorem qgg_map_eq {α β : Type*} (l : List α) (h : α → β) :
    l.map h = l.flatMap (fun a => [h a]) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem qgg_bits {p : ℕ} (x : ℕ → Bool) (o : ℕ) (y : ℕ → Bool) (B : BitVec p)
    (hy : ∀ j < p, y (o + j) = B.getLsbD j) : readReg p y o = B := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readReg, hy i hi]
  simp [hi]


theorem gadget_inp_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (s w : ℕ) (x : ℕ → Bool)
    (hs : s + w ≤ o) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.inp s w)).act x) o = inWord p x s w ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.inp s w)).act x v = x v := by
  have hg : gadget p κ o rb (.inp s w) =
      (List.range p).flatMap (fun j => if decide (j < w) = true then [CGate.cnot (s + j) (o + j)] else []) := by
    simp only [gadget]; exact qgg_filter_map _ _ _
  rw [hg]
  have hS := qgg_flat_spec p o (fun j => if decide (j < w) = true then [CGate.cnot (s + j) (o + j)] else [])
    (fun j => decide (j < w) && x (s + j)) x
    (by
      intro j hj gt hgt
      by_cases h : j < w
      · simp [h] at hgt; subst hgt; rfl
      · simp [h] at hgt)
    (by
      intro j hj y hy
      by_cases h : j < w
      · have hne : s ≠ o := by omega
        have hyy : y (s + j) = x (s + j) := hy (s + j) (Or.inl (by omega))
        simp [h, CCircuit.act, CGate.act, hne, hyy]
      · simp [h, CCircuit.act]) hblk
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  rw [hS.1 j hj, getLsbD_inWord]
  simp [hj]

theorem gadget_cnst_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (c : K) (x : ℕ → Bool)
    (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.cnst c)).act x) o = BitVec.ofInt p (κ c) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.cnst c)).act x v = x v := by
  have hg : gadget p κ o rb (.cnst c) =
      (List.range p).flatMap (fun j => if (BitVec.ofInt p (κ c)).getLsbD j = true then [CGate.not (o + j)] else []) := by
    simp only [gadget]; exact qgg_filter_map _ _ _
  rw [hg]
  have hS := qgg_flat_spec p o
    (fun j => if (BitVec.ofInt p (κ c)).getLsbD j = true then [CGate.not (o + j)] else [])
    (fun j => (BitVec.ofInt p (κ c)).getLsbD j) x
    (by
      intro j hj gt hgt
      by_cases h : (BitVec.ofInt p (κ c)).getLsbD j = true
      · simp [h] at hgt; subst hgt; rfl
      · simp [h] at hgt)
    (by
      intro j hj y hy
      by_cases h : (BitVec.ofInt p (κ c)).getLsbD j = true
      · simp [h, CCircuit.act, CGate.act]
      · simp only [Bool.not_eq_true] at h
        simp [h, CCircuit.act])
    hblk
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  exact hS.1 j hj

theorem gadget_sar_spec (p : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a k : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.sar a k)).act x) o = (readReg p x (rb a)).sshiftRight k ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.sar a k)).act x v = x v := by
  have hg : gadget p κ o rb (.sar a k) =
      (List.range p).flatMap (fun j => [CGate.cnot (rb a + min (j + k) (p - 1)) (o + j)]) := by
    simp only [gadget]; exact qgg_map_eq _ _
  rw [hg]
  have hS := qgg_flat_spec p o (fun j => [CGate.cnot (rb a + min (j + k) (p - 1)) (o + j)])
    (fun j => x (rb a + min (j + k) (p - 1))) x
    (by
      intro j hj gt hgt
      simp at hgt; subst hgt; rfl)
    (by
      intro j hj y hy
      have hQ := qgg_Q p
      have hne : rb a + min (j + k) (p - 1) ≠ o + j := by
        rcases ha with h | h <;> omega
      have hyy : y (rb a + min (j + k) (p - 1)) = x (rb a + min (j + k) (p - 1)) :=
        hy (rb a + min (j + k) (p - 1)) (by rcases ha with h | h <;> omega)
      simp [CCircuit.act, CGate.act, hne, hyy]) hblk
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  rw [hS.1 j hj, BitVec.getLsbD_sshiftRight, getLsbD_readReg, BitVec.msb_eq_getLsbD_last, getLsbD_readReg]
  by_cases h : k + j < p
  · simp only [h, if_true, show ¬ (p ≤ j) by omega, decide_false, Bool.not_false, Bool.true_and,
      show min (j + k) (p - 1) = j + k by omega, show j + k < p by omega, decide_true, Bool.true_and]
    rw [Nat.add_comm k j]
  · simp only [h, if_false, show ¬ (p ≤ j) by omega, decide_false, Bool.not_false, Bool.true_and,
      show min (j + k) (p - 1) = p - 1 by omega, show p - 1 < p by omega, decide_true, Bool.true_and]

theorem gadget_ge0_spec (p : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.ge0 a)).act x) o = (if (readReg p x (rb a)).msb then 0 else 1) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.ge0 a)).act x v = x v := by
  have hQ := qgg_Q p
  have hne : rb a + (p - 1) ≠ o := by rcases ha with h | h <;> omega
  have ho : x o = false := by simpa using hblk 0 (by omega)
  have hact : (gadget p κ o rb (.ge0 a)).act x =
      Function.update x o (!(x (rb a + (p - 1)))) := by
    simp [gadget, CCircuit.act, CGate.act, hne, ho, Function.update_apply]
  rw [hact]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_readReg, BitVec.msb_eq_getLsbD_last, getLsbD_readReg]
    by_cases hi0 : i = 0
    · subst hi0
      cases hm : x (rb a + (p - 1)) <;> simp [hm, hi, show p - 1 < p by omega]
    · have h1 : o + i ≠ o := by omega
      have h2 := hblk i (by omega)
      cases hm : x (rb a + (p - 1)) <;>
        simp [Function.update_apply, h1, h2, hm, hi, hi0, show p - 1 < p by omega]
  · intro v hv
    rw [Function.update_of_ne (by omega)]

theorem gadget_bnot_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.bnot a)).act x) o = ~~~(readReg p x (rb a)) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.bnot a)).act x v = x v := by
  have hS := qgg_flat_spec p o (fun j => [CGate.cnot (rb a + j) (o + j), CGate.not (o + j)])
    (fun j => !x (rb a + j)) x
    (by
      intro j hj gt hgt
      simp at hgt; rcases hgt with rfl | rfl <;> rfl)
    (by
      intro j hj y hy
      have hQ := qgg_Q p
      have hne : rb a + j ≠ o + j := by rcases ha with h | h <;> omega
      have hyy : y (rb a + j) = x (rb a + j) := hy (rb a + j) (by rcases ha with h | h <;> omega)
      simp only [CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, hne, if_false,
        Function.update_self, Function.update_idem, hyy]
      cases y (o + j) <;> cases x (rb a + j) <;> rfl) hblk
  have hg : gadget p κ o rb (.bnot a) =
      (List.range p).flatMap (fun j => [CGate.cnot (rb a + j) (o + j), CGate.not (o + j)]) := rfl
  rw [hg]
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  rw [hS.1 j hj, BitVec.getLsbD_not, getLsbD_readReg]
  simp [hj]

theorem gadget_band_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hb : Sep p o (rb b)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.band a b)).act x) o = readReg p x (rb a) &&& readReg p x (rb b) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.band a b)).act x v = x v := by
  have hg : gadget p κ o rb (.band a b) =
      (List.range p).flatMap (fun j => [CGate.tof (rb a + j) (rb b + j) (o + j)]) := by
    simp only [gadget]; exact qgg_map_eq _ _
  rw [hg]
  have hS := qgg_flat_spec p o (fun j => [CGate.tof (rb a + j) (rb b + j) (o + j)])
    (fun j => x (rb a + j) && x (rb b + j)) x
    (by
      intro j hj gt hgt
      simp at hgt; subst hgt; rfl)
    (by
      intro j hj y hy
      have hQ := qgg_Q p
      have hne1 : ¬ (o + j = rb a + j ∨ o + j = rb b + j) := by
        rcases ha with h | h <;> rcases hb with h' | h' <;> omega
      have hya : y (rb a + j) = x (rb a + j) := hy (rb a + j) (by rcases ha with h | h <;> omega)
      have hyb : y (rb b + j) = x (rb b + j) := hy (rb b + j) (by rcases hb with h | h <;> omega)
      have hne1' : ¬ (o = rb a ∨ o = rb b) := by
        rcases ha with h | h <;> rcases hb with h' | h' <;> omega
      simp [CCircuit.act, CGate.act, hne1', hya, hyb]) hblk
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  rw [hS.1 j hj, BitVec.getLsbD_and, getLsbD_readReg, getLsbD_readReg]
  simp [hj]

theorem gadget_bor_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hb : Sep p o (rb b)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.bor a b)).act x) o = readReg p x (rb a) ||| readReg p x (rb b) ∧
    ∀ v, (v < o ∨ o + p ≤ v) → (gadget p κ o rb (.bor a b)).act x v = x v := by
  have hS := qgg_flat_spec p o
    (fun j => [CGate.cnot (rb a + j) (o + j), CGate.cnot (rb b + j) (o + j), CGate.tof (rb a + j) (rb b + j) (o + j)])
    (fun j => x (rb a + j) || x (rb b + j)) x
    (by
      intro j hj gt hgt
      simp at hgt; rcases hgt with rfl | rfl | rfl <;> rfl)
    (by
      intro j hj y hy
      have hQ := qgg_Q p
      have hne1 : ¬ (o + j = rb a + j ∨ o + j = rb b + j) := by
        rcases ha with h | h <;> rcases hb with h' | h' <;> omega
      have hne2 : rb a + j ≠ o + j := by rcases ha with h | h <;> omega
      have hne3 : rb b + j ≠ o + j := by rcases hb with h | h <;> omega
      have hya : y (rb a + j) = x (rb a + j) := hy (rb a + j) (by rcases ha with h | h <;> omega)
      have hyb : y (rb b + j) = x (rb b + j) := hy (rb b + j) (by rcases hb with h | h <;> omega)
      simp only [CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, hne1, hne2, hne3, if_false,
        Function.update_self, Function.update_idem, hya, hyb, Function.update_of_ne hne2,
        Function.update_of_ne hne3, not_false_eq_true]
      cases y (o + j) <;> cases x (rb a + j) <;> cases x (rb b + j) <;> rfl) hblk
  have hg : gadget p κ o rb (.bor a b) =
      (List.range p).flatMap (fun j =>
        [CGate.cnot (rb a + j) (o + j), CGate.cnot (rb b + j) (o + j), CGate.tof (rb a + j) (rb b + j) (o + j)]) := rfl
  rw [hg]
  refine ⟨?_, hS.2⟩
  apply qgg_bits x o
  intro j hj
  rw [hS.1 j hj, BitVec.getLsbD_or, getLsbD_readReg, getLsbD_readReg]
  simp [hj]

theorem gadget_simple_length (p : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (ins : Instr K)
    (hins : ∀ a b, ins ≠ .add a b ∧ ins ≠ .sub a b ∧ ins ≠ .mul a b) :
    (gadget p κ o rb ins).length ≤ 3 * p := by
  cases ins with
  | inp s w =>
    simp only [gadget, List.length_map]
    calc _ ≤ (List.range p).length := List.length_filter_le _ _
      _ ≤ 3 * p := by simp; omega
  | cnst c =>
    simp only [gadget, List.length_map]
    calc _ ≤ (List.range p).length := List.length_filter_le _ _
      _ ≤ 3 * p := by simp; omega
  | add a b => exact absurd rfl (hins a b).1
  | sub a b => exact absurd rfl (hins a b).2.1
  | mul a b => exact absurd rfl (hins a b).2.2
  | sar a k => simp [gadget]; omega
  | ge0 a => simp [gadget]; omega
  | bnot a => simp [gadget, List.length_flatMap]; omega
  | band a b => simp [gadget]; omega
  | bor a b => simp [gadget, List.length_flatMap]; omega

end GwPaper.Qg

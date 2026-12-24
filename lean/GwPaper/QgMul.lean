-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgAdder
import GwPaper.QgGadgets

/-!
# The multiplier gadget (package `QgMul`)

Statement. Block `[o, o + Q p)` zero, operand registers separated from it (they may coincide).  The `mul a b` gadget
(`gMul`) writes `A * B` (mod `2^p`) into `[o, o + p)`, changes no wire outside the block, and has at most `7p² + p`
gates.

Layout inside the block (all below `o + 3p² + 3p ≤ o + Q p`): masks `M_i = o + p + i p` (`i < p`), accumulators
`Acc_i = o + p + p² + i p` (`i ≤ p`, `Acc_0` stays zero), carries `Cr_i = o + p + p² + (p+1)p + i(p+1)`.

Source: schoolbook shift-and-add multiplication, `A · B = ∑_{i<p} B_i · (A <<< i)` (mod `2^p`).

Proof plan.
1. Induction on `i ≤ p` over the first `i` steps (`List.range_succ`, `List.flatMap_append`, `CCircuit.act_append`).
   Invariant: operands unchanged; `readReg Acc_{i'} = ∑_{i''<i'} (if B_{i''} then A <<< i'' else 0)` for `i' ≤ i`;
   mask registers `M_{i'}` (`i' < i`) hold `if B_{i'} then A <<< i' else 0`; everything in the block from `M_i`, `Acc_{i+1}`,
   `Cr_i` on is still zero; output register zero.
2. Step `i`: the Toffolis `tof (a + (j-i)) (b+i) (M_i + j)` for `i ≤ j < p` write the mask
   (`BitVec.getLsbD_shiftLeft`: bit `j` of `A <<< i` is `A_{j-i}` for `j ≥ i`, else `false`); then `gAddCore_spec` with
   `o := Acc_{i+1}`, `a := Acc_i`, `b := M_i`, `c := Cr_i`, `cin = false` (disjointness by `nlinarith`/`omega` on the
   layout offsets).
3. Final copy (`p` CNOTs from `Acc_p` into the zero output register) as in `gadget_bnot_spec`'s induction.
4. `∑_{i<p} (if B_i then A <<< i else 0) = A * B`: `BitVec` lemma by induction on bits — use `BitVec.toNat`:
   `(A <<< i).toNat = A.toNat · 2^i mod 2^p` (`BitVec.toNat_shiftLeft`), `B.toNat = ∑_{i<p} B_i 2^i`
   (`Nat.testBit` expansion, e.g. `Nat.eq_of_testBit_eq` or `BitVec.toNat_eq_sum`-type lemma), `BitVec.toNat_mul`,
   then `Nat.ModEq`/`Finset.sum_nat_mod`.  (Alternatively `BitVec.mul_eq_sum`-style lemma if present.)
5. Length: `∑_{i<p} ((p - i) + 6p) + p ≤ 7p² + p` (`List.length_filter_le`, `gAddCore_length`, `Finset.sum_le_sum`).
-/

namespace GwPaper.Qg

variable {K : Type*}

/-! ### Positions of the scratch registers -/

private def mM (p o i : ℕ) : ℕ := o + p + i * p
private def mA (p o i : ℕ) : ℕ := o + p + p * p + i * p
private def mC (p o i : ℕ) : ℕ := o + p + p * p + (p + 1) * p + i * (p + 1)

/-- the circuit of the masks of step `i` -/
private def mulMask (p o a b i : ℕ) : CCircuit ℕ :=
  ((List.range p).filter (fun j => i ≤ j)).map (fun j => CGate.tof (a + (j - i)) (b + i) (mM p o i + j))

private def mulStep (p o a b i : ℕ) : CCircuit ℕ :=
  mulMask p o a b i ++ gAddCore p (mA p o (i + 1)) (mA p o i) (mM p o i) (mC p o i) false

private def mulCopy (p o : ℕ) : CCircuit ℕ :=
  (List.range p).map (fun j => CGate.cnot (mA p o p + j) (o + j))

private theorem gMul_eq (p o a b : ℕ) :
    gMul p o a b = (List.range p).flatMap (mulStep p o a b) ++ mulCopy p o := rfl

/-- partial sums of the shift-and-add multiplication -/
private def qgmAcc {p : ℕ} (A B : BitVec p) : ℕ → BitVec p
  | 0 => 0
  | k + 1 => qgmAcc A B k + (if B.getLsbD k then A <<< k else 0)

private theorem qgmAcc_toNat {p : ℕ} (A B : BitVec p) (k : ℕ) :
    (qgmAcc A B k).toNat = A.toNat * (B.toNat % 2 ^ k) % 2 ^ p := by
  induction k with
  | zero => simp [qgmAcc, Nat.mod_one]
  | succ k ih =>
    simp only [qgmAcc]
    rw [BitVec.toNat_add, ih]
    have hm := Nat.mod_pow_succ (x := B.toNat) (b := 2) (k := k)
    have hbit : B.getLsbD k = decide (B.toNat / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hlt : B.toNat / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : B.toNat / 2 ^ k % 2 = 0 ∨ B.toNat / 2 ^ k % 2 = 1) with h | h
    · rw [hm, hbit, h]
      simp
    · rw [hm, hbit, h]
      simp only [decide_true, ite_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mul_one]
      rw [mul_add]
      exact (Nat.add_mod _ _ _).symm

private theorem mask_val (p i : ℕ) (hi : i < p) (x y1 : ℕ → Bool) (a b M : ℕ)
    (h : ∀ j < p, y1 (M + j) = (decide (i ≤ j) && (x (a + (j - i)) && x (b + i)))) :
    readReg p y1 M = if (readReg p x b).getLsbD i then readReg p x a <<< i else 0 := by
  have hB : (readReg p x b).getLsbD i = x (b + i) := by rw [getLsbD_readReg]; simp [hi]
  rw [hB]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_readReg, h j hj]
  cases hxb : x (b + i)
  · simp
  · simp only [ite_true, BitVec.getLsbD_shiftLeft, getLsbD_readReg]
    by_cases hij : i ≤ j
    · have : j - i < p := by omega
      simp [hj, hij, this, show ¬ j < i by omega]
    · simp [hj, hij]

/-! ### One gate per target bit -/

private theorem qgm_flat_act (p t : ℕ) (f : ℕ → CCircuit ℕ) (g : ℕ → Bool) (x : ℕ → Bool)
    (htar : ∀ j < p, ∀ gt ∈ f j, gt.target = t + j)
    (hread : ∀ j < p, ∀ y : ℕ → Bool, (∀ v, (v < t ∨ t + p ≤ v) → y v = x v) →
      (f j).act y (t + j) = xor (y (t + j)) (g j)) :
    ∀ i ≤ p, CCircuit.act ((List.range i).flatMap f) x =
      fun v => if t ≤ v ∧ v < t + i then xor (x v) (g (v - t)) else x v := by
  intro i
  induction i with
  | zero => intro _; funext v; simp [CCircuit.act]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, CCircuit.act_append, ih']
    funext v
    by_cases hv : v = t + i
    · subst hv
      rw [hread i (by omega) _ (by intro v hv; beta_reduce; rw [if_neg (by omega)])]
      beta_reduce
      rw [if_neg (by omega), if_pos (by omega)]
      simp
    · rw [CCircuit.act_of_ne_targets _ _ _ (by
        intro gt hgt e; exact hv (e.trans (htar i (by omega) gt hgt)))]
      beta_reduce
      split_ifs <;> first | rfl | (exfalso; omega)

private theorem qgm_flat (p t : ℕ) (f : ℕ → CCircuit ℕ) (g : ℕ → Bool) (x : ℕ → Bool)
    (htar : ∀ j < p, ∀ gt ∈ f j, gt.target = t + j)
    (hread : ∀ j < p, ∀ y : ℕ → Bool, (∀ v, (v < t ∨ t + p ≤ v) → y v = x v) →
      (f j).act y (t + j) = xor (y (t + j)) (g j))
    (hz : ∀ j < p, x (t + j) = false) :
    (∀ j < p, CCircuit.act ((List.range p).flatMap f) x (t + j) = g j) ∧
    ∀ v, (v < t ∨ t + p ≤ v) → CCircuit.act ((List.range p).flatMap f) x v = x v := by
  rw [qgm_flat_act p t f g x htar hread p le_rfl]
  constructor
  · intro j hj
    simp only
    rw [if_pos (by omega), hz j hj]
    simp
  · intro v hv
    simp only
    rw [if_neg (by omega)]

private theorem qgm_filter_map {α β : Type*} (l : List α) (P : α → Bool) (h : α → β) :
    (l.filter P).map h = l.flatMap (fun a => if P a = true then [h a] else []) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    by_cases hP : P a = true
    · simp [hP, ih]
    · simp [hP, ih]

private theorem qgm_map_eq {α β : Type*} (l : List α) (h : α → β) :
    l.map h = l.flatMap (fun a => [h a]) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem mulMask_spec (p o a b i : ℕ) (y : ℕ → Bool)
    (hz : ∀ j < p, y (mM p o i + j) = false)
    (hao : ∀ j < p, a + j < mM p o i ∨ mM p o i + p ≤ a + j)
    (hbo : b + i < mM p o i ∨ mM p o i + p ≤ b + i) :
    (∀ j < p, (mulMask p o a b i).act y (mM p o i + j) =
        (decide (i ≤ j) && (y (a + (j - i)) && y (b + i)))) ∧
    ∀ v, (v < mM p o i ∨ mM p o i + p ≤ v) → (mulMask p o a b i).act y v = y v := by
  have hg : mulMask p o a b i = (List.range p).flatMap (fun j =>
      if i ≤ j then [CGate.tof (a + (j - i)) (b + i) (mM p o i + j)] else []) := by
    unfold mulMask
    rw [qgm_filter_map]
    simp only [decide_eq_true_eq]
  rw [hg]
  apply qgm_flat p (mM p o i) _ (fun j => decide (i ≤ j) && (y (a + (j - i)) && y (b + i))) y
  · intro j hj gt hgt
    by_cases h : i ≤ j
    · simp [h] at hgt; subst hgt; rfl
    · simp [h] at hgt
  · intro j hj y' hy'
    by_cases h : i ≤ j
    · have h1 := hao (j - i) (by omega)
      have e1 : mM p o i + j ≠ a + (j - i) := by omega
      have e2 : mM p o i + j ≠ b + i := by omega
      have y1 : y' (a + (j - i)) = y (a + (j - i)) := hy' _ (by omega)
      have y2 : y' (b + i) = y (b + i) := hy' _ (by omega)
      have e3 : ¬ (mM p o i + j = a + (j - i) ∨ mM p o i + j = b + i) := by omega
      simp only [h, if_true, CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, e3, if_false,
        Function.update_self, y1, y2, decide_true, Bool.true_and]
    · simp [h, CCircuit.act]
  · exact hz

/-- arithmetic on the scratch layout -/
local macro "ar" : tactic =>
  `(tactic| (simp only [mM, mA, mC, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *; omega))

/-- the invariant after `i` steps -/
private def MInv (p o a b : ℕ) (x y : ℕ → Bool) (i : ℕ) : Prop :=
  (∀ w, (w < o ∨ o + Q p ≤ w) → y w = x w) ∧
  (∀ w, o ≤ w → w < o + Q p →
    (w < o + p ∨ (mM p o i ≤ w ∧ w < mA p o 0) ∨ (mA p o (i + 1) ≤ w ∧ w < mC p o 0) ∨ mC p o i ≤ w) →
    y w = false) ∧
  (∀ k < i, ∀ j < p, y (mM p o k + j) = (decide (k ≤ j) && (x (a + (j - k)) && x (b + k)))) ∧
  (∀ k ≤ i, readReg p y (mA p o k) = qgmAcc (readReg p x a) (readReg p x b) k)

private theorem mulStep_inv (p o a b : ℕ) (x : ℕ → Bool) (ha : Sep p o a) (hb : Sep p o b)
    (i : ℕ) (hi : i < p) (y : ℕ → Bool) (h : MInv p o a b x y i) :
    MInv p o a b x ((mulStep p o a b i).act y) (i + 1) := by
  obtain ⟨F, Z, Mk, Ak⟩ := h
  have hQ : Q p = 4 * (p * p) + 4 * p + 4 := by unfold Q; ring
  have hip : i * p + p ≤ p * p := by nlinarith
  unfold Sep at ha hb
  have hMS := mulMask_spec p o a b i y
    (fun j hj => Z _ (by ar) (by ar) (Or.inr (Or.inl ⟨by ar, by ar⟩)))
    (fun j hj => by ar) (by ar)
  have hst : (mulStep p o a b i).act y =
      (gAddCore p (mA p o (i + 1)) (mA p o i) (mM p o i) (mC p o i) false).act
        ((mulMask p o a b i).act y) := by
    unfold mulStep; rw [CCircuit.act_append]
  generalize (mulMask p o a b i).act y = y1 at hMS hst
  have hAdd := gAddCore_spec p (mA p o (i + 1)) (mA p o i) (mM p o i) (mC p o i) false y1
    (by ar) (by ar) (by ar) (by ar) (by ar)
    (fun j hj => by
      rw [hMS.2 _ (by ar), Z _ (by ar) (by ar) (Or.inr (Or.inr (Or.inl ⟨by ar, by ar⟩)))])
    (fun j hj => by
      rw [hMS.2 _ (by ar), Z _ (by ar) (by ar) (Or.inr (Or.inr (Or.inr (by ar))))])
  rw [hst]
  generalize (gAddCore p (mA p o (i + 1)) (mA p o i) (mM p o i) (mC p o i) false).act y1 = y2 at hAdd ⊢
  have hfr : ∀ w, (w < mM p o i ∨ mM p o i + p ≤ w) → (w < mA p o (i + 1) ∨ mA p o (i + 1) + p ≤ w) →
      (w < mC p o i ∨ mC p o i + p + 1 ≤ w) → y2 w = y w := by
    intro w h1 h2 h3
    rw [hAdd.2 w h2 h3, hMS.2 w h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hfr w (by ar) (by ar) (by ar)]
    exact F w hw
  · intro w h1 h2 hz
    rw [hfr w (by ar) (by ar) (by ar)]
    exact Z w h1 h2 (by ar)
  · intro k hk j hj
    by_cases hki : k < i
    · have hk1 := Nat.mul_le_mul_right p (show k + 1 ≤ i by omega)
      rw [hfr _ (by ar) (by ar) (by ar)]
      exact Mk k hki j hj
    · have hk : k = i := by omega
      subst hk
      rw [hAdd.2 _ (by ar) (by ar), hMS.1 j hj, F _ (by ar), F _ (by ar)]
  · intro k hk
    by_cases hki : k ≤ i
    · have hk1 := Nat.mul_le_mul_right p hki
      rw [← Ak k hki]
      apply readReg_congr
      intro j hj
      rw [hfr _ (by ar) (by ar) (by ar)]
    · have hk : k = i + 1 := by omega
      subst hk
      rw [hAdd.1]
      have e1 : readReg p y1 (mA p o i) = readReg p y (mA p o i) :=
        readReg_congr p _ _ _ (fun j hj => hMS.2 _ (by ar))
      have e2 : readReg p y1 (mM p o i) =
          if (readReg p x b).getLsbD i then readReg p x a <<< i else 0 := by
        apply mask_val p i hi x y1 a b
        intro j hj
        rw [hMS.1 j hj, F _ (by ar), F _ (by ar)]
      rw [e1, e2, Ak i le_rfl]
      simp [qgmAcc]

private theorem qgmAcc_p {p : ℕ} (A B : BitVec p) : qgmAcc A B p = A * B := by
  apply BitVec.eq_of_toNat_eq
  rw [qgmAcc_toNat, BitVec.toNat_mul, Nat.mod_eq_of_lt B.isLt]

theorem gadget_mul_length (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) :
    (gadget p κ o rb (.mul a b)).length ≤ 7 * p ^ 2 + p := by
  show (gMul p o (rb a) (rb b)).length ≤ _
  rw [gMul_eq, List.length_append, List.length_flatMap]
  have h1 : ∀ i ∈ List.range p, (mulStep p o (rb a) (rb b) i).length ≤ 7 * p := by
    intro i _
    unfold mulStep mulMask
    rw [List.length_append, gAddCore_length, List.length_map]
    have := List.length_filter_le (fun j => decide (i ≤ j)) (List.range p)
    rw [List.length_range] at this
    simp only [Bool.false_eq_true, ite_false]
    omega
  have h2 := List.sum_le_length_nsmul ((List.range p).map (fun i => (mulStep p o (rb a) (rb b) i).length))
    (7 * p) (by simpa using h1)
  have h3 : (mulCopy p o).length = p := by simp [mulCopy]
  rw [h3]
  simp only [List.length_map, List.length_range, smul_eq_mul] at h2
  nlinarith

private theorem mulLoop_inv (p o a b : ℕ) (x : ℕ → Bool) (ha : Sep p o a) (hb : Sep p o b)
    (hblk : ∀ j < Q p, x (o + j) = false) :
    ∀ i ≤ p, MInv p o a b x (CCircuit.act ((List.range i).flatMap (mulStep p o a b)) x) i := by
  have hQ : Q p = 4 * (p * p) + 4 * p + 4 := by unfold Q; ring
  intro i
  induction i with
  | zero =>
    intro _
    simp only [List.range_zero, List.flatMap_nil, CCircuit.act_nil]
    refine ⟨fun _ _ => rfl, ?_, fun k hk => absurd hk (by omega), ?_⟩
    · intro w h1 h2 _
      have := hblk (w - o) (by omega)
      rwa [show o + (w - o) = w by omega] at this
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [qgmAcc]
      apply readReg_zero
      intro j hj
      have := hblk (p + p * p + j) (by simp only [Q] at *; nlinarith)
      rw [show o + (p + p * p + j) = mA p o 0 + j by simp only [mA]; ring] at this
      exact this
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, CCircuit.act_append]
    exact mulStep_inv p o a b x ha hb i (by omega) _ (ih (by omega))

theorem gadget_mul_spec (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (a b : ℕ) (x : ℕ → Bool)
    (ha : Sep p o (rb a)) (hb : Sep p o (rb b)) (hblk : ∀ j < Q p, x (o + j) = false) :
    readReg p ((gadget p κ o rb (.mul a b)).act x) o = readReg p x (rb a) * readReg p x (rb b) ∧
    ∀ v, (v < o ∨ o + Q p ≤ v) → (gadget p κ o rb (.mul a b)).act x v = x v := by
  have hQ : Q p = 4 * (p * p) + 4 * p + 4 := by unfold Q; ring
  have hinv := mulLoop_inv p o (rb a) (rb b) x ha hb hblk p le_rfl
  obtain ⟨F, Z, Mk, Ak⟩ := hinv
  have hg : gadget p κ o rb (.mul a b) = gMul p o (rb a) (rb b) := rfl
  rw [hg, gMul_eq, CCircuit.act_append]
  generalize CCircuit.act ((List.range p).flatMap (mulStep p o (rb a) (rb b))) x = y at F Z Ak ⊢
  have hcp : mulCopy p o = (List.range p).flatMap (fun j => [CGate.cnot (mA p o p + j) (o + j)]) := by
    unfold mulCopy; rw [qgm_map_eq]
  have hfl := qgm_flat p o (fun j => [CGate.cnot (mA p o p + j) (o + j)]) (fun j => y (mA p o p + j)) y
    (by intro j hj gt hgt; simp at hgt; subst hgt; rfl)
    (by
      intro j hj y' hy'
      have hne : mA p o p + j ≠ o + j := by simp only [mA] at *; omega
      have h1 : y' (mA p o p + j) = y (mA p o p + j) := hy' _ (by simp only [mA] at *; omega)
      simp only [CCircuit.act, List.foldl_cons, List.foldl_nil, CGate.act, hne, ite_false,
        Function.update_self, h1])
    (fun j hj => Z _ (by omega) (by simp only [Q] at *; nlinarith) (Or.inl (by omega)))
  rw [hcp]
  refine ⟨?_, ?_⟩
  · rw [← qgmAcc_p, ← Ak p le_rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_readReg, getLsbD_readReg, hfl.1 j hj]
  · intro v hv
    rw [hfl.2 v (by omega)]
    exact F v hv

end GwPaper.Qg

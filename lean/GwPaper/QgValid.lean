-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgColCount
import GwPaper.QgRegister

/-!
# Only valid labels are marked (package `QgValid`)

Statements.
* A program of the form `[inp 0 n1, inp n1 n2] ++ R ++ validGen 0 1 acc (|R| + 2)` marks only labels with
  `b < bmax` and `k < kmax` (under `bvInterp` with `p ≥ n1 + 2`, `p ≥ n2 + 2`, `1 ≤ bmax ≤ 2^{n1}`, `1 ≤ kmax`); hence if
  `2 kmax ≤ 2^{n2}` at most half of the `2^{n1+n2}` labels are marked.
* `colProg` and `growProg` have this form.

Source: the quantum-search notes, sect. 2, step 3 ("Pad C to the smallest power of two P ≥ 2C, leaving dummies unmarked"); this is what
makes the fixed schedule's hypothesis `2t ≤ P` hold.

Proof plan.
1. Last instruction: `band acc v` with `v = band (bnot (ge0 (b - bmax))) (bnot (ge0 (k - kmax)))`; bit 0 of the output
   is `acc_0 ∧ ¬ge0(b - bmax)_0 ∧ ¬ge0(k - kmax)_0` (`evalProg_snoc`/`evalProg_append_getD`, `Interp.step`,
   `bvInterp`, `BitVec.getLsbD_and`, `BitVec.getLsbD_not`, bit 0 of `1` and `0`).
2. No overflow: registers 0 and 1 hold `inWord` values `< 2^{n1}`, `< 2^{n2}` (`BitVec.toNat`, `getLsbD_inWord`,
   `BitVec.toNat_lt`-style bound via `Nat.lt_pow_self` / testBit), the constant is `BitVec.ofInt p bmax` with
   `0 < bmax ≤ 2^{n1} ≤ 2^{p-2}`; then `(b - bmax).msb = decide (b < bmax)` (`BitVec.msb_eq_decide`,
   `BitVec.toInt_sub`-free route: `BitVec.toNat_sub`, `2^{p-1} ≤ (b - bmax) mod 2^p` iff `b < bmax`; `omega` on the
   explicit naturals).
3. Counting: `progPred x = true → (val of bits [0,n1)) < bmax ∧ (val of bits [n1, n1+n2)) < kmax`; the map
   `x ↦ (b, k)` is a bijection `(Fin (n1+n2) → Bool) ≃ Fin (2^{n1}) × Fin (2^{n2})` (binary expansion,
   `finFunctionFinEquiv`, `Fin.appendEquiv`-style split); so `markedCount ≤ bmax · kmax ≤ 2^{n1} · 2^{n2} / 2`
   (`Finset.card_le_card`, `Finset.card_product`).
4. Form of `colProg`/`growProg`: take `R` = the middle part of the definition; `|R| + 2` equals the start index `s5`
   (resp. `s2`) used in the definition (`List.length_append`, unfolding the `let`s; no length formula needed).
-/

namespace GwPaper.Qg

private theorem qgvalid_powGen (l0 l1 : List (ℕ × ℕ)) (acc s : ℕ) (h : acc < s) :
    (powGen l0 l1 acc s).2 < s + (powGen l0 l1 acc s).1.length := by
  induction l0 generalizing l1 acc s with
  | nil => simpa [powGen] using h
  | cons y0 ys0 ih =>
    cases l1 with
    | nil => simpa [powGen] using h
    | cons y1 ys1 =>
      have := ih ys1 (s + 10) (s + 11) (by omega)
      simp only [powGen, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem qgvalid_passGen (f m H : ℕ) (U0 U1 : List (ℕ × ℕ)) (cnt r0 g s : ℕ) (h : g < s) :
    (passGen f m H U0 U1 cnt r0 g s).2 < s + (passGen f m H U0 U1 cnt r0 g s).1.length := by
  induction cnt generalizing r0 g s with
  | zero => simpa [passGen] using h
  | succ c ih =>
    rw [passGen]
    extract_lets rt s1 pd s2 F0 s3 F1 s4 pw s5 r
    have hpw : pw.2 < s4 + 1 + pw.1.length := qgvalid_powGen _ _ _ _ (by omega)
    have hr : r.2 < s5 + 1 + r.1.length := ih _ _ _ (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega


private theorem qgvalid_out (p : ℕ) (e : ℕ → Bool) (κ : CK → ℤ) (A : List (Instr CK)) (acc s : ℕ)
    (hs : A.length = s) (hacc : acc < s) (h2 : 2 ≤ s) (hp : 0 < p) :
    outBit p e κ (A ++ validGen 0 1 acc s) = true →
      (((evalProg (bvInterp p e κ) A).getD 0 0 - BitVec.ofInt p (κ .bmax)).msb = true ∧
       ((evalProg (bvInterp p e κ) A).getD 1 0 - BitVec.ofInt p (κ .kmax)).msb = true) := by
  subst hs
  intro h
  unfold outBit validGen at h
  have e1 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Instr CK),
      A ++ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] =
        ((((((((((A ++ [a0]) ++ [a1]) ++ [a2]) ++ [a3]) ++ [a4]) ++ [a5]) ++ [a6]) ++ [a7]) ++ [a8]) ++ [a9]) := by
    intros; simp
  rw [e1] at h
  simp only [evalProg_snoc] at h
  have hl := evalProg_length (bvInterp p e κ) A
  generalize evalProg (bvInterp p e κ) A = E at h hl ⊢
  generalize hI : bvInterp p e κ = I at h hl ⊢
  simp (disch := (simp only [List.length_append, List.length_singleton, hl]; omega)) only [Interp.step,
    List.getLastD_eq_getLast?, List.getLast?_append, List.getD_append, List.getD_append_right,
    List.length_append, List.length_singleton, hl, Option.getD_some, Option.some_or,
    List.getLast?_singleton] at h
  subst hI
  constructor <;> by_contra hc <;>
    simp [List.getD_eq_getElem?_getD] at hc <;>
    simp [bvInterp, hc, hp] at h

private theorem qgvalid_msb (p n : ℕ) (hp : n + 2 ≤ p) (a c : BitVec p) (ha : a.toNat < 2 ^ n)
    (hc1 : 1 ≤ c.toNat) (h : (a - c).msb = true) : a.toNat < c.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_iff, BitVec.toNat_sub] at h
  by_contra hge
  rw [not_lt] at hge
  have h1 : 2 ^ n ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ p = 4 * 2 ^ (p - 2) := by
    rw [show p = (p - 2) + 2 by omega, Nat.pow_add]; simp [Nat.mul_comm]
  have h3 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
    rw [show p - 1 = (p - 2) + 1 by omega, Nat.pow_add]; simp [Nat.mul_comm]
  have h4 : (2 ^ p - c.toNat + a.toNat) % 2 ^ p = a.toNat - c.toNat := by
    have : 2 ^ p - c.toNat + a.toNat = (a.toNat - c.toNat) + 2 ^ p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt]
    omega
  rw [h4] at h
  omega

private theorem qgvalid_inWord_lt (p : ℕ) (x : ℕ → Bool) (s w : ℕ) : (inWord p x s w).toNat < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have := getLsbD_inWord p x s w i
  have h2 : (inWord p x s w).getLsbD i = false := by
    rw [this]; simp; omega
  rw [← BitVec.testBit_toNat] at h2
  exact h2

private theorem qgvalid_ofInt_toNat (p : ℕ) (z : ℤ) (h1 : 1 ≤ z) (h2 : z < 2 ^ p) :
    (BitVec.ofInt p z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2)]


set_option maxHeartbeats 4000000 in
theorem valid_marked_le (p n1 n2 : ℕ) (hp1 : n1 + 2 ≤ p) (hp2 : n2 + 2 ≤ p) (κ : CK → ℤ)
    (hb : 1 ≤ κ .bmax ∧ κ .bmax ≤ 2 ^ n1) (hk : 1 ≤ κ .kmax ∧ 2 * κ .kmax ≤ 2 ^ n2)
    (R : List (Instr CK)) (acc : ℕ) (hacc : acc < R.length + 2) :
    2 * markedCount (progPred p (n1 + n2) κ
      ([.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2))) ≤ 2 ^ (n1 + n2) := by
  have hp0 : 0 < p := by omega
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hk1, hk2⟩ := hk
  have hAl : ([.inp 0 n1, .inp n1 n2] ++ R : List (Instr CK)).length = R.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hpn1 : 2 ^ n1 ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpn2 : 2 ^ n2 ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpp : 2 ^ (p - 2) < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb2' : κ .bmax ≤ ((2 ^ n1 : ℕ) : ℤ) := by exact_mod_cast hb2
  have hk2' : 2 * κ .kmax ≤ ((2 ^ n2 : ℕ) : ℤ) := by exact_mod_cast hk2
  have hpp' : ((2 ^ (p - 2) : ℕ) : ℤ) < ((2 ^ p : ℕ) : ℤ) := by exact_mod_cast hpp
  have hpn1' : ((2 ^ n1 : ℕ) : ℤ) ≤ ((2 ^ (p - 2) : ℕ) : ℤ) := by exact_mod_cast hpn1
  have hpn2' : ((2 ^ n2 : ℕ) : ℤ) ≤ ((2 ^ (p - 2) : ℕ) : ℤ) := by exact_mod_cast hpn2
  have hcb : (BitVec.ofInt p (κ .bmax)).toNat = (κ .bmax).toNat :=
    qgvalid_ofInt_toNat p _ hb1 (by push_cast at hpp' hpn1' ⊢; omega)
  have hck : (BitVec.ofInt p (κ .kmax)).toNat = (κ .kmax).toNat :=
    qgvalid_ofInt_toNat p _ hk1 (by push_cast at hpp' hpn2' ⊢; omega)
  set B := (κ .bmax).toNat with hB
  set K := (κ .kmax).toNat with hK
  have hB1 : 1 ≤ B := by omega
  have hB2 : B ≤ 2 ^ n1 := by omega
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 * K ≤ 2 ^ n2 := by omega
  let e : (Fin (n1 + n2) → Bool) → ℕ → Bool := fun x w => if h : w < n1 + n2 then x ⟨w, h⟩ else false
  let f : (Fin (n1 + n2) → Bool) → ℕ × ℕ := fun x =>
    ((inWord p (e x) 0 n1).toNat, (inWord p (e x) n1 n2).toNat)
  have key : ∀ x, progPred p (n1 + n2) κ
      ([.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2)) x = true →
      (f x).1 < B ∧ (f x).2 < K := by
    intro x hx
    have hx2 : outBit p (e x) κ (([.inp 0 n1, .inp n1 n2] ++ R) ++ validGen 0 1 acc (R.length + 2)) = true := hx
    have hx' := qgvalid_out p (e x) κ ([.inp 0 n1, .inp n1 n2] ++ R) acc (R.length + 2) hAl hacc
      (Nat.le_add_left 2 _) hp0 hx2
    have hE : ∀ k, k < 2 → (evalProg (bvInterp p (e x) κ) ([.inp 0 n1, .inp n1 n2] ++ R)).getD k (0 : BitVec p) =
        (evalProg (bvInterp p (e x) κ) [.inp 0 n1, .inp n1 n2]).getD k (0 : BitVec p) := by
      intro k hk
      exact evalProg_append_getD (bvInterp p (e x) κ) [.inp 0 n1, .inp n1 n2] R k (by simpa using hk) 0
    rw [hE 0 (by norm_num), hE 1 (by norm_num)] at hx'
    have h0 : (evalProg (bvInterp p (e x) κ) [.inp 0 n1, .inp n1 n2]).getD 0 (0 : BitVec p) = inWord p (e x) 0 n1 := by
      simp [evalProg, Interp.step, bvInterp]
    have h1 : (evalProg (bvInterp p (e x) κ) [.inp 0 n1, .inp n1 n2]).getD 1 (0 : BitVec p) = inWord p (e x) n1 n2 := by
      simp [evalProg, Interp.step, bvInterp]
    rw [h0, h1] at hx'
    constructor
    · have := qgvalid_msb p n1 (by omega) _ _ (qgvalid_inWord_lt p (e x) 0 n1) (by omega) hx'.1
      simp only [f]; omega
    · have := qgvalid_msb p n2 (by omega) _ _ (qgvalid_inWord_lt p (e x) n1 n2) (by omega) hx'.2
      simp only [f]; omega
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun x => progPred p (n1 + n2) κ
      ([.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2)) x = true)) := by
    intro x _ y _ hxy
    simp only [f, Prod.mk.injEq] at hxy
    have hb' := BitVec.eq_of_toNat_eq hxy.1
    have hk' := BitVec.eq_of_toNat_eq hxy.2
    funext i
    by_cases hi : i.val < n1
    · have := congrArg (fun v => BitVec.getLsbD v i.val) hb'
      simp only [getLsbD_inWord] at this
      have hp' : i.val < p := by omega
      simpa [e, hi, hp'] using this
    · have hi2 : i.val - n1 < n2 := by omega
      have := congrArg (fun v => BitVec.getLsbD v (i.val - n1)) hk'
      simp only [getLsbD_inWord] at this
      have hp' : i.val - n1 < p := by omega
      have hi3 : n1 + (i.val - n1) = i.val := by omega
      simpa [e, hi2, hp', hi3, i.isLt] using this
  have hcard : markedCount (progPred p (n1 + n2) κ
      ([.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2))) ≤ B * K := by
    unfold markedCount
    calc _ ≤ (Finset.range B ×ˢ Finset.range K).card := by
          apply Finset.card_le_card_of_injOn f _ hinj
          intro x hx
          have := key x (by simpa using hx)
          simpa using this
      _ = B * K := by simp
  rw [pow_add]
  calc 2 * _ ≤ 2 * (B * K) := Nat.mul_le_mul_left _ hcard
    _ = B * (2 * K) := by ring
    _ ≤ 2 ^ n1 * 2 ^ n2 := Nat.mul_le_mul hB2 hK2

theorem colProg_form (n1 n2 N m d f : ℕ) :
    ∃ R acc, acc < R.length + 2 ∧
      colProg n1 n2 N m d f = [.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2) := by
  unfold colProg
  extract_lets P0 sm s1 pd s2 F0 s3 F1 s4 pw s5
  have hpw : pw.2 < s4 + 1 + pw.1.length := qgvalid_powGen _ _ _ _ (by omega)
  have hP0 : P0.length = 2 := rfl
  have hs : (sm.1 ++ pd.1 ++ F0.1 ++ F1.1 ++ [Instr.cnst CK.zero] ++ pw.1).length + 2 = s5 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨sm.1 ++ pd.1 ++ F0.1 ++ F1.1 ++ [Instr.cnst CK.zero] ++ pw.1, pw.2, by omega, ?_⟩
  rw [hs]
  simp [P0, List.append_assoc]

theorem growProg_form (n1 n2 H Bs Rr m d f : ℕ) :
    ∃ R acc, acc < R.length + 2 ∧
      growProg n1 n2 H Bs Rr m d f = [.inp 0 n1, .inp n1 n2] ++ R ++ validGen 0 1 acc (R.length + 2) := by
  unfold growProg
  extract_lets P0 bl s1 ps s2
  have hps : ps.2 < s1 + 1 + ps.1.length := qgvalid_passGen _ _ _ _ _ _ _ _ _ (by omega)
  have hs : (bl.1 ++ [Instr.cnst CK.zero] ++ ps.1).length + 2 = s2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨bl.1 ++ [Instr.cnst CK.zero] ++ ps.1, ps.2, by omega, ?_⟩
  rw [hs]
  simp [P0, List.append_assoc]

end GwPaper.Qg

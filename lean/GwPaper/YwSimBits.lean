-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwSimCirc

/-!
# Yw: the simulation circuit computes the semantic simulation map (package)

For a digital test `A` (format `b`, `A.N = (b+1) 2n`) the test `A.pre (simCirc ..)` on Boolean data `x` accepts
with probability `simAvg .. (accR A ∘ dBits) x`: the uniform random bits of the circuit are the uniform
`(K_j, U_j)` of the semantic map, and the circuit outputs the bits of the truncated records.

Proof plan. `yw_pre_acc` (YwCircSubst) with `yw_simCirc_wf`, `yw_simCirc_outs_length` (`hN`: equality).
Reindex the random strings: the map `ω ↦ (j ↦ (K_j, U_j))`, `K_j = bitsVal (finSeq ω) (e (B + r)) B`,
`U_j = bitsVal (finSeq ω) (e (B+r) + B) r` (`e = bIdx j`), is a bijection
`(Fin (2n (B + r)) → Bool) ≃ (CIdx m → Fin (2^B) × Fin (2^r))` (blocks: `finProdFinEquiv`, binary digits:
`finFunctionFinEquiv` composed with the bit reversal `p ↦ B - 1 - p`; or prove injectivity and compare
cardinalities `2^(2n(B+r)) = (2^B 2^r)^(2n)`, `Fintype.bijective_iff_injective_and_card`), so
`Fintype.sum_equiv` turns the average over `ω` into the average in `simAvg`. Pointwise: for `i < (b+1) 2n` the
circuit output `i = dIdx b e p` (`Nat.div_add_mod`) equals `dBits (trunc ∘ simOne ..) i` by `yw_simCirc_out`:
the sign part is `simOne` (`bBits x e = x (bDec m e _)`), the magnitude bits are
`Nat.testBit (K / 2^(B-b)) (b - p) = Nat.testBit K (B - p)` (`Nat.testBit_div_two_pow`) `= `the `(p-1)`-th
leading bit of `K` (`yw_bitsVal_testBit`: `Nat.testBit (bitsVal x base B) (B - 1 - q) = x (base + q)` for
`q < B`, prove here). `accR A` only reads data indices `< A.N` (by definition of `joinIn`), so `funext` on
those suffices (`accR` congruence: prove a small lemma `accR A z = accR A z'` if `z i = z' i` for `i < A.N`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma ywsb_bitsVal_succ (x : ℕ → Bool) (base r : ℕ) :
    bitsVal x base (r + 1) = 2 * bitsVal x base r + (if x (base + r) then 1 else 0) := by
  unfold bitsVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.1 hp
    have h : r - p = (r - 1 - p) + 1 := by omega
    by_cases hx : x (base + p) <;> simp [hx, h, pow_succ, mul_comm]
  · simp

theorem yw_bitsVal_testBit (x : ℕ → Bool) (base B q : ℕ) (hq : q < B) :
    Nat.testBit (bitsVal x base B) (B - 1 - q) = x (base + q) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [ywsb_bitsVal_succ]
    rcases Nat.lt_or_ge q B with h | h
    · have e1 : B + 1 - 1 - q = (B - 1 - q) + 1 := by omega
      rw [e1, Nat.testBit_succ, ← ih h]
      congr 1
      split_ifs <;> omega
    · have hq' : q = B := by omega
      subst hq'
      have e1 : q + 1 - 1 - q = 0 := by omega
      rw [e1, Nat.testBit_zero]
      by_cases hx : x (base + q) <;> simp [hx]

theorem yw_accR_congr (A : RCirc) (z z' : ℕ → Bool) (h : ∀ i < A.N, z i = z' i) : accR A z = accR A z' := by
  have : ∀ ω : ℕ → Bool, joinIn A.N z ω = joinIn A.N z' ω := by
    intro ω
    funext i
    unfold joinIn
    by_cases hi : i < A.N
    · simp [hi, h i hi]
    · simp [hi]
  unfold accR
  simp only [this]

private lemma ywsb_bitsVal_join (N : ℕ) (z ω : ℕ → Bool) (base r : ℕ) :
    bitsVal (joinIn N z ω) (N + base) r = bitsVal ω base r := by
  unfold bitsVal
  apply Finset.sum_congr rfl
  intro p _
  have : joinIn N z ω (N + base + p) = ω (base + p) := by
    unfold joinIn
    have h1 : ¬ (N + base + p < N) := by omega
    have h2 : N + base + p - N = base + p := by omega
    rw [if_neg h1, h2]
  rw [this]

/-- The random-bit reindexing of the simulation. -/
private def ywsbOmega (m B r : ℕ) (ω : Fin (2 * m ^ 3 * (B + r)) → Bool) (j : CIdx m) :
    Fin (2 ^ B) × Fin (2 ^ r) :=
  (⟨bitsVal (finSeq ω) (bIdx j * (B + r)) B, yw_bitsVal_lt _ _ _⟩,
   ⟨bitsVal (finSeq ω) (bIdx j * (B + r) + B) r, yw_bitsVal_lt _ _ _⟩)

private lemma ywsb_bIdx_bDec (m e : ℕ) (h : e < 2 * m ^ 3) : bIdx (bDec m e h) = e := by
  unfold bIdx bDec
  simp only []
  omega

private lemma ywsb_inj (m B r : ℕ) : Function.Injective (ywsbOmega m B r) := by
  intro ω ω' h
  funext ⟨i, hi⟩
  have hBr : 0 < B + r := by
    rcases Nat.eq_zero_or_pos (B + r) with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  have he : i / (B + r) < 2 * m ^ 3 := by
    rw [Nat.div_lt_iff_lt_mul hBr]; linarith
  set e := i / (B + r) with hedef
  set s := i % (B + r) with hsdef
  have hs : s < B + r := Nat.mod_lt _ hBr
  have hi' : i = e * (B + r) + s := by
    rw [hedef, hsdef]; exact (Nat.div_add_mod' i (B + r)).symm
  have hj := congrFun h (bDec m e he)
  unfold ywsbOmega at hj
  have hK := congrArg (fun p => p.1.val) hj
  have hU := congrArg (fun p => p.2.val) hj
  simp only [ywsb_bIdx_bDec] at hK hU
  have hfs : ∀ (ω : Fin (2 * m ^ 3 * (B + r)) → Bool), finSeq ω i = ω ⟨i, hi⟩ := by
    intro ω; simp [finSeq, hi]
  rw [← hfs ω, ← hfs ω']
  by_cases hsB : s < B
  · have h1 := yw_bitsVal_testBit (finSeq ω) (e * (B + r)) B s hsB
    have h2 := yw_bitsVal_testBit (finSeq ω') (e * (B + r)) B s hsB
    rw [hK] at h1
    rw [hi']
    exact h1.symm.trans h2
  · have hq : s - B < r := by omega
    have h1 := yw_bitsVal_testBit (finSeq ω) (e * (B + r) + B) r (s - B) hq
    have h2 := yw_bitsVal_testBit (finSeq ω') (e * (B + r) + B) r (s - B) hq
    rw [hU] at h1
    rw [hi']
    have e3 : e * (B + r) + B + (s - B) = e * (B + r) + s := by omega
    rw [e3] at h1 h2
    rw [← h1, h2]

private lemma ywsb_bij (m B r : ℕ) : Function.Bijective (ywsbOmega m B r) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨ywsb_inj m B r, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, CIdx]
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

private lemma ywsb_out (m b B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (hb : b ≤ B) (x : CIdx m → Bool)
    (ω : Fin (2 * m ^ 3 * (B + r)) → Bool) (i : ℕ) (hi : i < (b + 1) * (2 * m ^ 3)) :
    (simCirc m b B t r tau).out (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) i =
      dBits (fun j => truncRec B b (simOne B t r tau (x j) (ywsbOmega m B r ω j))) i := by
  set X := joinIn (2 * m ^ 3) (bBits x) (finSeq ω) with hX
  have he : i / (b + 1) < 2 * m ^ 3 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).2 (by rwa [mul_comm] at hi)
  set e := i / (b + 1) with hedef
  set p := i % (b + 1) with hpdef
  have hp : p ≤ b := by have := Nat.mod_lt i (by omega : 0 < b + 1); omega
  have hid : i = dIdx b e p := by
    unfold dIdx; rw [hedef, hpdef]; exact (Nat.div_add_mod i (b + 1)).symm
  rw [hid, yw_simCirc_out m b B t r tau ht hb X e p he hp]
  have hK : bitsVal X ((2 * m ^ 3) + e * (B + r)) B = bitsVal (finSeq ω) (e * (B + r)) B :=
    ywsb_bitsVal_join (2 * m ^ 3) _ _ _ _
  have hU : bitsVal X ((2 * m ^ 3) + e * (B + r) + B) r = bitsVal (finSeq ω) (e * (B + r) + B) r := by
    rw [add_assoc]; exact ywsb_bitsVal_join (2 * m ^ 3) _ _ _ _
  have hXe : X e = x (bDec m e he) := by
    simp only [hX, joinIn, if_pos he, bBits, dif_pos he]
  have hOK : (ywsbOmega m B r ω (bDec m e he)).1.val = bitsVal (finSeq ω) (e * (B + r)) B := by
    simp only [ywsbOmega, ywsb_bIdx_bDec]
  have hOU : (ywsbOmega m B r ω (bDec m e he)).2.val = bitsVal (finSeq ω) (e * (B + r) + B) r := by
    simp only [ywsbOmega, ywsb_bIdx_bDec]
  rw [hK, hU]
  have hdb : dBits (fun j => truncRec B b (simOne B t r tau (x j) (ywsbOmega m B r ω j))) (dIdx b e p) =
      (if p = 0 then (truncRec B b (simOne B t r tau (x (bDec m e he)) (ywsbOmega m B r ω (bDec m e he)))).1
       else Nat.testBit (truncRec B b (simOne B t r tau (x (bDec m e he)) (ywsbOmega m B r ω (bDec m e he)))).2.val (b - p)) := by
    rw [← hid]
    unfold dBits
    rw [dif_pos hi]
  rw [hdb]
  by_cases hp0 : p = 0
  · simp only [hp0, if_true, truncRec, simOne, hOK, hOU, hXe]
  · simp only [hp0, if_false, truncRec, simOne]
    have hKlt := (ywsbOmega m B r ω (bDec m e he)).1.isLt
    have hdiv : (ywsbOmega m B r ω (bDec m e he)).1.val / 2 ^ (B - b) < 2 ^ b := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : b + (B - b) = B := by omega
      rw [this]; exact hKlt
    rw [min_eq_left (by omega), Nat.testBit_div_two_pow, hOK]
    have e1 : b - p + (B - b) = B - 1 - (p - 1) := by omega
    rw [e1, yw_bitsVal_testBit _ _ _ _ (by omega)]
    have e2 : (2 * m ^ 3) + e * (B + r) + (p - 1) = (2 * m ^ 3) + (e * (B + r) + (p - 1)) := by omega
    rw [e2]
    simp only [hX, joinIn]
    have : ¬ ((2 * m ^ 3) + (e * (B + r) + (p - 1)) < (2 * m ^ 3)) := by omega
    rw [if_neg this]
    simp

theorem yw_sim_acc (m b B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (hb : b ≤ B) (hm : 1 ≤ m) (A : RCirc)
    (hA : A.N = (b + 1) * (2 * m ^ 3)) (x : CIdx m → Bool) :
    accR (A.pre (simCirc m b B t r tau) (2 * m ^ 3) (2 * m ^ 3 * (B + r))) (bBits x) =
      simAvg m b B t r tau (fun d => accR A (dBits d)) x := by
  rw [yw_pre_acc A (simCirc m b B t r tau) (2 * m ^ 3) (2 * m ^ 3 * (B + r))
    (yw_simCirc_wf m b B t r tau hb ht hm) (by rw [yw_simCirc_outs_length, hA]) (bBits x)]
  unfold simAvg
  have hden : (2 : ℝ) ^ (2 * m ^ 3 * (B + r)) = ((2 : ℝ) ^ B * 2 ^ r) ^ (2 * m ^ 3) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  rw [hden]
  congr 1
  have h1 : ∀ ω : Fin (2 * m ^ 3 * (B + r)) → Bool,
      accR A (fun i => (simCirc m b B t r tau).out (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) i) =
      accR A (dBits (fun j => truncRec B b (simOne B t r tau (x j) (ywsbOmega m B r ω j)))) := by
    intro ω
    apply yw_accR_congr
    intro i hi
    rw [hA] at hi
    exact ywsb_out m b B t r tau ht hb x ω i hi
  simp only [h1]
  exact Fintype.sum_bijective (ywsbOmega m B r) (ywsb_bij m B r) _ _ (fun ω => rfl)

end GwPaper.Yw

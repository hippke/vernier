-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwRotCirc
import GwPaper.YwSimBits

/-!
# Yw: the rotation circuit computes the semantic rotation map (package)

For a sign test `A` (`A.N = 2n`), the test `A.pre (rotCirc ..)` on Boolean data `x` accepts with probability
`rotAvg .. (accR A ∘ bBits) x`.

Proof plan. As `yw_sim_acc` (YwSimBits): `yw_pre_acc` with `yw_rotCirc_wf`, `yw_rotCirc_outs_length`; bijection
`(Fin (n (3r + 2)) → Bool) ≃ (Fin n → RotRand r)` (blocks of `3 r + 2` bits: three `r`-bit numbers read by
`bitsVal`, then two bits; `Fintype.card` comparison `2^(n(3r+2)) = (2^r 2^r 2^r 4)^n`); pointwise
`yw_rotCirc_out` with `bitsVal % 2^r = bitsVal` (`yw_bitsVal_lt`), `bBits` of `rotVec` by `bDec`/`bIdx`
arithmetic (`Nat.div_add_mod`), `yw_accR_congr`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- Blocks of random bits as rotation randomness. -/
private noncomputable def ywrb_phi (m r : ℕ) (ω : Fin (m ^ 3 * (3 * r + 2)) → Bool) : Fin (m ^ 3) → RotRand r :=
  fun l => (⟨bitsVal (finSeq ω) (l * (3 * r + 2)) r, yw_bitsVal_lt _ _ _⟩,
    ⟨bitsVal (finSeq ω) (l * (3 * r + 2) + r) r, yw_bitsVal_lt _ _ _⟩,
    ⟨bitsVal (finSeq ω) (l * (3 * r + 2) + 2 * r) r, yw_bitsVal_lt _ _ _⟩,
    finSeq ω (l * (3 * r + 2) + 3 * r), finSeq ω (l * (3 * r + 2) + 3 * r + 1))

private theorem ywrb_bitsVal_eq (x y : ℕ → Bool) (base r : ℕ) (h : bitsVal x base r = bitsVal y base r)
    (q : ℕ) (hq : q < r) : x (base + q) = y (base + q) := by
  rw [← yw_bitsVal_testBit x base r q hq, ← yw_bitsVal_testBit y base r q hq, h]

private theorem ywrb_phi_inj (m r : ℕ) : Function.Injective (ywrb_phi m r) := by
  intro ω ω' h
  funext i
  have hi := i.2
  have hpos : 0 < 3 * r + 2 := by omega
  have hl : i.1 / (3 * r + 2) < m ^ 3 := by
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (Nat.mul_comm _ _))
  have hp : i.1 % (3 * r + 2) < 3 * r + 2 := Nat.mod_lt _ hpos
  have key := congrFun h ⟨i.1 / (3 * r + 2), hl⟩
  simp only [ywrb_phi, Prod.mk.injEq, Fin.mk.injEq] at key
  obtain ⟨k0, k1, k2, k3, k4⟩ := key
  have hi' : i.1 = i.1 / (3 * r + 2) * (3 * r + 2) + i.1 % (3 * r + 2) := by
    have := Nat.div_add_mod i.1 (3 * r + 2); rw [mul_comm] at this; omega
  have e : ω i = finSeq ω i.1 := by simp [finSeq, hi]
  have e' : ω' i = finSeq ω' i.1 := by simp [finSeq, hi]
  rw [e, e']
  set l := i.1 / (3 * r + 2)
  set p := i.1 % (3 * r + 2)
  rw [hi']
  by_cases h1 : p < r
  · exact ywrb_bitsVal_eq _ _ _ _ k0 p h1
  by_cases h2 : p < 2 * r
  · have := ywrb_bitsVal_eq _ _ _ _ k1 (p - r) (by omega)
    rwa [show l * (3 * r + 2) + r + (p - r) = l * (3 * r + 2) + p by omega] at this
  by_cases h3 : p < 3 * r
  · have := ywrb_bitsVal_eq _ _ _ _ k2 (p - 2 * r) (by omega)
    rwa [show l * (3 * r + 2) + 2 * r + (p - 2 * r) = l * (3 * r + 2) + p by omega] at this
  by_cases h4 : p = 3 * r
  · rw [h4]; exact k3
  · have : p = 3 * r + 1 := by omega
    rw [this, ← add_assoc]; exact k4

private theorem ywrb_pow (R : Type) [CommSemiring R] (r : ℕ) :
    (2 : R) ^ (3 * r + 2) = 2 ^ r * 2 ^ r * 2 ^ r * 4 := by
  rw [pow_add, show 3 * r = r + r + r by ring, pow_add, pow_add]
  norm_num

private theorem ywrb_bBits {m : ℕ} (x : CIdx m → Bool) (q c : ℕ) (hq : q < m ^ 3) (hc : c < 2) :
    bBits x (2 * q + c) = x (⟨q, hq⟩, ⟨c, hc⟩) := by
  unfold bBits
  rw [dif_pos (by omega)]
  congr 1
  simp only [bDec, Prod.mk.injEq, Fin.mk.injEq]
  omega

private theorem ywrb_card (m r : ℕ) :
    Fintype.card (Fin (m ^ 3 * (3 * r + 2)) → Bool) = Fintype.card (Fin (m ^ 3) → RotRand r) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  rw [mul_comm (m ^ 3), pow_mul, ywrb_pow ℕ r]
  congr 1
  ring

private theorem ywrb_bitsVal_join (N : ℕ) (z w : ℕ → Bool) (a r : ℕ) :
    bitsVal (joinIn N z w) (N + a) r = bitsVal w a r := by
  unfold bitsVal
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [joinIn, show N + a + p = N + (a + p) by omega]

theorem yw_rot_acc (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (hm : 1 ≤ m) (A : RCirc) (hA : A.N = 2 * m ^ 3)
    (x : CIdx m → Bool) :
    accR (A.pre (rotCirc m δ ρ₀ r) (2 * m ^ 3) (m ^ 3 * (3 * r + 2))) (bBits x) =
      rotAvg m δ ρ₀ r (fun v => accR A (bBits v)) x := by
  rw [yw_pre_acc A _ _ _ (yw_rotCirc_wf m δ ρ₀ r hm) (by rw [yw_rotCirc_outs_length, hA])]
  unfold rotAvg
  have hden : (2 : ℝ) ^ (m ^ 3 * (3 * r + 2)) = ((2 : ℝ) ^ r * 2 ^ r * 2 ^ r * 4) ^ (m ^ 3) := by
    rw [mul_comm (m ^ 3), pow_mul, ywrb_pow ℝ r]
  rw [hden]
  congr 1
  have hb : Function.Bijective (ywrb_phi m r) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨ywrb_phi_inj m r, ywrb_card m r⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ hb) _ (fun ω' => accR A (bBits (rotVec m δ ρ₀ r x ω')))
    (fun ω => ?_)]
  refine yw_accR_congr A _ _ (fun i hi => ?_)
  rw [hA] at hi
  obtain ⟨q, c, hcl, rfl⟩ : ∃ q c, c < 2 ∧ i = 2 * q + c := ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  have hl : q < m ^ 3 := by omega
  have hout := yw_rotCirc_out m δ ρ₀ r (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) ⟨q, hl⟩ ⟨c, hcl⟩
  dsimp only at hout
  rw [hout]
  have hb0 : ∀ c' (hc' : c' < 2), joinIn (2 * m ^ 3) (bBits x) (finSeq ω) (2 * q + c') = x (⟨q, hl⟩, ⟨c', hc'⟩) := by
    intro c' hc'
    simp only [joinIn, if_pos (show 2 * q + c' < 2 * m ^ 3 by omega), ywrb_bBits x q c' hl hc']
  have hbr : ∀ k, joinIn (2 * m ^ 3) (bBits x) (finSeq ω) (2 * m ^ 3 + q * (3 * r + 2) + k) =
      finSeq ω (q * (3 * r + 2) + k) := by
    intro k
    simp only [joinIn]
    rw [if_neg (by omega), show 2 * m ^ 3 + q * (3 * r + 2) + k - 2 * m ^ 3 = q * (3 * r + 2) + k by omega]
  have hbv : ∀ a, bitsVal (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) (2 * m ^ 3 + q * (3 * r + 2) + a) r =
      bitsVal (finSeq ω) (q * (3 * r + 2) + a) r := by
    intro a
    rw [show 2 * m ^ 3 + q * (3 * r + 2) + a = 2 * m ^ 3 + (q * (3 * r + 2) + a) by omega, ywrb_bitsVal_join]
  have hbv0 : bitsVal (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) (2 * m ^ 3 + q * (3 * r + 2)) r =
      bitsVal (finSeq ω) (q * (3 * r + 2)) r := by
    have := hbv 0
    simpa using this
  have hb00 : joinIn (2 * m ^ 3) (bBits x) (finSeq ω) (2 * q) = x (⟨q, hl⟩, 0) := by
    simpa using hb0 0 (by norm_num)
  have hb01 : joinIn (2 * m ^ 3) (bBits x) (finSeq ω) (2 * q + 1) = x (⟨q, hl⟩, 1) := by
    simpa using hb0 1 (by norm_num)
  rw [ywrb_bBits _ q c hl hcl]
  simp only [rotVec, Equiv.ofBijective_apply, ywrb_phi, hb00, hb01, hbv0, hbv, hbr]
  simp only [Nat.mod_eq_of_lt (yw_bitsVal_lt (finSeq ω) _ r)]
  rw [show 2 * m ^ 3 + q * (3 * r + 2) + 3 * r + 1 = 2 * m ^ 3 + q * (3 * r + 2) + (3 * r + 1) by omega, hbr,
    ← add_assoc]

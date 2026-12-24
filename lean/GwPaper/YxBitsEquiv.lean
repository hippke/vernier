-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwSimBits

/-!
# Yx: bit strings as blocks of (index, fair bits) (package)

For `E` blocks of `q + K` bits: the map `ω ↦ (e ↦ (bitsVal of the first q bits of block e, the remaining K bits))` is a
bijection `(Fin (E (q+K)) → Bool) → (Fin E → Fin (2^q) × (Fin K → Bool))`, so sums over random bit strings become sums
over uniform indices and fair bits.

Proof plan. `Fintype.sum_bijective` with the map `Φ`. Bijective by `(Fintype.bijective_iff_injective_and_card Φ).2`:
cards `2^(E(q+K)) = (2^q · 2^K)^E` (`Fintype.card_fun`, `Fintype.card_prod`, `Fintype.card_fin`, `Fintype.card_bool`,
`pow_add`, `pow_mul`, `mul_comm`). Injective: if `Φ ω = Φ ω'` then for every `i < E (q+K)` write
`i = e (q+K) + p` (`e = i / (q+K)`, `p = i % (q+K)`, `Nat.div_add_mod`); if `p < q` the bit is
`Nat.testBit (bitsVal (finSeq ω) (e (q+K)) q) (q - 1 - p)` (`yw_bitsVal_testBit`), equal for `ω, ω'` (`congrArg` of
`Fin.val` on the first components); if `p ≥ q` it is the fair bit `p - q` (second components); then `finSeq ω i = ω ⟨i,_⟩`
(`finSeq`, `dif_pos`); `funext`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private def yxbPhi (E q K : ℕ) (ω : Fin (E * (q + K)) → Bool) : Fin E → Fin (2 ^ q) × (Fin K → Bool) :=
  fun e => (⟨bitsVal (finSeq ω) ((e : ℕ) * (q + K)) q, yw_bitsVal_lt _ _ _⟩,
          fun k => finSeq ω ((e : ℕ) * (q + K) + q + (k : ℕ)))

private lemma yxb_inj (E q K : ℕ) : Function.Injective (yxbPhi E q K) := by
  intro ω ω' h
  funext ⟨i, hi⟩
  have hBr : 0 < q + K := by
    rcases Nat.eq_zero_or_pos (q + K) with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  have he : i / (q + K) < E := by
    rw [Nat.div_lt_iff_lt_mul hBr]; linarith
  set e := i / (q + K) with hedef
  set s := i % (q + K) with hsdef
  have hs : s < q + K := Nat.mod_lt _ hBr
  have hi' : i = e * (q + K) + s := by
    rw [hedef, hsdef]; exact (Nat.div_add_mod' i (q + K)).symm
  have hj := congrFun h ⟨e, he⟩
  unfold yxbPhi at hj
  have hK := congrArg (fun p => p.1.val) hj
  have hU := congrFun (congrArg (fun p => p.2) hj)
  simp only [] at hK hU
  have hfs : ∀ (ω : Fin (E * (q + K)) → Bool), finSeq ω i = ω ⟨i, hi⟩ := by
    intro ω; simp [finSeq, hi]
  rw [← hfs ω, ← hfs ω']
  by_cases hsB : s < q
  · have h1 := yw_bitsVal_testBit (finSeq ω) (e * (q + K)) q s hsB
    have h2 := yw_bitsVal_testBit (finSeq ω') (e * (q + K)) q s hsB
    rw [hK] at h1
    rw [hi']
    exact h1.symm.trans h2
  · have hk : s - q < K := by omega
    have h3 := hU ⟨s - q, hk⟩
    simp only [] at h3
    have e3 : e * (q + K) + q + (s - q) = e * (q + K) + s := by omega
    rw [e3] at h3
    rw [hi']
    exact h3

private lemma yxb_bij (E q K : ℕ) : Function.Bijective (yxbPhi E q K) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨yxb_inj E q K, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

theorem yx_sum_blocks (E q K : ℕ) (F : (Fin E → Fin (2 ^ q) × (Fin K → Bool)) → ℝ) :
    ∑ ω : Fin (E * (q + K)) → Bool,
        F (fun e => (⟨bitsVal (finSeq ω) ((e : ℕ) * (q + K)) q, yw_bitsVal_lt _ _ _⟩,
          fun k => finSeq ω ((e : ℕ) * (q + K) + q + (k : ℕ)))) =
      ∑ w : Fin E → Fin (2 ^ q) × (Fin K → Bool), F w := by
  exact Fintype.sum_bijective (yxbPhi E q K) (yxb_bij E q K) _ _ (fun _ => rfl)

end GwPaper.Yw

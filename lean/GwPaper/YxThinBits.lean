-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxThinCirc
import GwPaper.YxBitsEquiv

/-!
# Yx: a test run on the thinning circuit = the test averaged over the thinning randomness (package)

For a test `Tst` on `K · 2n` data bits (copy-major layout `kBits`): running it on the outputs of `thinCirc` (with the
`2n (q + K)` random bits of the thinning) accepts the sign vector `x` with probability
`thinAvg m q K (accR Tst ∘ kBits) x`.

Proof plan. `yw_pre_acc` (`M = thinCirc`, WF from `yx_thinCirc_wf` with `N0 = 2n > 0` from `hm`; `Tst.N = K·2n =` outs
length by `yx_thinCirc_outs_length`). For fixed `ω`: the data seen by `Tst` is
`i ↦ thinCirc.out (joinIn 2n (bBits x) (finSeq ω)) i`; for `i < K·2n` write `i = k·2n + e` and use `yx_thinCirc_out`:
the index is `bitsVal (joinIn ..) (2n + e(q+K)) q = bitsVal (finSeq ω) (e (q+K)) q` (unfold `bitsVal`, `joinIn`,
indices `≥ 2n`; `Finset.sum_congr`), the sign is `bBits x e`, the fair bit is `finSeq ω (e(q+K) + q + k)`.
So by `yw_accR_congr` (agreement on `i < Tst.N`) the summand is `accR Tst (kBits (thinVec x (Φ ω ∘ bIdx')))` where
`Φ` is the block map of `yx_sum_blocks` (`E = 2n`) and coordinates `j : CIdx m` correspond to `e = bIdx j`
(`bBits x (bIdx j) = x j`; `bDec`/`bIdx` inverse: `Fintype.sum_equiv` with the equivalence
`Fin (2 m³) ≃ CIdx m`, `e ↦ bDec m e _`). `kBits` at `k·2n + e` unfolds to `bBits (v k) e` (`Nat.add_mul_div_right`,
`Nat.add_mul_mod_self_right`). Then `yx_sum_blocks` turns `∑_ω` into `∑_w`, and the normalisations agree:
`2^(2n(q+K)) = (2^q 2^K)^(2n)` (`pow_add`, `pow_mul`); `Finset.sum_div`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yxtb_bIdx_lt {m : ℕ} (j : CIdx m) : bIdx j < 2 * m ^ 3 := by
  unfold bIdx
  have h1 := j.1.2
  have h2 := j.2.2
  omega

private lemma yxtb_bIdx_bDec (m e : ℕ) (h : e < 2 * m ^ 3) : bIdx (bDec m e h) = e := by
  unfold bIdx bDec
  simp only []
  omega

private lemma yxtb_bDec_bIdx {m : ℕ} (j : CIdx m) (h : bIdx j < 2 * m ^ 3) : bDec m (bIdx j) h = j := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := j
  unfold bDec bIdx
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  constructor <;> omega

private def yxtbEquiv (m : ℕ) : CIdx m ≃ Fin (2 * m ^ 3) where
  toFun j := ⟨bIdx j, yxtb_bIdx_lt j⟩
  invFun e := bDec m e.1 e.2
  left_inv j := yxtb_bDec_bIdx j _
  right_inv e := by
    apply Fin.ext
    exact yxtb_bIdx_bDec m e.1 e.2

private lemma yxtb_kBits (m K : ℕ) (v : Fin K → CIdx m → Bool) (k e : ℕ) (hk : k < K) (he : e < 2 * m ^ 3) :
    kBits v (k * (2 * m ^ 3) + e) = v ⟨k, hk⟩ (bDec m e he) := by
  have hN : 0 < 2 * m ^ 3 := by omega
  have hi : k * (2 * m ^ 3) + e < K * (2 * m ^ 3) := by nlinarith
  have hd : (k * (2 * m ^ 3) + e) / (2 * m ^ 3) = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt he]; simp
  have hm : (k * (2 * m ^ 3) + e) % (2 * m ^ 3) = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  unfold kBits
  rw [dif_pos hi]
  simp only [hd, hm]
  unfold bBits
  rw [dif_pos he]

private lemma yxtb_bitsVal_join (N : ℕ) (z w : ℕ → Bool) (a r : ℕ) :
    bitsVal (joinIn N z w) (N + a) r = bitsVal w a r := by
  unfold bitsVal
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [joinIn, show N + a + p = N + (a + p) by omega]

theorem yx_thin_acc (m q K : ℕ) (hm : 1 ≤ m) (hK : K ≤ 2 ^ q) (Tst : RCirc) (hT : Tst.N = K * (2 * m ^ 3))
    (x : CIdx m → Bool) :
    accR (Tst.pre (thinCirc q K (2 * m ^ 3)) (2 * m ^ 3) (2 * m ^ 3 * (q + K))) (bBits x) =
      thinAvg m q K (fun v => accR Tst (kBits v)) x := by
  have hN0 : 0 < 2 * m ^ 3 := by positivity
  rw [yw_pre_acc Tst (thinCirc q K (2 * m ^ 3)) (2 * m ^ 3) (2 * m ^ 3 * (q + K))
    (by simpa [mul_comm] using yx_thinCirc_wf q K (2 * m ^ 3) hN0)
    (by rw [yx_thinCirc_outs_length, hT]) (bBits x)]
  unfold thinAvg
  have hden : (2 : ℝ) ^ (2 * m ^ 3 * (q + K)) = ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  rw [hden]
  congr 1
  -- the block map
  let Φ : (Fin (2 * m ^ 3 * (q + K)) → Bool) → (Fin (2 * m ^ 3) → Fin (2 ^ q) × (Fin K → Bool)) :=
    fun ω e => (⟨bitsVal (finSeq ω) ((e : ℕ) * (q + K)) q, yw_bitsVal_lt _ _ _⟩,
          fun k => finSeq ω ((e : ℕ) * (q + K) + q + (k : ℕ)))
  have h1 : ∀ ω : Fin (2 * m ^ 3 * (q + K)) → Bool,
      accR Tst (fun i => (thinCirc q K (2 * m ^ 3)).out (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) i) =
      accR Tst (kBits (thinVec x (fun j => Φ ω (yxtbEquiv m j)))) := by
    intro ω
    apply yw_accR_congr
    intro i hi
    rw [hT] at hi
    obtain ⟨k, e, hk, he, rfl⟩ : ∃ k e, k < K ∧ e < 2 * m ^ 3 ∧ i = k * (2 * m ^ 3) + e :=
      ⟨i / (2 * m ^ 3), i % (2 * m ^ 3), Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi), Nat.mod_lt _ hN0,
        (Nat.div_add_mod' i (2 * m ^ 3)).symm⟩
    rw [yx_thinCirc_out q K (2 * m ^ 3) hK _ k e hk he, yxtb_kBits m K _ k e hk he]
    have hX : joinIn (2 * m ^ 3) (bBits x) (finSeq ω) e = x (bDec m e he) := by
      simp only [joinIn, if_pos he, bBits, dif_pos he]
    have hbv : bitsVal (joinIn (2 * m ^ 3) (bBits x) (finSeq ω)) (2 * m ^ 3 + e * (q + K)) q =
        bitsVal (finSeq ω) (e * (q + K)) q := by
      have := yxtb_bitsVal_join (2 * m ^ 3) (bBits x) (finSeq ω) (e * (q + K)) q
      exact this
    have hF : joinIn (2 * m ^ 3) (bBits x) (finSeq ω) (2 * m ^ 3 + e * (q + K) + q + k) =
        finSeq ω (e * (q + K) + q + k) := by
      simp only [joinIn]
      rw [if_neg (by omega), show 2 * m ^ 3 + e * (q + K) + q + k - 2 * m ^ 3 = e * (q + K) + q + k by omega]
    rw [hbv, hF, hX]
    simp only [thinVec, Φ, yxtbEquiv, Equiv.coe_fn_mk, yxtb_bIdx_bDec]
  simp only [h1]
  have h2 := yx_sum_blocks (2 * m ^ 3) q K (fun w => accR Tst (kBits (thinVec x (fun j => w (yxtbEquiv m j)))))
  refine h2.trans ?_
  exact Fintype.sum_equiv (Equiv.arrowCongr (yxtbEquiv m).symm
    (Equiv.refl (Fin (2 ^ q) × (Fin K → Bool)))) _ _ (fun w => rfl)

end GwPaper.Yw

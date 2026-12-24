-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxThinBits
import GwPaper.YxMultiAcc
import GwPaper.YxThrCirc
import GwPaper.YwRotBits
import GwPaper.YwRotCirc

/-!
# Yx: what the Boolean pipeline computes, and its size (package)

`yxPipe` (thinning into `K = S³ R` copies, rotated copies of `Bc`, threshold-OR) accepts the sign vector `x` with
probability `thinAvg (v ↦ combAcc thrOr (k ↦ rotAvg_{guessOff k} (accR Bc ∘ bBits) (v k))) x`; it has `2n` data bits
and at most `yxCost m q S R T r |Bc|` gates; the digital test `yxTest` has `(b+1) 2n` data bits and the same size.

Proof plan.
* `yx_pipe_acc`: `yx_thin_acc` (the multi-test has `N = K · 2n`: `multiTest`, `rfl`). For fixed thinned copies `v`:
  `yx_multi_acc` gives `combAcc (β ↦ thrCirc.out (bext β) 0) (k ↦ accR (rotCopy .. k) (i ↦ kBits v (k·2n + i)))`
  (the RCirc `⟨(rotCopy ..).C, 2n, n(3r+2) + Bc.R⟩` is `rotCopy ..` itself: `RCirc` eta, `rotCopy`, `RCirc.pre`).
  The combiner is `thrOr` (`yx_thrOr_circ`, `funext`). Copy data: `kBits v (k·2n + i) = bBits (v k) i` for `i < 2n`
  (`kBits`, `k·2n + i < K·2n`, `Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`, `Nat.mod_eq_of_lt`), so by
  `yw_accR_congr` (`(rotCopy ..).N = 2n`) the copy acceptance is `accR (rotCopy ..) (bBits (v k))`, which is
  `rotAvg m (guessOff S R k) 1 r (accR Bc ∘ bBits) (v k)` by `yw_rot_acc` (`hm`, `hB`).
* `yx_pipe_size`: `RCirc.pre` is `Circ.subst`, size `= |thinCirc| + |multiTest|` (`yw_subst_size`);
  `yx_thinCirc_size`, `yx_multiTest_size`, `yx_thrCirc_size`; each copy `|(rotCopy ..).C| = |rotCirc| + |Bc|`
  (`yw_subst_size`) `≤ n rotCost r + |Bc|` (`yw_rotCirc_size`); `Finset.sum_le_sum`, `Finset.sum_const`,
  `Finset.card_range`; unfold `yxCost`; `nlinarith`/`omega` on naturals.
* `yx_test_fields`: `yw_rewire_acc` (sizes and `N`); `dIdx b e 0 < (b+1) 2n` for `e < 2n` (`dIdx`, `nlinarith`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private theorem yxpa_core (m q S R T r : ℕ) (hm : 1 ≤ m) (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3)
    (v : Fin (S ^ 3 * R) → CIdx m → Bool) :
    accR (multiTest (fun k => (rotCopy m Bc S R r k).C) (thrCirc (S ^ 3) R T) (S ^ 3 * R) (2 * m ^ 3)
      (m ^ 3 * (3 * r + 2) + Bc.R)) (kBits v) =
      combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
        (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k)) := by
  rw [yx_multi_acc]
  have hF : (fun β : Fin (S ^ 3 * R) → Bool => (thrCirc (S ^ 3) R T).out (bext β) 0) = thrOr (S ^ 3) R T := by
    funext β
    exact yx_thrOr_circ (S ^ 3) R T β
  rw [hF]
  unfold combAcc
  have hk : ∀ k : Fin (S ^ 3 * R), accR (⟨(rotCopy m Bc S R r k).C, 2 * m ^ 3, m ^ 3 * (3 * r + 2) + Bc.R⟩ : RCirc)
      (fun i => kBits v ((k : ℕ) * (2 * m ^ 3) + i)) =
        rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k) := by
    intro k
    have e : (⟨(rotCopy m Bc S R r k).C, 2 * m ^ 3, m ^ 3 * (3 * r + 2) + Bc.R⟩ : RCirc) = rotCopy m Bc S R r k := rfl
    rw [e, ← yw_rot_acc m (guessOff S R k) 1 r hm Bc hB (v k)]
    apply yw_accR_congr
    intro i hi
    have hi' : i < 2 * m ^ 3 := hi
    have hN : 0 < 2 * m ^ 3 := by omega
    have hlt : (k : ℕ) * (2 * m ^ 3) + i < S ^ 3 * R * (2 * m ^ 3) := by
      have := k.2
      nlinarith
    unfold kBits
    rw [dif_pos hlt]
    have h1 : ((k : ℕ) * (2 * m ^ 3) + i) / (2 * m ^ 3) = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi']; simp
    have h2 : ((k : ℕ) * (2 * m ^ 3) + i) % (2 * m ^ 3) = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
    have h3 : (⟨((k : ℕ) * (2 * m ^ 3) + i) / (2 * m ^ 3), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _))⟩ : Fin (S ^ 3 * R)) = k := Fin.ext h1
    rw [h3, h2]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun k _ => ?_)
  beta_reduce
  rw [hk k]

theorem yx_pipe_acc (m q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3)
    (x : CIdx m → Bool) :
    accR (yxPipe m q S R T r Bc) (bBits x) =
      thinAvg m q (S ^ 3 * R) (fun v => combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
        (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k))) x := by
  unfold yxPipe
  rw [yx_thin_acc m q (S ^ 3 * R) hm hK _ rfl x]
  unfold thinAvg
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  exact yxpa_core m q S R T r hm Bc hB _

theorem yx_pipe_size (m q S R T r : ℕ) (Bc : RCirc) :
    (yxPipe m q S R T r Bc).N = 2 * m ^ 3 ∧ (yxPipe m q S R T r Bc).C.size ≤ yxCost m q S R T r Bc.C.size := by
  refine ⟨rfl, ?_⟩
  unfold yxPipe
  rw [(yw_pre_size _ _ _ _).1, yx_thinCirc_size, yx_multiTest_size, yx_thrCirc_size]
  have hq : ∀ k ∈ Finset.range (S ^ 3 * R), ((rotCopy m Bc S R r k).C).size ≤ m ^ 3 * rotCost r + Bc.C.size := by
    intro k _
    unfold rotCopy
    rw [(yw_pre_size _ _ _ _).1]
    have := yw_rotCirc_size m (guessOff S R k) 1 r
    omega
  have hs := Finset.sum_le_sum hq
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  unfold yxCost
  have e : S ^ 3 * R * (2 * m ^ 3) * (q + 4) = S ^ 3 * R * (2 * m ^ 3 * (q + 4)) := by ring
  nlinarith [hs]

theorem yx_test_fields (m b q S R T r : ℕ) (Bc : RCirc) :
    (yxTest m b q S R T r Bc).N = (b + 1) * (2 * m ^ 3) ∧
      (yxTest m b q S R T r Bc).C.size ≤ yxCost m q S R T r Bc.C.size := by
  have hπ : ∀ i < (yxPipe m q S R T r Bc).N, (fun e => dIdx b e 0) i < (b + 1) * (2 * m ^ 3) := by
    intro i hi
    have hi' : i < 2 * m ^ 3 := hi
    unfold dIdx
    have := Nat.mul_lt_mul_of_pos_left hi' (Nat.succ_pos b)
    omega
  obtain ⟨_, h2, h3, _⟩ := yw_rewire_acc (yxPipe m q S R T r Bc) (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3)) hπ (fun _ => false)
  exact ⟨h3, h2 ▸ (yx_pipe_size m q S R T r Bc).2⟩

end GwPaper.Yw

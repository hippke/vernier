-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxMultiCirc
import GwPaper.YxCombBasic

/-!
# Yx: acceptance of the combined test = combiner on independent copy decisions (package)

`accR (multiTest Q Fc K N0 R0) z = combAcc (Fc on bext) (k ↦ accR ⟨Q k, N0, R0⟩ (z (k N0 + ·)))`: the copies use
disjoint random blocks, so their decisions are independent with the copies' own acceptance probabilities.

Proof plan. Unfold `accR`: the input is `x = joinIn (K N0) z (finSeq ω)`, `ω : Fin (K R0) → Bool`; `x (K N0 + K R0) =
finSeq ω (K R0) = false` (`joinIn`, `finSeq`, `lt_irrefl`), so `yx_multiTest_out` applies. Copy input: for every `p`,
`x (mtIn K N0 R0 k p) = joinIn N0 (fun i => z (k N0 + i)) (finSeq (ω_k)) p` with
`ω_k j = ω (finProdFinEquiv (k, j))` (value `j + R0 k`): three cases of `mtIn` (`k N0 + i < K N0` for `k < K`,
`i < N0`: `Nat.mul_lt_mul`-type bound / `nlinarith`; random part `K N0 + k R0 + i - K N0 = k R0 + i < K R0`; beyond:
both `false`). Reindex `∑_ω` by the equivalence `(Fin (K R0) → Bool) ≃ (Fin K → Fin R0 → Bool)`
(`Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)` then `Equiv.curry`; `Fintype.sum_equiv`), and the combiner
input `fun i => if i < K then β_i else false` is `bext β` (`bext`, `dif`/`if` congruence). Then
`[Fc.out (bext β(ω)) 0] = combAcc F (k ↦ [β_k(ω_k)])` (`yx_combAcc_ind`), and `yx_combAcc_expect` with
`X = Fin R0 → Bool`, `Q_k = 1/2^{R0}` (`Finset.sum_const`, `Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_fin`),
`φ_k ω_k = [(Q k).out (joinIn N0 z_k (finSeq ω_k)) 0]`; the product of the uniform weights is `1/2^{K R0}`
(`Finset.prod_const`, `pow_mul`); `accR ⟨Q k, N0, R0⟩ z_k = ∑_{ω_k} [..]/2^{R0}` (`Finset.sum_div`, `div_eq_mul_inv`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

/-- Reindexing equivalence `(Fin K → Fin R0 → Bool) ≃ (Fin (K R0) → Bool)`. -/
private def yx_blkEquiv (K R0 : ℕ) : (Fin K → Fin R0 → Bool) ≃ (Fin (K * R0) → Bool) :=
  (Equiv.curry (Fin K) (Fin R0) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

private theorem yx_blkEquiv_apply (K R0 : ℕ) (w : Fin K → Fin R0 → Bool) (k : Fin K) (j : Fin R0) :
    yx_blkEquiv K R0 w (finProdFinEquiv (k, j)) = w k j := by
  simp [yx_blkEquiv]

private theorem yx_mtIn_eq (K N0 R0 : ℕ) (z : ℕ → Bool) (w : Fin K → Fin R0 → Bool) (k : Fin K) (p : ℕ) :
    joinIn (K * N0) z (finSeq (yx_blkEquiv K R0 w)) (mtIn K N0 R0 k p) =
      joinIn N0 (fun i => z ((k : ℕ) * N0 + i)) (finSeq (w k)) p := by
  have hk := k.2
  unfold mtIn joinIn
  by_cases h1 : p < N0
  · have : (k : ℕ) * N0 + p < K * N0 := by nlinarith
    simp [h1, this]
  · by_cases h2 : p < N0 + R0
    · have hlt : (k : ℕ) * R0 + (p - N0) < K * R0 := by nlinarith [Nat.sub_lt_left_of_lt_add (by omega : N0 ≤ p) h2]
      have hnl : ¬ (K * N0 + k * R0 + (p - N0) < K * N0) := by omega
      have hr : p - N0 < R0 := by omega
      simp only [h1, h2, if_false, if_true, hnl]
      have e1 : K * N0 + k * R0 + (p - N0) - K * N0 = k * R0 + (p - N0) := by omega
      rw [e1]
      unfold finSeq
      rw [dif_pos hlt, dif_pos hr]
      have := yx_blkEquiv_apply K R0 w k ⟨p - N0, hr⟩
      rw [← this]
      have hfin : (⟨(k : ℕ) * R0 + (p - N0), hlt⟩ : Fin (K * R0)) = finProdFinEquiv (k, ⟨p - N0, hr⟩) := by
        apply Fin.ext
        simp [finProdFinEquiv]
        ring
      rw [hfin]
    · have hnl : ¬ (K * N0 + K * R0 < K * N0) := by omega
      simp only [h1, h2, if_false, hnl]
      have e1 : K * N0 + K * R0 - K * N0 = K * R0 := by omega
      rw [e1]
      unfold finSeq
      have : ¬ (K * R0 < K * R0) := lt_irrefl _
      have h3 : ¬ (p - N0 < R0) := by omega
      simp [this, h3]

theorem yx_multi_acc (Q : ℕ → Circ) (Fc : Circ) (K N0 R0 : ℕ) (z : ℕ → Bool) :
    accR (multiTest Q Fc K N0 R0) z =
      combAcc (fun β : Fin K → Bool => Fc.out (bext β) 0)
        (fun k => accR ⟨Q k, N0, R0⟩ (fun i => z ((k : ℕ) * N0 + i))) := by
  set F : (Fin K → Bool) → Bool := fun β => Fc.out (bext β) 0 with hF
  set φ : Fin K → (Fin R0 → Bool) → ℝ := fun k x =>
    if (Q k).out (joinIn N0 (fun i => z ((k : ℕ) * N0 + i)) (finSeq x)) 0 then 1 else 0 with hφ
  -- pointwise identity
  have hpt : ∀ w : Fin K → Fin R0 → Bool,
      (if (multiTest Q Fc K N0 R0).C.out (joinIn (K * N0) z (finSeq (yx_blkEquiv K R0 w))) 0
        then (1 : ℝ) else 0) = combAcc F (fun k => φ k (w k)) := by
    intro w
    have hx : joinIn (K * N0) z (finSeq (yx_blkEquiv K R0 w)) (K * N0 + K * R0) = false := by
      unfold joinIn finSeq
      simp
    rw [yx_multiTest_out Q Fc K N0 R0 _ hx]
    have hβ : (fun i => if i < K then (Q i).out (fun p => joinIn (K * N0) z (finSeq (yx_blkEquiv K R0 w))
          (mtIn K N0 R0 i p)) 0 else false) =
        bext (fun k : Fin K => (Q k).out (joinIn N0 (fun i => z ((k : ℕ) * N0 + i)) (finSeq (w k))) 0) := by
      funext i
      unfold bext
      by_cases hi : i < K
      · simp only [hi, if_true, dif_pos]
        congr 1
        funext p
        exact yx_mtIn_eq K N0 R0 z w ⟨i, hi⟩ p
      · simp [hi]
    rw [hβ]
    have := yx_combAcc_ind F (fun k : Fin K => (Q k).out (joinIn N0 (fun i => z ((k : ℕ) * N0 + i)) (finSeq (w k))) 0)
    simp only [hF] at this
    rw [show (fun k => φ k (w k)) = fun k : Fin K => if (Q k).out (joinIn N0 (fun i => z ((k : ℕ) * N0 + i))
        (finSeq (w k))) 0 then (1 : ℝ) else 0 from rfl, this]
  have hQ : ∀ k : Fin K, ∑ _x : Fin R0 → Bool, (1 / (2 : ℝ) ^ R0) = 1 := by
    intro k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp
  have key := yx_combAcc_expect F (fun _k _x => 1 / (2 : ℝ) ^ R0) hQ φ
  have hprod : ∀ w : Fin K → Fin R0 → Bool, ∏ _k : Fin K, (1 / (2 : ℝ) ^ R0) = 1 / 2 ^ (K * R0) := by
    intro w
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, one_div, inv_pow, ← pow_mul, mul_comm R0 K]
  rw [Finset.sum_congr rfl (fun w _ => by rw [hprod w])] at key
  rw [← Finset.mul_sum] at key
  have hsum : ∀ k : Fin K, ∑ x : Fin R0 → Bool, 1 / (2 : ℝ) ^ R0 * φ k x =
      accR ⟨Q k, N0, R0⟩ (fun i => z ((k : ℕ) * N0 + i)) := by
    intro k
    unfold accR
    simp only [hφ]
    rw [← Finset.mul_sum, div_eq_mul_inv]
    ring
  simp only [hsum] at key
  rw [← key]
  have hL : accR (multiTest Q Fc K N0 R0) z =
      (∑ ω : Fin (K * R0) → Bool,
        if (multiTest Q Fc K N0 R0).C.out (joinIn (K * N0) z (finSeq ω)) 0 then (1 : ℝ) else 0) / 2 ^ (K * R0) := rfl
  rw [hL, ← (yx_blkEquiv K R0).sum_comp
    (fun ω : Fin (K * R0) → Bool =>
      if (multiTest Q Fc K N0 R0).C.out (joinIn (K * N0) z (finSeq ω)) 0 then (1 : ℝ) else 0)]
  simp only [hpt]
  rw [div_eq_mul_inv, mul_comm, one_div]

end GwPaper.Yw

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhLattice

/-!
# Ph: layer-cake lower bound for the sum of sup distances

Statement: for `M` distinct lattice points `u i` and any lattice point `x` and any `K`,
`(K + 1) * (M - (2K+1)³) ≤ ∑ i, supDistZ (u i) x` (natural numbers, truncated subtraction).

Source: serial (pointer-chasing) light-travel floor `t ≥ ∑ 2 R_i / c`, the physical-limits notes sect. 2.2 item 4.

Proof plan (~150 lines):
* Layer-cake: for `d : ℕ`, `d ≥ ∑_{k < K+1} [k < d]` (`Finset.sum_boole`, `Finset.card_range`/filter: the count of
  `k ∈ range (K+1)` with `k < d` is `min d (K+1) ≤ d`). Summing over `i` and swapping sums (`Finset.sum_comm`):
  `∑ i, d_i ≥ ∑_{k ∈ range (K+1)} #{i | k < d_i}`.
* For each `k ≤ K`: `#{i | d_i ≤ k} ≤ (2k+1)^3 ≤ (2K+1)^3` by `card_le_of_supDist_le_finset` on
  `s = univ.filter (fun i => d_i ≤ k)` (injective on `s` from `hu.injOn`), and `Nat.pow_le_pow_left`.
  Hence `#{i | k < d_i} = M - #{i | d_i ≤ k} ≥ M - (2K+1)^3` (`Finset.filter_card_add_filter_neg_card_eq_card`,
  `Finset.card_fin`, `Nat.sub_le_sub_left`).
* Sum of `K+1` terms each `≥ M - (2K+1)^3`: `Finset.card_nsmul_le_sum` / `Finset.sum_le_sum` with `Finset.sum_const`,
  `Finset.card_range`, `smul_eq_mul`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

theorem layer_sum_ge {M : ℕ} (u : Fin M → Z3) (hu : Function.Injective u) (x : Z3) (K : ℕ) :
    (K + 1) * (M - (2 * K + 1) ^ 3) ≤ ∑ i, supDistZ (u i) x := by
  classical
  have hlayer : ∀ k ∈ Finset.range (K + 1),
      M - (2 * K + 1) ^ 3 ≤ (Finset.univ.filter (fun i => k < supDistZ (u i) x)).card := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (Finset.univ.filter (fun i : Fin M => supDistZ (u i) x ≤ k)).card ≤ (2 * k + 1) ^ 3 :=
      card_le_of_supDist_le_finset _ u (hu.injOn) x k (fun i hi => (Finset.mem_filter.mp hi).2)
    have h2 : (2 * k + 1) ^ 3 ≤ (2 * K + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun i : Fin M => supDistZ (u i) x ≤ k)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at h3
    omega
  have hpt : ∀ i : Fin M, ∑ k ∈ Finset.range (K + 1), (if k < supDistZ (u i) x then 1 else 0)
      ≤ supDistZ (u i) x := by
    intro i
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    have : (Finset.range (K + 1)).filter (fun k => k < supDistZ (u i) x) ⊆
        Finset.range (supDistZ (u i) x) := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr hk.2
    simpa using Finset.card_le_card this
  calc (K + 1) * (M - (2 * K + 1) ^ 3)
      = ∑ k ∈ Finset.range (K + 1), (M - (2 * K + 1) ^ 3) := by
        simp [Finset.sum_const, Finset.card_range, mul_comm]
    _ ≤ ∑ k ∈ Finset.range (K + 1), (Finset.univ.filter (fun i => k < supDistZ (u i) x)).card :=
        Finset.sum_le_sum hlayer
    _ = ∑ k ∈ Finset.range (K + 1), ∑ i : Fin M, (if k < supDistZ (u i) x then 1 else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.card_filter]
    _ = ∑ i : Fin M, ∑ k ∈ Finset.range (K + 1), (if k < supDistZ (u i) x then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i, supDistZ (u i) x := Finset.sum_le_sum (fun i _ => hpt i)

end GwPaper.Ph

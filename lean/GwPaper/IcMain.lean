-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IcCapSum
import GwPaper.IcDetLoSum
import GwPaper.IcDetHiSum

/-!
# Ic (group Ik): the numeric leaves (kernel-checked fixed-point evaluation)

Interface of sub-part Ic (frozen; proofs in `GwPaper/Ic*.lean`, see the design notes of part Ic). Every statement is a plain
inequality between explicit real expressions (finite sums of `exp`, powers, factorials, `sqrt`, `chiSf`, `poisW`);
they are proved by `decide +kernel` on natural-number fixed-point arithmetic with soundness theorems
(pattern: `GwQ5/Sound.lean`, `GwQ5/Node.lean`, `GwQ5/Parts.lean`; the toolkit `GwPaper.Nv*` may be used in proofs).
Float values and margins.

1. `ic_capped_nodes`: the per-orientation capped bound at `D = 145.8` (`729/5`) averaged over `K` right-end
   orientation nodes is `< 0.9` (float: exact integral `0.899877`, so the margin is `1.2e-4`; the upper Riemann sum
   with `K` nodes exceeds the integral by about `0.31/K`, so `K ≥ 10000`; optimal cap points `t ≈ 122.3 … 123.1`;
   nodes with `λ ≥ 260` may use `min 1 … = 1` at a loss below `1e-7` each).
2. `ic_det_lo_*`: lower Riemann sums (left-end nodes) of the signal-cell detection probability with `GwQ1.Bnd`.
3. `ic_det_hi_*`: upper Riemann sums (right-end nodes) with the bound `Qtail ≤ 1 - cdfLo`.
(`D90(1%) ≥ 145.26` is already `GwQ5.hpow_kernel`.)

## Proofs
Each statement is an existential instance of a leaf of the Ic packages; the instances
are written below (no `sorry` in this file; it depends on the `sorry`s of the packages until they are proved):
* `ic_capped_nodes`: `obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8000 := ⟨_, rfl⟩` and
  `exact ⟨K, by omega, fun _ => 491 / 4, fun _ => 200, ic_capped_nodes_8000 K hK⟩` (`IcCapSum`). Do not write the
  literal `8000` into the strict goal (`⟨8000, …⟩`): the elaborator then unfolds the sum (the design notes of part Ic §8).
* `ic_det_lo_X`: `⟨K, 150, by norm_num, ic_det_lo_X_K⟩` (`IcDetLoSum`; `K = 8000` for D50, `4000` otherwise).
* `ic_det_hi_X`: as for `ic_capped_nodes`: `obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8000 := ⟨_, rfl⟩;
  exact ⟨K, 150, by omega, ic_det_hi_X_K K hK⟩` (`IcDetHiSum`; `K = 8000, 5000, 3000, 4000, 4000` for D50, D90, D95,
  D90a3, D90a1).
-/

open Real Finset

noncomputable section

-- The statements contain `Finset.range` with literal bounds (8000, 5000, …) under `<` on `ℝ`; the elaborator and the
-- linters then unfold the sum and hit the default recursion limit (checked 2026-12-23). The option does not change
-- any statement.
set_option maxRecDepth 100000

namespace GwPaper.Ik

/-- **Capped nodes at `D = 145.8`.** -/
theorem ic_capped_nodes : ∃ K : ℕ, 0 < K ∧ ∃ t : ℕ → ℝ, ∃ J : ℕ → ℕ,
    ∑ k ∈ range K, min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / K)) (t k) (J k)) <
      9 / 10 * K := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8000 := ⟨_, rfl⟩
  exact ⟨K, by omega, fun _ => 491 / 4, fun _ => 200, ic_capped_nodes_8000 K hK⟩

/-! ## Detection probabilities of the max test (depth conventions) -/

/-- `D50(1%) ≥ 226.85` at the threshold `121.5926` (`GwQ1.tThr`, size `≤ 1%`). -/
theorem ic_det_lo_D50 : ∃ K J : ℕ, 0 < K ∧
    (1 / 2 : ℝ) ≤ (∑ k ∈ range K, GwQ1.Bnd J (1215926 / 10000) (GwQ1.lamOf (22685 / 100) ((k : ℝ) / K))) / K := by
  exact ⟨8000, 150, by norm_num, ic_det_lo_D50_K⟩

/-- `D95(1%) ≥ 137.1` at the threshold `121.5926`. -/
theorem ic_det_lo_D95 : ∃ K J : ℕ, 0 < K ∧
    (19 / 20 : ℝ) ≤ (∑ k ∈ range K, GwQ1.Bnd J (1215926 / 10000) (GwQ1.lamOf (1371 / 10) ((k : ℝ) / K))) / K := by
  exact ⟨4000, 150, by norm_num, ic_det_lo_D95_K⟩

/-- `D90(0.1%) ≥ 142.5` at the threshold `126.2811` (size `≤ 0.1%`). -/
theorem ic_det_lo_D90a3 : ∃ K J : ℕ, 0 < K ∧
    (9 / 10 : ℝ) ≤ (∑ k ∈ range K, GwQ1.Bnd J (1262811 / 10000) (GwQ1.lamOf (1425 / 10) ((k : ℝ) / K))) / K := by
  exact ⟨4000, 150, by norm_num, ic_det_lo_D90a3_K⟩

/-- `D90(10%) ≥ 148.15` at the threshold `116.8140` (size `≤ 10%`). -/
theorem ic_det_lo_D90a1 : ∃ K J : ℕ, 0 < K ∧
    (9 / 10 : ℝ) ≤ (∑ k ∈ range K, GwQ1.Bnd J (1168140 / 10000) (GwQ1.lamOf (14815 / 100) ((k : ℝ) / K))) / K := by
  exact ⟨4000, 150, by norm_num, ic_det_lo_D90a1_K⟩

/-- `D50(1%) ≤ 227` at the threshold `121.5920` (size `> 1%`). -/
theorem ic_det_hi_D50 : ∃ K J : ℕ, 0 < K ∧
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf 227 (((k : ℝ) + 1) / K)) (121592 / 1000) J)) / K < (1 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8000 := ⟨_, rfl⟩
  exact ⟨K, 150, by omega, ic_det_hi_D50_K K hK⟩

/-- `D90(1%) ≤ 145.3` at the threshold `121.5920`. -/
theorem ic_det_hi_D90 : ∃ K J : ℕ, 0 < K ∧
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1453 / 10) (((k : ℝ) + 1) / K)) (121592 / 1000) J)) / K <
      (9 / 10 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 5000 := ⟨_, rfl⟩
  exact ⟨K, 150, by omega, ic_det_hi_D90_K K hK⟩

/-- `D95(1%) ≤ 137.2` at the threshold `121.5920`. -/
theorem ic_det_hi_D95 : ∃ K J : ℕ, 0 < K ∧
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1372 / 10) (((k : ℝ) + 1) / K)) (121592 / 1000) J)) / K <
      (19 / 20 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 3000 := ⟨_, rfl⟩
  exact ⟨K, 150, by omega, ic_det_hi_D95_K K hK⟩

/-- `D90(0.1%) ≤ 142.6` at the threshold `126.2809` (size `> 0.1%`). -/
theorem ic_det_hi_D90a3 : ∃ K J : ℕ, 0 < K ∧
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1426 / 10) (((k : ℝ) + 1) / K)) (1262809 / 10000) J)) / K <
      (9 / 10 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4000 := ⟨_, rfl⟩
  exact ⟨K, 150, by omega, ic_det_hi_D90a3_K K hK⟩

/-- `D90(10%) ≤ 148.25` at the threshold `116.8137` (size `> 10%`). -/
theorem ic_det_hi_D90a1 : ∃ K J : ℕ, 0 < K ∧
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (14825 / 100) (((k : ℝ) + 1) / K)) (1168137 / 10000) J)) / K <
      (9 / 10 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4000 := ⟨_, rfl⟩
  exact ⟨K, 150, by omega, ic_det_hi_D90a1_K K hK⟩

end GwPaper.Ik

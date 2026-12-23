-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# Block chi-square of the chirp (package `ProdChi2Chirp`)

* `χ²_B(y) ≤ e^{∑_{i ∈ B} yᵢ²} - 1` (`1 + t ≤ eᵗ`).
* Chirp: `μ(l,0)² + μ(l,1)² = h²/n` for every label and sample, so if every letter of `B` belongs to a sample in
  `S`, then `∑_{i ∈ B} μ_θ(i)² ≤ |S| h²/n` and `χ²_B(μ_θ) ≤ e^{h² |S| / n} - 1` (`n = m³`).
* `e^x - 1 ≤ 29/100` for `x ≤ 1/4` (so a block with `4 h² |S| ≤ n` contributes a factor `≤ √0.29 < 0.54`).
Source: ATTACK2.md Cor 1.2 and (i). The notes' "(1.3 · 1/4)^{1/2} ≤ 0.57" is slightly off
(`√0.325 = 0.5701`); the exact factor is `√(e^{1/4} - 1) = 0.533`.

Proof plan.
1. `blockChi2_le_exp`: `∏_{B} (1 + yᵢ²) ≤ ∏_{B} e^{yᵢ²} = e^{∑ yᵢ²}` (`Finset.prod_le_prod`,
   `Real.add_one_le_exp`, `Real.exp_sum`); as in `nullVar_lrFun_le` (LikelihoodRatio).
2. `chirp_sq_sum_le`: `B ⊆ univ.filter (·.1 ∈ S)`; terms are squares (`Finset.sum_le_sum_of_subset_of_nonneg`);
   the filter sum is `∑_{l ∈ S} ∑_{q : Fin 2}` (`Finset.sum_filter`, `Fintype.sum_prod_type`, `Finset.sum_comm`);
   per sample `(h/√(m³))² (cos² + sin²) = h²/m³` (`Real.sq_sqrt`, `Real.cos_sq_add_sin_sq`, `Fin.sum_univ_two`;
   compare `chirp_normSq` in ChirpOneSlot).
3. `chirp_blockChi2_le`: steps 1, 2 and `Real.exp_le_exp`.
4. `exp_sub_one_le`: `Real.exp_le_exp` to reduce to `x = 1/4`, then `Real.exp_bound` with `n = 3`
   (`1 + 1/4 + 1/32 + 1/384 · (4/3)` …) or `Real.exp_bound'`; `norm_num`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block chi-square bound: `∏ (1 + yᵢ²) ≤ ∏ e^{yᵢ²} = e^{∑ yᵢ²}` (`1 + t ≤ eᵗ`). -/
theorem blockChi2_le_exp (y : ι → ℝ) (B : Finset ι) :
    blockChi2 y B ≤ Real.exp (∑ i ∈ B, y i ^ 2) - 1 := by
  unfold blockChi2
  have h1 : ∏ i ∈ B, (1 + y i ^ 2) ≤ ∏ i ∈ B, Real.exp (y i ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => by linarith [Real.add_one_le_exp (y i ^ 2)])
  rw [← Real.exp_sum] at h1
  linarith

theorem chirp_sq_sum_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (B : Finset (CIdx m))
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) :
    ∑ i ∈ B, chirpMean m h θ i ^ 2 ≤ S.card * h ^ 2 / (m : ℝ) ^ 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hx : (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    rw [div_pow, Real.sq_sqrt hn.le]
  -- one time: the two quadrature coordinates carry `h²/n` together
  have pair : ∀ x : Fin (m ^ 3), ∑ q : Fin 2, chirpMean m h θ (x, q) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    intro x
    rw [Fin.sum_univ_two]
    have hc := Real.cos_sq_add_sin_sq (cphase m θ x)
    simp [chirpMean]
    linear_combination (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * hc + hx
  have hsub : B ⊆ univ.filter (fun i : CIdx m => i.1 ∈ S) := by
    intro i hi
    rw [mem_filter]
    exact ⟨mem_univ _, hBS i hi⟩
  calc ∑ i ∈ B, chirpMean m h θ i ^ 2
      ≤ ∑ i ∈ univ.filter (fun i : CIdx m => i.1 ∈ S), chirpMean m h θ i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
    _ = ∑ x : Fin (m ^ 3), ∑ q : Fin 2,
          (if x ∈ S then chirpMean m h θ (x, q) ^ 2 else 0) := by
        rw [sum_filter, Fintype.sum_prod_type]
    _ = ∑ x : Fin (m ^ 3), (if x ∈ S then h ^ 2 / (m : ℝ) ^ 3 else 0) := by
        refine sum_congr rfl (fun x _ => ?_)
        by_cases hx' : x ∈ S
        · simp only [hx', ite_true]
          exact pair x
        · simp [hx']
    _ = S.card * h ^ 2 / (m : ℝ) ^ 3 := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        ring

theorem chirp_blockChi2_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (B : Finset (CIdx m))
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) :
    blockChi2 (chirpMean m h θ) B ≤ Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1 := by
  have hs := chirp_sq_sum_le m hm h θ B S hBS
  have hc : (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 = h ^ 2 * S.card / (m : ℝ) ^ 3 := by ring
  have hexp : Real.exp (∑ i ∈ B, chirpMean m h θ i ^ 2) ≤ Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) := by
    apply Real.exp_le_exp.mpr
    rw [← hc]
    exact hs
  have h1 := blockChi2_le_exp (chirpMean m h θ) B
  linarith

/-- `e^x - 1 ≤ 29/100` for `x ≤ 1/4`: trivial for `x ≤ 0`, and for `0 < x ≤ 1/4` the
third-order Taylor bound gives `e^x ≤ 1 + x + x²/2 + 2x³/9 ≤ 1.285`. -/
theorem exp_sub_one_le {x : ℝ} (hx : x ≤ 1 / 4) : Real.exp x - 1 ≤ 29 / 100 := by
  rcases le_or_gt x 0 with h0 | h0
  · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0
    linarith
  · have hb := Real.exp_bound' h0.le (by linarith) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [hb, h0, hx]

end GwExponent.Algebra

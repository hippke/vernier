-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaGarble
import GwPaper.IaDecomp
import GwPaper.IaBins

/-!
# Ia (group Ik), package `IaRiemann`: upper Riemann sum over orientation bins with right-end nodes

(assembly of `ia_garble_core`, `ia_pop_decomp_core`, `ia_lintegral_Icc_le_bins`).

Paper Sect. 4.1 ("optimising τ per orientation"; the certificate evaluates finitely many orientations). `λ(D,·)`
is increasing on `[0,1]` (`GwQ1.lamOf_monotoneOn`), so on the bin `[k/K, (k+1)/K]` the noncentrality is at most
the right-end node `λ(D,(k+1)/K)`; by garbling (`ia_garble_core`) every test at `λ(D,c)` is matched by a test of the
same size at the node with the same power, which is `≤ b k` by hypothesis. Averaging over `c` (`ia_pop_decomp_core`)
and the generic bin bound (`ia_lintegral_Icc_le_bins`) give the population bound `(1/K) Σ_k b k`.

## Statements
* `ia_power_le_bin`: power at any `c` in bin `k` is `≤ b k`.
* `ia_b_nonneg`: `0 ≤ b k` (apply `hb` to the zero test; needs `0 ≤ α`).
* `ia_pop_le_nodes_core`: the interface `ia_pop_le_nodes` of `IaMain`.

## Proof plan
* `ia_power_le_bin`: `have hc0 : 0 ≤ c := le_trans (by positivity) hc.1` (`div_nonneg (Nat.cast_nonneg k)
  (Nat.cast_nonneg K)`); `have hle := ia_lamNN_mono D hc0 hc.2`;
  `obtain ⟨ψ', hψ', hs, hp⟩ := ia_garble_core hle hψ`; `rw [← hp]`; `exact hb k hk ψ' hψ' (hs ▸ hsize)`
  (or `by rw [hs]; exact hsize`).
* `ia_b_nonneg`: `have h := hb k hk (fun _ => 0) (TauCeti.IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩)
  (by simpa using hα0)`; `simpa using h` (`integral_zero`).
* `ia_pop_le_nodes_core`:
  ```
  have h2 := ia_lintegral_Icc_le_bins hK (fun c => ENNReal.ofReal (∫ x, ψ x ∂altLam n (lamNN D c))) b
    (fun k hk => ia_b_nonneg hα0 b hb hk)
    (fun k hk c hc => ENNReal.ofReal_le_ofReal (ia_power_le_bin hK b hb hk hc hψ hsize))
  rw [← ia_pop_decomp_core hn D hψ] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (Finset.sum_nonneg fun k hk =>
    ia_b_nonneg hα0 b hb (Finset.mem_range.1 hk)) (Nat.cast_nonneg K))).1 h2
  ```
  (`hD` is not needed: for `D ≤ 0` the statement is still true.)
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_power_le_bin {n : ℕ} {D : ℝ} {K : ℕ} (hK : 0 < K) {α : ℝ} (b : ℕ → ℝ)
    (hb : ∀ k < K, ∀ ψ : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
        ∫ x, ψ x ∂altLam n (lamNN D (((k : ℝ) + 1) / K)) ≤ b k)
    {k : ℕ} (hk : k < K) {c : ℝ} (hc : c ∈ Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂altLam n (lamNN D c) ≤ b k := by
  have hc0 : 0 ≤ c := le_trans (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg K)) hc.1
  have hle := ia_lamNN_mono D hc0 hc.2
  obtain ⟨ψ', hψ', hs, hp⟩ := ia_garble_core hle hψ
  rw [← hp]
  exact hb k hk ψ' hψ' (by rw [hs]; exact hsize)

theorem ia_b_nonneg {n : ℕ} {D : ℝ} {K : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (b : ℕ → ℝ)
    (hb : ∀ k < K, ∀ ψ : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
        ∫ x, ψ x ∂altLam n (lamNN D (((k : ℝ) + 1) / K)) ≤ b k)
    {k : ℕ} (hk : k < K) : 0 ≤ b k := by
  have h := hb k hk (fun _ => 0) (TauCeti.IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩)
    (by simpa using hα0)
  simpa using h

theorem ia_pop_le_nodes_core {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) {K : ℕ} (hK : 0 < K) {α : ℝ}
    (hα0 : 0 ≤ α) (b : ℕ → ℝ)
    (hb : ∀ k < K, ∀ ψ : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
        ∫ x, ψ x ∂altLam n (lamNN D (((k : ℝ) + 1) / K)) ≤ b k)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) ≤ (∑ k ∈ range K, b k) / K := by
  have h2 : ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (∫ x, ψ x ∂altLam n (lamNN D c)) ≤
      ENNReal.ofReal ((∑ k ∈ range K, b k) / K) :=
    ia_lintegral_Icc_le_bins hK (fun c => ENNReal.ofReal (∫ x, ψ x ∂altLam n (lamNN D c))) b
      (fun k hk => ia_b_nonneg hα0 b hb hk)
      (fun k hk c hc => ENNReal.ofReal_le_ofReal (ia_power_le_bin hK b hb hk hc hψ hsize))
  rw [← ia_pop_decomp_core hn D hψ] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (Finset.sum_nonneg fun k hk =>
    ia_b_nonneg hα0 b hb (Finset.mem_range.1 hk)) (Nat.cast_nonneg K))).1 h2

end GwPaper.Ik

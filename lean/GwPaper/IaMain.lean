-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GWCeiling.TruncatedSecondMoment
import GwPaper.IaSingle
import GwPaper.IaRiemann

/-!
# Ia (group Ik): orientation reduction and the single-orientation capped bound

Paper Sect. 4.1 (Eq. (capped), "optimising τ per orientation").

Interface of sub-part Ia (frozen; proofs in `GwPaper/Ia*.lean`, see the design notes of part Ia):
* `ia_single_capped`: in the single-orientation model `altLam n λ` every test of size `≤ α ≤ 1/2` has power
  `≤ min 1 (capBound n α λ t)` for every cap point `t` (instance of
  `GWCeiling.integral_test_indepCellMixture_le_truncated_cov` with `Q₀ = chi4`, `Λ = ncx2LR λ`, `w = capW λ t`).
* `ia_garble`: orientation monotonicity by Gaussian garbling (`GwQ6.garb_ncx2`, `GwQ6.garb_chi4`): for `λ' ≤ λ`
  every test at `λ'` is matched by a test at `λ` with the same size and the same power.
* `ia_pop_decomp`: the population power is the `c`-average of the single-orientation powers
  (`GwQ6.popMix_lintegral`, lintegral form, no integrability side condition).
* `ia_pop_le_nodes`: upper Riemann sum over `K` uniform orientation bins with right-end nodes `λ(D,(k+1)/K)`
  (`λ(D,·)` is increasing on `[0,1]`, so `ia_garble` moves each bin to its right end).
* `ia_pop_capped`: the combination: population power `≤ (1/K) Σ_k min 1 (capBound n α λ(D,(k+1)/K) (t k))`.

Proof plan (assembly filethe work is in the packages `IaBridge`, `IaCapW`, `IaSingle`,
`IaGarble`, `IaMixPlanted`, `IaMixBind`, `IaDecomp`, `IaBins`, `IaRiemann`; see the design notes of part Ia).
The following term proofs compiled against the sorry skeleton (test):
* `ia_single_capped`: `ia_single_capped_core hn lam t hα0 hα hψ hsize` (`IaSingle`).
* `ia_garble`: `ia_garble_core hle hψ` (`IaGarble`).
* `ia_pop_decomp`: `ia_pop_decomp_core hn D hψ` (`IaDecomp`).
* `ia_pop_le_nodes`: `ia_pop_le_nodes_core hn hD hK hα0 b hb hψ hsize` (`IaRiemann`).
* `ia_pop_capped`: `ia_pop_le_nodes` with `b k = min 1 (capBound …)` and `ia_single_capped`:
  `ia_pop_le_nodes_core hn hD hK hα0 _ (fun k _ ψ' hψ' hs => ia_single_capped_core hn _ (t k) hα0 hα hψ' hs) hψ hsize`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- **Single-orientation capped bound.** -/
theorem ia_single_capped {n : ℕ} (hn : 0 < n) (lam : ℝ≥0) (t : ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / 2) {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂altLam n lam ≤ min 1 (capBound n α lam t) := by
  exact ia_single_capped_core hn lam t hα0 hα hψ hsize

/-- **Orientation monotonicity (garbling).** -/
theorem ia_garble {n : ℕ} {lam lam' : ℝ≥0} (hle : lam' ≤ lam) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) :
    ∃ ψ' : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ' ∧
      ∫ x, ψ' x ∂GwQ2.nullLaw n GwQ2.chi4 = ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ∧
      ∫ x, ψ' x ∂altLam n lam = ∫ x, ψ x ∂altLam n lam' := by
  exact ia_garble_core hle hψ

/-- **Population power as the orientation average** (lintegral form). -/
theorem ia_pop_decomp {n : ℕ} (hn : 0 < n) (D : ℝ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) :
    ENNReal.ofReal (∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D)) =
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (∫ x, ψ x ∂altLam n (lamNN D c)) := by
  exact ia_pop_decomp_core hn D hψ

/-- **Upper Riemann sum over orientation bins.** If at every right-end node every test of size `≤ α` has
power `≤ b k`, then every test of size `≤ α` has population power `≤ (1/K) Σ_k b k`. -/
theorem ia_pop_le_nodes {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) {K : ℕ} (hK : 0 < K) {α : ℝ}
    (hα0 : 0 ≤ α) (b : ℕ → ℝ)
    (hb : ∀ k < K, ∀ ψ : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
        ∫ x, ψ x ∂altLam n (lamNN D (((k : ℝ) + 1) / K)) ≤ b k)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) ≤ (∑ k ∈ range K, b k) / K := by
  exact ia_pop_le_nodes_core hn hD hK hα0 b hb hψ hsize

/-- **Population capped bound with per-node cap points.** -/
theorem ia_pop_capped {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) {K : ℕ} (hK : 0 < K) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (t : ℕ → ℝ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) ≤
      (∑ k ∈ range K, min 1 (capBound n α (lamNN D (((k : ℝ) + 1) / K)) (t k))) / K := by
  exact ia_pop_le_nodes_core hn hD hK hα0 _ (fun k _ ψ' hψ' hs => ia_single_capped_core hn _ (t k) hα0 hα hψ' hs) hψ hsize

end GwPaper.Ik

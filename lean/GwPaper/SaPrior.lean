-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaPrior: the checkpoint prior is the isotropic prior with `λ = lamGW`

Statements:
* `sa_isoPrior_map_smul`: for `a ≥ 0`, the push-forward of `isoPrior d λ` by `m ↦ a • m` is
  `isoPrior d (a² λ)`.
* `sa_priorGW_map_Ack` (= SaMain `priorGW_map_Ack`): `(priorGW D c).map (Ack mb) = isoPrior 4 (lamGW mb D c)`.
Source: `GwQ7.isoPrior` (Oracle.lean: law of `(√λ / |g|) • g`, `g ~ gaussC d`),
`GWCeiling.Q12.depthPrior` (map by `D⁻¹ • ·`), `SgDefs` (`νGW`, `Ack`, `lamGW`).

## Proof plan
* `sa_isoPrior_map_smul`: `unfold GwQ7.isoPrior`;
  `rw [Measure.map_map (continuous_const_smul a).measurable (GwQ7.measurable_isoMap d lam)]`;
  `congr 1; funext g`; `simp only [Function.comp_apply, smul_smul]`; `congr 1`;
  `Real.sqrt_mul (sq_nonneg a) lam`, `Real.sqrt_sq ha`, `mul_div_assoc`.
* `sa_priorGW_map_Ack`: `unfold priorGW GWCeiling.Q12.depthPrior νGW`;
  `rw [Measure.map_map (sa_Ack_measurable-type fact: (continuous_const_smul _).measurable)
  (continuous_const_smul _).measurable]`; the composite `Ack mb ∘ (D⁻¹ • ·) = (√(ε mb) * D⁻¹) • ·`
  (`funext; simp [Ack, smul_smul]`); apply `sa_isoPrior_map_smul` with `a = √(ε mb) * D⁻¹ ≥ 0`
  (`positivity`); finally `(√(ε mb) D⁻¹)² g(c) = ε mb g(c) / D² = lamGW mb D c`
  (`mul_pow`, `Real.sq_sqrt (by positivity : 0 ≤ epsInst * mb)` with `epsInst > 0` from
  `unfold epsInst; norm_num`, `inv_pow`, `unfold lamGW; ring`). `hD` is not needed.
-/

noncomputable section

open MeasureTheory

namespace GwPaper.Sg

theorem sa_isoPrior_map_smul (d : ℕ) (lam a : ℝ) (ha : 0 ≤ a) :
    (GwQ7.isoPrior d lam).map (fun m => a • m) = GwQ7.isoPrior d (a ^ 2 * lam) := by
  unfold GwQ7.isoPrior
  rw [Measure.map_map (continuous_const_smul a).measurable (GwQ7.measurable_isoMap d lam)]
  congr 1
  funext g
  simp only [Function.comp_apply, smul_smul]
  congr 1
  rw [Real.sqrt_mul (sq_nonneg a) lam, Real.sqrt_sq ha, mul_div_assoc]

theorem sa_priorGW_map_Ack (mb : ℕ) {D : ℝ} (hD : 0 < D) (c : ℝ) :
    (priorGW D c).map (Ack mb) = GwQ7.isoPrior 4 (lamGW mb D c) := by
  unfold priorGW GWCeiling.Q12.depthPrior νGW
  rw [Measure.map_map (show Measurable (Ack mb) from (continuous_const_smul _).measurable)
    (continuous_const_smul _).measurable]
  have hfun : (Ack mb ∘ fun m => D⁻¹ • m) = fun m => (Real.sqrt (epsInst * mb) * D⁻¹) • m := by
    funext m
    simp [Ack, smul_smul]
  rw [hfun]
  have hpos : 0 ≤ Real.sqrt (epsInst * mb) * D⁻¹ := by positivity
  rw [sa_isoPrior_map_smul 4 (gOrient c) _ hpos]
  congr 1
  have hε : 0 ≤ epsInst * (mb : ℝ) := by unfold epsInst; positivity
  unfold lamGW
  rw [mul_pow, Real.sq_sqrt hε]
  ring

end GwPaper.Sg

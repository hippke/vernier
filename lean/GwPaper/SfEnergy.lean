-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sf package `SfEnergy`: the alternative is not degenerate (vacuity guards)

Part Sf. Used by `SfMain`.

The headline theorems bound the power of every algorithm by `90 %`; they would be empty if the
signal of the model were (nearly) zero. These guards show it is not:
* `sf_signal_energy_instant`: at every instant the network signal has energy `εInst |m|²`
  (the block rotation `rotMat φ` is orthogonal);
* `sf_signal_energy`: over the year, `∑_p signal² = εInst · nInst · |m|²`;
* `sf_full_lam_knee`: a single template observed over the whole year has noncentrality
  `lamGW nInst D c ≥ 116` at the ceiling depth `D = 142.37` for every inclination `c ∈ [0,1]`
  (exact: `εInst · nInst = 7 568 640`, `gOrient c ≥ 5/16`, `7 568 640 · (5/16) / 142.37² = 116.69`;
  mpmath check). So unlimited reads would detect one known template
  easily; the bound at `2.88e10` samples is a genuine read-count statement.

## Proof plan
* `sf_signal_energy_instant`: `unfold GwQ7.signal uGW`; `simp only [Fin.sum_univ_four]`;
  the 16 entries `rotMat φ a i` reduce by `simp [rotMat]` (the `match` on literals; if `simp`
  does not reduce, `show` each with `rfl`/`decide`); then with `s = sin φ`, `c = cos φ`,
  `q = √εInst`, `hq : q^2 = εInst` (`Real.sq_sqrt`, `epsInst ≥ 0` by `norm_num [epsInst]`) and
  `hsc : s^2 + c^2 = 1` (`Real.sin_sq_add_cos_sq`): `linear_combination` of
  `(q^2) * (m0^2+m1^2+m2^2+m3^2) * hsc` and `(…) * hq` (or `nlinarith`); a `ring_nf` first helps.
* `sf_signal_energy`: `Fintype.sum_prod_type` (sum over `Coord = Fin nInst × Fin 4`), rewrite each
  inner sum with `sf_signal_energy_instant`, `Finset.sum_const`, `Finset.card_univ`,
  `Fintype.card_fin`, `nsmul_eq_mul`; `ring`.
* `sf_full_lam_knee`: `have hg : 5/16 ≤ gOrient c` (unfold; `c^2 ≥ 0`, `(1+c^2)^2 ≥ 1`;
  `rw [le_div_iff₀]; nlinarith`); unfold `lamGW epsInst nInst rate TobsS`; `push_cast`;
  `rw [le_div_iff₀ (by norm_num)]`; `nlinarith [hg]` (the constant part is `norm_num`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_signal_energy_instant {S : ℕ} (θ : Tmpl S) (m : Fin 4 → ℝ) (j : Fin nInst) :
    ∑ a : Fin 4, GwQ7.signal (uGW θ) m (j, a) ^ 2 = epsInst * ∑ i, m i ^ 2 := by
  have h0 : (0 : ℝ) ≤ epsInst := by norm_num [epsInst]
  have hq : Real.sqrt epsInst ^ 2 = epsInst := Real.sq_sqrt h0
  have hsc : Real.sin (phase θ j) ^ 2 + Real.cos (phase θ j) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  unfold GwQ7.signal uGW
  simp only [Fin.sum_univ_four, rotMat]
  simp
  linear_combination (Real.sqrt epsInst ^ 2 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2)) * hsc + (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) * hq

theorem sf_signal_energy {S : ℕ} (θ : Tmpl S) (m : Fin 4 → ℝ) :
    ∑ p : Coord, GwQ7.signal (uGW θ) m p ^ 2 = epsInst * nInst * ∑ i, m i ^ 2 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun j _ => sf_signal_energy_instant θ m j)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sf_full_lam_knee {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (116 : ℝ) ≤ lamGW nInst (14237 / 100) c := by
  have hg : (5 / 16 : ℝ) ≤ gOrient c := by
    unfold gOrient
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]
  have hnum : epsInst * (nInst : ℝ) = 7568640 := by
    unfold epsInst nInst rate TobsS
    norm_num
  have key : lamGW nInst (14237 / 100) c = 7568640 * gOrient c / (14237 / 100) ^ 2 := by
    unfold lamGW
    rw [← hnum]
  rw [key, le_div_iff₀ (by norm_num)]
  nlinarith [hg]

end GwPaper.Sg

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmOrient

/-!
# PmRho: SNR model, `ρ²(L) = 0.24 g L/D²` and the critical span `L_*`

Source: paper Sect. 2.1 and Sect. 5.1. What is a definition and what is a consequence:
* DEFINITION (model input, not provable): `ρ² = (4/25) T_data g/D²` (`rho2`), with `T_data` the live data duration
  (two detectors at duty 0.75: `Tdata L = 2 · 0.75 · L`).
* CONSEQUENCES (proved here): `ρ²(L) = 0.24 g L/D²` (`rho2_Tdata`), `T_data(1 yr) = 1.5 yr` (`Tdata_eq`); the population mean
  over `c ~ U(0,1)` is `(4/25) T_data/D²` (`rho2_mean`, from `PmOrient.integral_gOrient`); `L_* = X D²/(0.24 g)` is the unique
  span with `ρ²(L_*) = X` (`rho2_Lstar`, `Lstar_unique`).

Proof plan: `unfold rho2 Tdata Lstar; field_simp; ring` (with `g ≠ 0`, `D ≠ 0`); `Lstar_unique`: `constructor`, solve the linear
equation in `L` (`field_simp` then `linarith`/`eq_div_iff`); `rho2_mean`: `rho2 Td (gOrient c) D = (4/25 * Td / D²) * gOrient c`
(`funext; unfold rho2; ring`), `intervalIntegral.integral_const_mul`, `integral_gOrient`.

Helper lemmas: `private` or prefix `pmRho_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem Tdata_eq (L : ℝ) : Tdata L = 1.5 * L := by
  unfold Tdata
  norm_num

theorem rho2_Tdata (L g D : ℝ) : rho2 (Tdata L) g D = 0.24 * g * L / D ^ 2 := by
  unfold rho2 Tdata
  ring

theorem rho2_mean (Td D : ℝ) : ∫ c in (0 : ℝ)..1, rho2 Td (gOrient c) D = 4 / 25 * Td / D ^ 2 := by
  have hf : (fun c : ℝ => rho2 Td (gOrient c) D) = fun c : ℝ => (4 / 25 * Td / D ^ 2) * gOrient c := by
    funext c
    unfold rho2
    ring
  rw [hf, intervalIntegral.integral_const_mul, integral_gOrient, mul_one]

theorem rho2_Lstar (X g D : ℝ) (hg : g ≠ 0) (hD : D ≠ 0) : rho2 (Tdata (Lstar X g D)) g D = X := by
  have h24 : (0.24 : ℝ) * g ≠ 0 := mul_ne_zero (by norm_num) hg
  rw [rho2_Tdata]
  unfold Lstar
  field_simp

theorem Lstar_unique (X g D L : ℝ) (hg : g ≠ 0) (hD : D ≠ 0) :
    rho2 (Tdata L) g D = X ↔ L = Lstar X g D := by
  have h24 : (0.24 : ℝ) * g ≠ 0 := mul_ne_zero (by norm_num) hg
  constructor
  · intro h
    rw [rho2_Tdata, div_eq_iff (pow_ne_zero 2 hD)] at h
    unfold Lstar
    rw [eq_div_iff h24]
    linear_combination h
  · intro h
    rw [h]
    exact rho2_Lstar X g D hg hD

end GwPaper.Pm

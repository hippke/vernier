-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs
import GwPaper.CdNorm

/-!
# CmBoxInt: `∫_{S ∩ box} ‖G‖^n ≤ vol(box) U^n` (package)

Plan. `setLIntegral_mono`-type bound by the constant `ofReal (U^n)` on `cmBox lo hi` (`‖cdG y‖₊^n ≤ ofReal(U^n)` from
`CmBoxSup`, `ENNReal.ofReal_pow`, `ENNReal.coe_le_ofReal`-style casts, as in `CdCore.cd_core_le`), then
`lintegral_const`/`setLIntegral_const` with `volume (S ∩ cmBox lo hi) ≤ volume (cmBox lo hi)` and
`cmBox lo hi = Set.Icc lo hi` (pi order on `Fin 3 → ℝ`), `Real.volume_Icc_pi` (`= ∏ ofReal (hi i - lo i)`),
`ENNReal.ofReal_prod_of_nonneg`, `ENNReal.ofReal_mul`. Use `lintegral_mono_set` (`S ∩ box ⊆ box`) first.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_box_lint (S : Set Θ) (lo hi : Θ) (U : ℝ) (n : ℕ) (hlo : ∀ i, lo i ≤ hi i) (hU : 0 ≤ U)
    (h : CmBoxSup lo hi U) :
    ∫⁻ y in S ∩ cmBox lo hi, cmF n y ≤ ENNReal.ofReal (cmBoxVol lo hi * U ^ n) := by
  have hbox : cmBox lo hi = Set.Icc lo hi := by
    ext y
    simp only [cmBox, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]
    constructor
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · intro h i; exact ⟨h.1 i, h.2 i⟩
  have hmeas : MeasurableSet (cmBox lo hi) := by rw [hbox]; exact measurableSet_Icc
  have hpt : ∀ y ∈ cmBox lo hi, cmF n y ≤ ENNReal.ofReal (U ^ n) := by
    intro y hy
    have e : (‖cdG y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖cdG y‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    unfold cmF
    rw [e, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h y hy) n)
  have hvol : volume (cmBox lo hi) = ENNReal.ofReal (cmBoxVol lo hi) := by
    rw [hbox, Real.volume_Icc_pi, cmBoxVol,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.2 (hlo i))]
  calc ∫⁻ y in S ∩ cmBox lo hi, cmF n y
      ≤ ∫⁻ y in cmBox lo hi, cmF n y := lintegral_mono_set Set.inter_subset_right
    _ ≤ ∫⁻ y in cmBox lo hi, ENNReal.ofReal (U ^ n) := setLIntegral_mono' hmeas hpt
    _ = ENNReal.ofReal (cmBoxVol lo hi * U ^ n) := by
        rw [setLIntegral_const, hvol, mul_comm]
        have : 0 ≤ cmBoxVol lo hi := Finset.prod_nonneg (fun i _ => sub_nonneg.2 (hlo i))
        rw [ENNReal.ofReal_mul this]

end GwPaper.Cr

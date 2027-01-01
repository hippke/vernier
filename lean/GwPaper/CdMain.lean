-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CdMu1
import GwPaper.CdHolder
import GwPaper.CdAssemble

/-!
# Cd: overlap moments of the template correlation (frozen interface)

Source: the U5 correlated-field notes, Lemma I3 and Sect. 4, the U6 overlap-integral notes, Sect. 1
(main lobe `cos ≤ T_{4k}`, Parseval slicing, sublevel/van der Corput Lemma S, far-field tails).
`μ_m ≤ μ̂_m` for `1 ≤ m ≤ 201`: Parseval (`m = 1`), Hölder (`2 ≤ m ≤ 9`), and `I_m ≤ IhatW m` in whitened
coordinates (`m ≥ 10`) with `μ_m ≤ I_m / vol_g(K)`.

Proof plan (part Cd; packages listed in the design notes of part Cd; statement unchanged):
* `m = 1`: `muHat 1 = mu1B` (`if m ≤ 1`), `cd_ovMom_one_le`.
* `2 ≤ m ≤ 9`: `muHat m = mu1B^{(10-m)/9} (IhatW 10/volgK)^{(m-1)/9}`; `cd_ovMom_holder`, then
  `Real.rpow_le_rpow` twice (bases `ovMom 1, ovMom 10 ≥ 0` by `cd_ovMom_nonneg`, exponents ≥ 0) with
  `cd_ovMom_one_le` and `cd_ovMom_le_big 10`, `mul_le_mul` (nonneg factors by `Real.rpow_nonneg`).
* `10 ≤ m ≤ 201`: `muHat m = IhatW m / volgK` (`if` branches false), `cd_ovMom_le_big`.
Case split: `Finset.mem_Icc`, `rcases` on `m = 1 ∨ 2 ≤ m ≤ 9 ∨ 10 ≤ m`, `simp [muHat, …]` with the branch facts.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cd_ovMom_le : ∀ m ∈ Finset.Icc 1 201, ovMom m ≤ muHat m := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · -- m = 1
    have hm1' : m = 1 := by omega
    subst hm1'
    have hmu : muHat 1 = mu1B := by
      unfold muHat
      rw [if_pos (le_refl 1)]
    rw [hmu]
    exact cd_ovMom_one_le
  rcases Nat.lt_or_ge m 10 with hm9 | hm10
  · -- 2 ≤ m ≤ 9: Hölder interpolation between m = 1 and m = 10
    have hm9' : m ≤ 9 := by omega
    have hmu : muHat m = mu1B ^ ((10 - (m : ℝ)) / 9) * (IhatW 10 / volgK) ^ (((m : ℝ) - 1) / 9) := by
      unfold muHat
      rw [if_neg (show ¬ (m ≤ 1) by omega), if_pos hm9]
    rw [hmu]
    have hH := cd_ovMom_holder m hm2 hm9'
    have hm9r : (m : ℝ) ≤ 9 := by exact_mod_cast hm9'
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have ha0 : 0 ≤ (10 - (m : ℝ)) / 9 := div_nonneg (by linarith) (by norm_num)
    have hb0 : 0 ≤ ((m : ℝ) - 1) / 9 := div_nonneg (by linarith) (by norm_num)
    have hO1 : 0 ≤ ovMom 1 := cd_ovMom_nonneg 1
    have hO10 : 0 ≤ ovMom 10 := cd_ovMom_nonneg 10
    have hm1mem : (10 : ℕ) ∈ Finset.Icc 10 201 := Finset.mem_Icc.mpr ⟨le_refl _, by norm_num⟩
    have hbig : ovMom 10 ≤ IhatW 10 / volgK := cd_ovMom_le_big 10 hm1mem
    have hA : ovMom 1 ^ ((10 - (m : ℝ)) / 9) ≤ mu1B ^ ((10 - (m : ℝ)) / 9) :=
      Real.rpow_le_rpow hO1 cd_ovMom_one_le ha0
    have hB : ovMom 10 ^ (((m : ℝ) - 1) / 9) ≤ (IhatW 10 / volgK) ^ (((m : ℝ) - 1) / 9) :=
      Real.rpow_le_rpow hO10 hbig hb0
    have hmu1 : 0 ≤ mu1B ^ ((10 - (m : ℝ)) / 9) := Real.rpow_nonneg (le_trans hO1 cd_ovMom_one_le) _
    have hB0 : 0 ≤ ovMom 10 ^ (((m : ℝ) - 1) / 9) := Real.rpow_nonneg hO10 _
    calc ovMom m ≤ ovMom 1 ^ ((10 - (m : ℝ)) / 9) * ovMom 10 ^ (((m : ℝ) - 1) / 9) := hH
      _ ≤ mu1B ^ ((10 - (m : ℝ)) / 9) * (IhatW 10 / volgK) ^ (((m : ℝ) - 1) / 9) :=
          mul_le_mul hA hB hB0 hmu1
  · -- 10 ≤ m ≤ 201: direct bound
    have hmu : muHat m = IhatW m / volgK := by
      unfold muHat
      rw [if_neg (show ¬ (m ≤ 1) by omega), if_neg (show ¬ (m < 10) by omega)]
    rw [hmu]
    exact cd_ovMom_le_big m (Finset.mem_Icc.mpr ⟨hm10, h2⟩)

end GwPaper.Cr

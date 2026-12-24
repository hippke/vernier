-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmSemiEntries
import GwPaper.PmCohDet

/-!
# PmSemiDet: Eq. (cm), `det G_semi = c(N)² det G_coh(L) / N⁶` for every `N ≥ 1`

Source: paper Sect. 2.2, Eq. (cm): `√det G_semi = c(N) √det G_coh(L) / N³`, `c(N)² = (5N²-4)(35N⁴-140N²+108)/(3N⁶)`.
Sympy: `det G_semi(NT, N) = π⁶ T¹² (5N²-4)(35N⁴-140N²+108)/40824000`.

Proof plan:
* `det_Gsemi_two_NT`: `rw [Gsemi_two T hT N hN, Matrix.det_fin_three, det_Gcoh_two (N*T) (by positivity)]`, `simp` the literal
  entries, `unfold cSq`, `field_simp`, `ring`.
* `det_Gsemi_two`: put `T = L / N` (`N * (L/N) = L`, `field_simp`) and use `det_Gsemi_two_NT`.
* `sqrt_det_Gsemi_two`: `rw [det_Gsemi_two]`; `Real.sqrt_div'`/`Real.sqrt_mul'` with `cSq N ≥ 0` (positivity of `cSq`: for
  `N ≥ 1`, `5N²-4 > 0` and `35N⁴-140N²+108 = 35(N²-2)² - 32 ≥ 3 > 0` for `N = 1` and `N ≥ 2`: prove by `nlinarith` after
  case split `N = 1 ∨ 2 ≤ N`), `√(N^6) = N^3` (`Real.sqrt_sq` on `(N^3)^2`), `unfold cN`.

Helper lemmas: `private` or prefix `pmSemiDet_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem det_Gsemi_two_NT (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    (Gsemi 2 0 (N * T) N).det = cSq N * (Gcoh 2 (N * T)).det / (N : ℝ) ^ 6 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNT : 0 < (N : ℝ) * T := mul_pos hNpos hT
  rw [Gsemi_two T hT N hN, Matrix.det_fin_three, det_Gcoh_two (N * T) hNT]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  simp
  unfold cSq
  field_simp
  ring

theorem det_Gsemi_two (L : ℝ) (hL : 0 < L) (N : ℕ) (hN : 1 ≤ N) :
    (Gsemi 2 0 L N).det = cSq N * (Gcoh 2 L).det / (N : ℝ) ^ 6 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have key := det_Gsemi_two_NT (L / N) (div_pos hL hNpos) N hN
  rw [show (N : ℝ) * (L / N) = L by field_simp] at key
  exact key

theorem pmSemiDet_cSq_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ cSq N := by
  unfold cSq
  apply div_nonneg _ (by positivity)
  apply mul_nonneg
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  · rcases Nat.lt_or_ge N 2 with h | h
    · have h1 : N = 1 := by omega
      subst h1
      norm_num
    · have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4)]

theorem sqrt_det_Gsemi_two (L : ℝ) (hL : 0 < L) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 0 L N).det) = cN N * √((Gcoh 2 L).det) / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcS : 0 ≤ cSq N := pmSemiDet_cSq_nonneg N hN
  have h6 : (N : ℝ) ^ 6 = ((N : ℝ) ^ 3) ^ 2 := by ring
  rw [det_Gsemi_two L hL N hN, Real.sqrt_div' _ (by positivity), Real.sqrt_mul hcS, h6,
    Real.sqrt_sq (by positivity)]
  unfold cN
  rfl

end GwPaper.Pm

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgRiemann
import GwPaper.IgKeep
import GwPaper.IgAvg

/-!
# Sub-part Ig, package IgMaxTest: the max test reaches population power `0.9` at `D = 145.40` (GwQ1 model)

`ig_maxTest_14540`: the max test over `N = 4.1177·10^22` independent `chi4` cells with threshold `tThr = 121.5926`
has size `≤ 0.01` and **global** population power `≥ 0.9` at `D = 145.40` (certified lower bound `0.900066`).
Compare `GwQ5.q1_certified_kernel` (same test, `D = 145.26`, power bounded below by signal-cell detection only).

## Proof plan
`refine ⟨GwQ1.q1_size, ?_⟩`. Let `A := (Σ_{k<20000} Bnd 110 tThr (lamOf igD (k/20000)))/20000`.
1. `h := ig_popPower_ge GwQ1.Ncells 110 20000 (by norm_num) (727/5) GwQ1.tThr_nonneg` (note `igD = 727/5`:
   `show` / `unfold igD` to match `ig_hpow`).
2. `hA : A ≤ 1`: each term `Bnd 110 tThr (lamOf …) ≤ 1` by `ig_Bnd_le_one 110 ⟨_, GwQ1.lamOf_nonneg _ _⟩ GwQ1.tThr_nonneg`
   (or `(GwQ1.Bnd_le_Qtail …).trans (ig_Qtail_le_one …)`), `Finset.sum_le_sum`, `sum_const`, `div_le_one`.
3. `9/10 ≤ 1 - igKeep Ncells tThr * (1 - A)`: from `ig_keep_le` (`igKeep ≤ igRUp`), `0 ≤ 1 - A` and `ig_hpow`
   (`igRUp * (1 - A) ≤ 1/10`): `nlinarith [mul_le_mul_of_nonneg_right ig_keep_le (sub_nonneg.2 hA)]`.
4. `exact (ENNReal.ofReal_le_ofReal step3).trans h`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- **The max test at `D = 145.40`, global rejection, hypothesis-free (GwQ1 model).** -/
theorem ig_maxTest_14540 :
    GwQ1.nullLaw GwQ1.Ncells (GwQ1.maxTest GwQ1.Ncells GwQ1.tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ GwQ1.popPower GwQ1.Ncells (727 / 5) (GwQ1.maxTest GwQ1.Ncells GwQ1.tThr) := by
  refine ⟨GwQ1.q1_size, ?_⟩
  have h := ig_popPower_ge GwQ1.Ncells 110 20000 (by norm_num) (727 / 5) GwQ1.tThr_nonneg
  have hH : igRUp * (1 - (∑ k ∈ Finset.range 20000, GwQ1.Bnd 110 GwQ1.tThr
      (GwQ1.lamOf (727 / 5) (k / (20000 : ℕ)))) / (20000 : ℕ)) ≤ 1 / 10 := ig_hpow
  have hK : igKeep GwQ1.Ncells GwQ1.tThr ≤ igRUp := ig_keep_le
  have hK0 : 0 ≤ igKeep GwQ1.Ncells GwQ1.tThr := ig_keep_nonneg _ GwQ1.tThr_nonneg
  have hsum : ∑ k ∈ Finset.range 20000, GwQ1.Bnd 110 GwQ1.tThr
      (GwQ1.lamOf (727 / 5) (k / (20000 : ℕ))) ≤ ∑ k ∈ Finset.range 20000, (1 : ℝ) :=
    Finset.sum_le_sum fun k _ => ig_Bnd_le_one 110 ⟨GwQ1.lamOf (727 / 5) (k / (20000 : ℕ)),
      GwQ1.lamOf_nonneg _ _⟩ GwQ1.tThr_nonneg
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hA : (∑ k ∈ Finset.range 20000, GwQ1.Bnd 110 GwQ1.tThr
      (GwQ1.lamOf (727 / 5) (k / (20000 : ℕ)))) / (20000 : ℕ) ≤ 1 :=
    (div_le_one (by norm_num)).2 hsum
  have hstep : (9 / 10 : ℝ) ≤ 1 - igKeep GwQ1.Ncells GwQ1.tThr *
      (1 - (∑ k ∈ Finset.range 20000, GwQ1.Bnd 110 GwQ1.tThr
        (GwQ1.lamOf (727 / 5) (k / (20000 : ℕ)))) / (20000 : ℕ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hK (sub_nonneg.2 hA)]
  exact (ENNReal.ofReal_le_ofReal hstep).trans h

end GwPaper.Ik

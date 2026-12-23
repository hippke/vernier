-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: conjugation of a sampled k-fold sum

Statement: `conj (yeDisc ε t A λ) = yeDisc (ygNeg ε) t (ygConjT A) λ`, `yeFrob (ygConjT A) = yeFrob A`,
`yeNet (ygNeg ε) = - yeNet ε`. Source:, plan item 1. Difficulty: easy.

Proof plan.
* `yg_phase_conj` (helper): `conj (yePhase λ y) = yePhase λ (-y)`: unfold `yePhase`; `← Complex.exp_conj`; `map_mul`,
  `Complex.conj_ofReal`, `Complex.conj_I`; `dot3 λ (-y) = - dot3 λ y` (`unfold dot3; simp [Prod.fst_neg, Prod.snd_neg]; ring`);
  `push_cast; ring_nf`.
* `yg_yeF_neg` (helper): `yeF (ygNeg ε) x = - yeF ε x`: unfold `yeF`, `ygNeg`; `yeSgn (!b) = - yeSgn b` (`cases b <;> simp [yeSgn]`);
  `neg_smul`, `Finset.sum_neg_distrib`.
* `yg_disc_conj`: unfold `yeDisc`; `map_sum`, `map_mul`, then the two helpers termwise (`Finset.sum_congr rfl`).
* `yg_frob_conj`: `Complex.norm_conj` termwise.
* `yg_net_neg`: unfold `yeNet`, `ygNeg`; termwise `cases ε i <;> simp`; `Finset.sum_neg_distrib`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Conjugation of a phase factor reverses the phase. -/
theorem yg_phase_conj (lam y : ℝ × ℝ × ℝ) : starRingEnd ℂ (yePhase lam y) = yePhase lam (-y) := by
  unfold yePhase
  rw [← Complex.exp_conj]
  congr 1
  have h : dot3 lam (-y) = -dot3 lam y := by
    unfold dot3
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  rw [h]
  simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- Negating the pattern negates the phase map. -/
theorem yg_yeF_neg {k : ℕ} (ε : Fin k → Bool) (x : Fin k → ℝ) : yeF (ygNeg ε) x = - yeF ε x := by
  unfold yeF
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : yeSgn (ygNeg ε i) = - yeSgn (ε i) := by
    by_cases hi : ε i <;> simp [ygNeg, yeSgn, hi]
  rw [h, neg_smul]

/-- The conjugate of a sampled sum is the sampled sum of the negated pattern with the conjugate tensor. -/
theorem yg_disc_conj {k n : ℕ} (ε : Fin k → Bool) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (lam : ℝ × ℝ × ℝ) :
    starRingEnd ℂ (yeDisc ε t A lam) = yeDisc (ygNeg ε) t (ygConjT A) lam := by
  unfold yeDisc
  simp only [ygConjT, map_sum, map_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [yg_phase_conj, yg_yeF_neg]

/-- Conjugation does not change the Frobenius norm. -/
theorem yg_frob_conj {k n : ℕ} (A : (Fin k → Fin n) → ℂ) : yeFrob (ygConjT A) = yeFrob A := by
  unfold yeFrob ygConjT
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Complex.norm_conj]

/-- The net sign of the negated pattern. -/
theorem yg_net_neg {k : ℕ} (ε : Fin k → Bool) : yeNet (ygNeg ε) = - yeNet ε := by
  unfold yeNet
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ε i <;> simp [ygNeg, hi]

end GwExponent.Algebra

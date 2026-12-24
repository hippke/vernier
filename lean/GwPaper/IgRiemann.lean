-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgPopExact

/-!
# Sub-part Ig, package IgRiemann: certified lower bound of the global power by a left Riemann sum

With `r = igKeep N t = (1-s)^(N-1) ∈ [0,1]`, the global power at orientation `c` is
`igGlob N t λ(D,c) = 1 - (1 - Q(t;λ)) r ≥ b(c) := 1 - (1 - Bnd J t λ(D,c)) r` (`GwQ1.Bnd_le_Qtail`), and `b` is
non-decreasing on `[0,1]` (`GwQ1.Bnd_monotoneOn`, `GwQ1.lamOf_monotoneOn`, `r ≥ 0`). `GwQ1.riemann_lower` gives
* `ig_popPower_ge`: `ofReal (1 - r (1 - (1/M) Σ_{k<M} Bnd J t λ(D, k/M))) ≤ popPower N D (maxTest N t)`.

## Proof plan
* `ig_glob_ge_bnd` (pointwise minorant): `unfold igGlob`; `have := GwQ1.Bnd_le_Qtail J ht (GwQ1.lamOf_nonneg D c)`,
  `have := ig_keep_nonneg N ht`; `nlinarith` (it is `(1 - Q) r ≤ (1 - Bnd) r`, i.e. `mul_le_mul_of_nonneg_right`).
* `ig_bnd_mono`: `intro a ha b hb hab`; `have h := GwQ1.Bnd_monotoneOn J ht (GwQ1.lamOf_nonneg D a)
  (GwQ1.lamOf_nonneg D b) (GwQ1.lamOf_monotoneOn D ha.1 hb.1 hab)` (as in `GwQ1.maxTest_achieves`); then
  `nlinarith [ig_keep_nonneg N ht]` (or `sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) hr) 1`).
* `ig_popPower_ge`: `rw [ig_popPower_maxTest_eq N D ht]`; `have key := GwQ1.riemann_lower
  (fun c => ENNReal.ofReal (igGlob N t (GwQ1.lamOf D c))) (fun c => 1 - igKeep N t * (1 - GwQ1.Bnd J t (GwQ1.lamOf D c)))
  (ig_bnd_mono N J D ht) (fun c _ => ENNReal.ofReal_le_ofReal (ig_glob_ge_bnd N J D c ht)) M hM`;
  `refine le_trans (le_of_eq ?_) key`; `congr 1`; the identity
  `(Σ_k (1 - r (1 - B_k)))/M = 1 - r (1 - (Σ_k B_k)/M)`: `rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
  Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]`, then `field_simp` closes it
  (`hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'`). This proof of `ig_popPower_ge` (given the two lemmas) was checked
  in a scratch file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_glob_ge_bnd (N J : ℕ) (D c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 - igKeep N t * (1 - GwQ1.Bnd J t (GwQ1.lamOf D c)) ≤ igGlob N t (GwQ1.lamOf D c) := by
  unfold igGlob
  have h1 := GwQ1.Bnd_le_Qtail J ht (GwQ1.lamOf_nonneg D c)
  have h2 := ig_keep_nonneg N ht
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem ig_bnd_mono (N J : ℕ) (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (fun c => 1 - igKeep N t * (1 - GwQ1.Bnd J t (GwQ1.lamOf D c))) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have h := GwQ1.Bnd_monotoneOn J ht (GwQ1.lamOf_nonneg D a) (GwQ1.lamOf_nonneg D b)
    (GwQ1.lamOf_monotoneOn D ha.1 hb.1 hab)
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left h (ig_keep_nonneg N ht)]

/-- **Certified lower bound of the global population power of the max test** (left Riemann sum over `M`
orientation nodes of the monotone minorant). -/
theorem ig_popPower_ge (N : ℕ) [NeZero N] (J M : ℕ) (hM : 0 < M) (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (1 - igKeep N t *
        (1 - (∑ k ∈ Finset.range M, GwQ1.Bnd J t (GwQ1.lamOf D (k / M))) / M)) ≤
      GwQ1.popPower N D (GwQ1.maxTest N t) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [ig_popPower_maxTest_eq N D ht]
  have key := GwQ1.riemann_lower
    (fun c => ENNReal.ofReal (igGlob N t (GwQ1.lamOf D c)))
    (fun c => 1 - igKeep N t * (1 - GwQ1.Bnd J t (GwQ1.lamOf D c)))
    (ig_bnd_mono N J D ht) (fun c _ => ENNReal.ofReal_le_ofReal (ig_glob_ge_bnd N J D c ht)) M hM
  refine le_trans (le_of_eq ?_) key
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

end GwPaper.Ik

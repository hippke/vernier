-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgEst
import GwExponent.Algebra.YgPerm
import GwExponent.Algebra.YgConj
import GwExponent.Algebra.YgProd

/-!
# Yg package: doubling (`|E|² = E (A ⊗ Ā)`) and permutation of the sampled estimates

Statements:
* `yg_net_double`: `yeNet (Fin.append ε (ygNeg ε)) = 0`.
* `yg_disc_double`: the estimate of order `k + k` for the pattern `(ε, ¬ε)` gives the estimate of order `k` for `ε`,
  with the same constants: `|yeDisc ε t A|² = yeDisc (ε, ¬ε) t (A ⊗ Ā)`, `yeFrob (A ⊗ Ā) = yeFrob A²`, and the exponents
  match: `(12/(2k))·2 = 12/k`, `(6/(2k))·2 = 6/k`. (SKELETON_REPORT_Ye sect. 1 item 1: `k = 1` from the pair bound,
  `k = 2` equal signs from the balanced fourth order.)
* `yg_disc_of_perm`: the estimate for `ε ∘ σ` gives the estimate for `ε`.
Source:, plan items 1 and 3. Difficulty: easy-medium (ENNReal exponents).

Proof plan.
* `yg_net_double`: `yg_net_append`, `yg_net_neg`, `add_neg_cancel`.
* `yg_disc_double`: `intro n t T B hreg A`; put `z λ := yeDisc ε t A λ`, `A₂ := ygTensor A (ygConjT A)`.
  (i) pointwise `yeDisc (Fin.append ε (ygNeg ε)) t A₂ λ = z λ * starRingEnd ℂ (z λ)` (`yg_disc_mul`, `yg_disc_conj`,
  read right to left); `Complex.mul_conj`, `Complex.normSq_eq_norm_sq`, so `‖yeDisc … A₂ λ‖ₑ = ‖z λ‖ₑ ^ 2`
  (`enorm_pow`/`Complex.enorm_eq …`, or `ENNReal.ofReal` of `‖z‖^2` with `ofReal_norm_eq_enorm`, `ENNReal.ofReal_pow`).
  (ii) `‖z λ‖ₑ ^ ((12:ℝ)/k) = (‖z λ‖ₑ ^ 2) ^ ((12:ℝ)/↑(k + k))`: `← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`,
  `push_cast; field_simp; ring` (`k ≠ 0` from `hk`). Rewrite the integrand with `lintegral_congr` (pointwise, no
  measurability needed) and apply `h n t T B hreg A₂`.
  (iii) `yeFrob A₂ = yeFrob A ^ 2` (`yg_frob_tensor`, `yg_frob_conj`, `sq`), `ENNReal.ofReal_pow (yeFrob_nonneg)`
  (`yeFrob A ≥ 0` by `Finset.sum_nonneg`), `← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`, `(2 : ℝ) * (6/(k+k)) = 6/k`.
* `yg_disc_of_perm`: `intro n t T B hreg A`; rewrite `yeDisc ε t A = yeDisc (ε ∘ σ) t (ygPermT σ A)` (`yg_disc_perm`,
  `funext`), apply `h n t T B hreg (ygPermT σ A)`, `yg_frob_perm`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The doubled pattern `(ε, ¬ε)` is balanced. -/
theorem yg_net_double {k : ℕ} (ε : Fin k → Bool) : yeNet (Fin.append ε (ygNeg ε)) = 0 := by
  rw [yg_net_append, yg_net_neg, add_neg_cancel]

/-- Doubling: the estimate of order `k + k` for `(ε, ¬ε)` implies the estimate of order `k` for `ε`. -/
theorem yg_disc_double {k : ℕ} (hk : 1 ≤ k) (ε : Fin k → Bool) {L C : ℝ} {a : ℕ}
    (h : ygDiscEst (k + k) (Fin.append ε (ygNeg ε)) L C a) : ygDiscEst k ε L C a := by
  intro n t T B hreg A
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  -- exponent identity: `x ^ (c / k) = (x ^ 2) ^ (c / (k + k))`
  have hexp : ∀ (x : ℝ≥0∞) (c : ℝ), x ^ (c / k) = (x ^ 2) ^ (c / ((k + k : ℕ) : ℝ)) := by
    intro x c
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
    ring
  -- pointwise: `|z|² = z · z̄` is the sampled sum of the doubled pattern
  have hpt : ∀ lam : ℝ × ℝ × ℝ, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) =
      ‖yeDisc (Fin.append ε (ygNeg ε)) t (ygTensor A (ygConjT A)) lam‖ₑ ^ ((12 : ℝ) / ((k + k : ℕ) : ℝ)) := by
    intro lam
    rw [← yg_disc_mul, ← yg_disc_conj, eNorm_mul, RCLike.eNorm_conj, hexp, sq]
  have hlhs : ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) =
      ∫⁻ lam in yeBox L, ‖yeDisc (Fin.append ε (ygNeg ε)) t (ygTensor A (ygConjT A)) lam‖ₑ ^
        ((12 : ℝ) / ((k + k : ℕ) : ℝ)) :=
    lintegral_congr fun lam => hpt lam
  have hF : 0 ≤ yeFrob A := Finset.sum_nonneg fun J _ => sq_nonneg _
  have hsq : ENNReal.ofReal (yeFrob (ygTensor A (ygConjT A))) = ENNReal.ofReal (yeFrob A) ^ 2 := by
    rw [yg_frob_tensor, yg_frob_conj, ENNReal.ofReal_mul hF, sq]
  rw [hlhs]
  refine (h n t T B hreg (ygTensor A (ygConjT A))).trans (le_of_eq ?_)
  rw [hsq, ← hexp]

/-- The sampled estimate is invariant under permutations of the pattern. -/
theorem yg_disc_of_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) {L C : ℝ} {a : ℕ}
    (h : ygDiscEst k (ε ∘ σ) L C a) : ygDiscEst k ε L C a := by
  intro n t T B hreg A
  have h' := h n t T B hreg (ygPermT σ A)
  rw [yg_frob_perm] at h'
  have hlhs : ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) =
      ∫⁻ lam in yeBox L, ‖yeDisc (ε ∘ σ) t (ygPermT σ A) lam‖ₑ ^ ((12 : ℝ) / k) :=
    lintegral_congr fun lam => by rw [yg_disc_perm σ ε t A lam]
  rw [hlhs]
  exact h'


end GwExponent.Algebra

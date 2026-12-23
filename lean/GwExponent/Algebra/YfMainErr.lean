-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfFubini
import GwExponent.Algebra.YfAmp
import GwExponent.Algebra.YfExpand

/-!
# Part Yf, package `YfMainErr`: `B^{k/2} E_ε f^full` versus the sampled sum, pointwise on the box

Source: EXTENSION.md sect. D (pairing of each slot with the chirp, multilinear error), `YfMain` docstring (ii)-(iii).

Statement. `yf_main_err`: for `λ ∈ yeBox L`, `B > 0`, `4 L (1+T)² ≤ B`, `|t_j| ≤ T`:
`‖(√B)^k E_ε(yfKer ε B t A)(λ) - yeDisc ε t A λ‖ ≤ (∑_J ‖A_J‖)(exp (k δ) - 1)`, `δ = ytDelta L (2T) B`.

Plan.
1. `yeExt_yfKer ε hB t A lam`, `yeDisc_eq`.
2. `choose r hr hr' using fun (i : Fin k) (j : Fin n) => yf_amp (ε i) hL hB hB4 hlam (ht j)`; rewrite each factor
   `yfAmp (ε i) B (t (J i)) λ = (√B)⁻¹ * (yfPh (ε i) λ (t (J i)) * (1 + r i (J i)))` (`hr'`, `mul_assoc`).
3. `Finset.mul_sum`, `mul_left_comm`, `yf_scale hB` termwise: `(√B)^k * (A J * ∏ ...) = A J * ∏ᵢ (e i (J i) * (1 + r i (J i)))`
   with `e i j = yfPh (ε i) λ (t j)`.
4. `yf_expand A e r (fun i j => norm_yfPh _ _ _) hr`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_main_err {k n : ℕ} (ε : Fin k → Bool) {L T B : ℝ} (t : Fin n → ℝ) (hL : 0 ≤ L) (hB : 0 < B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (ht : ∀ j, |t j| ≤ T) (A : (Fin k → Fin n) → ℂ)
    {lam : ℝ × ℝ × ℝ} (hlam : lam ∈ yeBox L) :
    ‖(Real.sqrt B : ℂ) ^ k * yeExt ε (yfKer ε B t A) lam - yeDisc ε t A lam‖ ≤
      (∑ J, ‖A J‖) * (Real.exp (k * ytDelta L (2 * T) B) - 1) := by
  -- Step 2: the pairing of every slot with the chirp, `yf_amp`, with its relative error `r`.
  choose r hr hr' using fun (i : Fin k) (j : Fin n) => yf_amp (ε i) hL hB hB4 hlam (ht j)
  -- Step 3: each summand scales back to the sampled product, up to the factors `1 + r`.
  have hterm : ∀ J : Fin k → Fin n,
      (Real.sqrt B : ℂ) ^ k * (A J * ∏ i, yfAmp (ε i) B (t (J i)) lam) =
        A J * ∏ i, (yfPh (ε i) lam (t (J i)) * (1 + r i (J i))) := by
    intro J
    have h1 : ∏ i, yfAmp (ε i) B (t (J i)) lam =
        ∏ i, ((Real.sqrt B : ℂ)⁻¹ * (yfPh (ε i) lam (t (J i)) * (1 + r i (J i)))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hr' i (J i), mul_assoc]
    rw [h1, mul_left_comm, yf_scale hB]
  have hsum : (Real.sqrt B : ℂ) ^ k * ∑ J, A J * ∏ i, yfAmp (ε i) B (t (J i)) lam =
      ∑ J, A J * ∏ i, (yfPh (ε i) lam (t (J i)) * (1 + r i (J i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => hterm J
  -- Step 4: the multilinear expansion with `|e| = 1` and `|r| ≤ δ`.
  rw [yeExt_yfKer ε hB t A lam, yeDisc_eq, hsum]
  exact yf_expand A (fun i j => yfPh (ε i) lam (t j)) r (fun i j => norm_yfPh _ _ _) hr

end GwExponent.Algebra

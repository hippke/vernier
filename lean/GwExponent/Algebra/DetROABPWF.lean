-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs

/-!
# The universal ROABP is well formed (package `DetROABPWF`)

`(univROABP f i0).WF`: source at layer 0, sink at layer `N = card ι`, every nonzero edge goes from a layer `t < N` to
`t + 1`, and `var` is injective on `[0, N)`.
Checked by literal simulation for `N ≤ 3`: `det_numerics/out_test_univ_roabp.txt`.

Source: brief of part Det, item 2 (b) (non-vacuity of `roabp_chirp_asymp_uncond`).

Proof plan. `unfold ROABP.WF univROABP`; `refine ⟨rfl, ?_, ?_, ?_⟩` (layer of `src` is `((0 : Fin _) : ℕ) = 0`:
`Fin.val_zero`; of `snk`: `Fin.val_last`).
* Edges: `intro u v hne`; `unfold univLab at hne`; `split_ifs at hne with h1 h2 …`; every branch that is not `0`
  has `h1 : univCanon … ∧ (u.1:ℕ) + 1 = v.1`; `v.1 < N + 1` (`Fin.is_lt`) gives `u.1 < N` (`omega`), and the layer
  equation is `h1.2.symm`. Branches equal to `0` contradict `hne` (`exact absurd rfl hne`).
* Read-once: `intro a b ha hb hab`; `unfold univVar at hab`; `rw [dif_pos ha, dif_pos hb] at hab`;
  `(Fintype.equivFin ι).symm.injective hab` gives `⟨a, ha⟩ = ⟨b, hb⟩`, then `Fin.mk.inj_iff`/`congrArg Fin.val`.
-/

namespace GwExponent.Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nonzero edge label of the universal program forces the canonical-step condition on its endpoints. -/
private theorem univLab_ne_zero (f : (ι → Bool) → ℝ) (i0 : ι) (u v : UnivV ι)
    (hne : univLab f i0 u v ≠ 0) :
    univCanon (u.1 : ℕ) u.2 ∧ (u.1 : ℕ) + 1 = (v.1 : ℕ) := by
  by_contra hc
  apply hne
  unfold univLab
  rw [if_neg hc]

/-- The universal read-once oblivious ABP of a cube function is well formed. -/
theorem univROABP_WF (f : (ι → Bool) → ℝ) (i0 : ι) : (univROABP f i0).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · exact Fin.val_last _
  · intro u v hne
    have hc := univLab_ne_zero f i0 u v hne
    have hv := v.1.isLt
    show (u.1 : ℕ) < Fintype.card ι ∧ (v.1 : ℕ) = (u.1 : ℕ) + 1
    exact ⟨by omega, hc.2.symm⟩
  · intro a b ha hb hab
    have ha' : a < Fintype.card ι := ha
    have hb' : b < Fintype.card ι := hb
    have hab' : univVar i0 a = univVar i0 b := hab
    unfold univVar at hab'
    rw [dif_pos ha', dif_pos hb'] at hab'
    exact congrArg Fin.val ((Fintype.equivFin ι).symm.injective hab')

end GwExponent.Algebra

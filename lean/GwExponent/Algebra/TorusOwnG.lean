-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusThm2
import GwExponent.Algebra.TorusGradeT
import GwExponent.Algebra.NuFeas
import GwExponent.Algebra.TorusOrth

/-!
# Thm 2 (b) with the explicit constant `∑_q own_{C1^gr}(out^{(q)}) / ‖P^{(q)}‖` (package `TorusOwnG`)

Source: DEBORDER.md Thm 2 (b), second inequality: `N_gr,j ≤ ∑_{q ∈ Q_j} own_{C1^gr}(out^{(q)}) / ‖P^{(q)}‖`. This also
shows that hypothesis (G) of Thm F is satisfiable (with `N_q` the own norm ratio of the graded circuit), so the
torus theorems are not vacuous.

Statements (`C1` multilinear; `1 ≤ d`, `2·3^d ≤ j` as in Spine's `chain_sum`).
* `torus_G_own`: `P_j(C1)^{(q)}` has a decomposition in the own spaces of `C1^gr` of cost
  `∑_{c ∈ Ch_d(j)} ‖T_c(grCirc C1 ω Q q)‖` (its own chain terms).
* `torus_thm2_own`: with (T), `P_j(C')` has a decomposition of cost
  `(∑_{q ≤ Q} own_q / ‖P_j(C1)^{(q)}‖) ‖P_j(C')‖` (`own_q / 0 = 0` when the component vanishes).

Proof plan.
* `G_own`: `nu_feas_own (grCirc C1 ω Q q) (torus_isML_grCirc …) hd hj`, `nu_own_to_all`, then `torus_allDecomp_congr`
  with `torus_polTensor_grCirc` (pointwise).
* `thm2_own`: `torus_thm2` with `Nq q := own_q / ‖P^{(q)}‖` (`div_nonneg`, `nu_tNorm_nonneg`, `Finset.sum_nonneg`).
  For `hG q`: if `‖P^{(q)}‖ = 0` then `P^{(q)} = 0` pointwise (`torus_tNorm_eq_zero`), use `torus_allDecomp_zero`,
  `torus_allDecomp_congr`, and cost `Nq q * 0 = 0` (`mul_zero`, `le_refl`, `torus_allDecomp_mono`);
  else `own_q / ‖P‖ * ‖P‖ = own_q` (`div_mul_cancel₀`) and `torus_G_own`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem torus_G_own (C1 : Circuit ι) (hC1 : IsML (toPoly C1)) (ω : ι → ℕ) {Q q j d : ℕ} (hq : q ≤ Q)
    (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j) :
    AllDecomp (grCirc C1 ω Q q) j d (wtComp ω q (polTensor C1 j))
      (∑ c ∈ chains j d, tNorm (chainTerm (grCirc C1 ω Q q) c)) := by
  have hown := nu_own_to_all (grCirc C1 ω Q q)
    (nu_feas_own (grCirc C1 ω Q q) (torus_isML_grCirc C1 hC1 ω hq) hd hj)
  exact torus_allDecomp_congr (grCirc C1 ω Q q)
    (fun w => congrFun (torus_polTensor_grCirc C1 hC1 ω hq j) w) hown

theorem torus_thm2_own (C1 C : Circuit ι) (hC1 : IsML (toPoly C1)) (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ)
    {Q j d : ℕ} (hQ : ∀ i, j * ω i ≤ Q) (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    (hT : ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w) :
    AllDecomp (catCirc (grGates C1 ω Q) C) j d (polTensor (catCirc (grGates C1 ω Q) C) j)
      ((∑ q ∈ range (Q + 1), (∑ c ∈ chains j d, tNorm (chainTerm (grCirc C1 ω Q q) c)) /
          tNorm (wtComp ω q (polTensor C1 j))) *
        tNorm (polTensor (catCirc (grGates C1 ω Q) C) j)) := by
  refine torus_thm2 C1 C ω hδ hQ hT
    (fun q => (∑ c ∈ chains j d, tNorm (chainTerm (grCirc C1 ω Q q) c)) /
      tNorm (wtComp ω q (polTensor C1 j)))
    (fun q => div_nonneg (Finset.sum_nonneg fun c _ => nu_tNorm_nonneg _) (nu_tNorm_nonneg _)) ?_
  intro q hq_mem
  have hq : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_mem)
  by_cases h0 : tNorm (wtComp ω q (polTensor C1 j)) = 0
  · -- the component vanishes: its decomposition has cost 0, which is at most the (zero) bound
    refine torus_allDecomp_mono _ (le_of_eq ?_)
      (torus_allDecomp_congr (grCirc C1 ω Q q) (P := fun _ => (0 : ℝ))
        (fun w => (torus_tNorm_eq_zero h0 w).symm) (torus_allDecomp_zero (grCirc C1 ω Q q) d))
    simp [h0]
  · exact torus_allDecomp_mono _ (le_of_eq (div_mul_cancel₀ _ h0).symm) (torus_G_own C1 hC1 ω hq hd hj)

end GwExponent.Algebra

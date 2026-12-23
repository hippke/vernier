-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusOrth
import GwExponent.Algebra.TorusLin

/-!
# Thm 2 (b), abstract core: uniform norm bound for torus degenerations (package `TorusCore`)

Source: DEBORDER.md Thm 2 (b) and its proof; Lean plan (1) of Thm F ("H = ⊕_q H_q orthogonal, `λ_δ = ∑ δ^q Π_q` …
If each `P_q` has a decomposition of cost `≤ N_q ‖P_q‖`, then `λ_δ P` has one of cost `≤ (∑ N_q) ‖λ_δ P‖`").

Statement `torus_core`: circuit `G`, degree `j`, depth `d`, weights `ω`, `δ > 0`, every word of weight `≤ Q`.
If every weight component `P0^{(q)}`, `q ≤ Q`, has a decomposition in `G`'s own spaces of cost `N_q ‖P0^{(q)}‖`
(`N_q ≥ 0`), then `λ(δ)^{⊗j} P0` has one of cost `(∑_{q ≤ Q} N_q) ‖λ(δ)^{⊗j} P0‖`. The constant does not depend on `δ`.

Proof plan. `torus_allDecomp_lin` with `s = range (Q+1)`, `a q = δ^q`, `P q = wtComp ω q P0`, `M q = N_q ‖P0^{(q)}‖`;
`torus_allDecomp_congr` with `torus_split` (pointwise identity). Cost: `|δ^q| = δ^q` (`abs_of_pos`, `pow_pos`), then
`δ^q N_q ‖P0^{(q)}‖ = N_q (δ^q ‖P0^{(q)}‖) ≤ N_q ‖λ P0‖` (`torus_orth`, `mul_le_mul_of_nonneg_left`), `Finset.sum_le_sum`,
`Finset.sum_mul`; `torus_allDecomp_mono`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem torus_core (G : Circuit ι) {d : ℕ} (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) {Q : ℕ}
    (hQ : ∀ w : Fin j → ι, wt ω univ w ≤ Q) (P0 : (Fin j → ι) → ℝ) (Nq : ℕ → ℝ) (hNq : ∀ q, 0 ≤ Nq q)
    (hG : ∀ q ∈ range (Q + 1), AllDecomp G j d (wtComp ω q P0) (Nq q * tNorm (wtComp ω q P0))) :
    AllDecomp G j d (scaleT ω δ P0) ((∑ q ∈ range (Q + 1), Nq q) * tNorm (scaleT ω δ P0)) := by
  -- Linear combination of the weight-component decompositions, with coefficients `δ^q`.
  have hlin : AllDecomp G j d (fun w => ∑ q ∈ range (Q + 1), δ ^ q * wtComp ω q P0 w)
      (∑ q ∈ range (Q + 1), |δ ^ q| * (Nq q * tNorm (wtComp ω q P0))) :=
    torus_allDecomp_lin G (range (Q + 1)) (fun q => δ ^ q) (fun q => wtComp ω q P0)
      (fun q => Nq q * tNorm (wtComp ω q P0)) hG
  -- Cost bound: `|δ^q| N_q ‖P^{(q)}‖ = N_q (δ^q ‖P^{(q)}‖) ≤ N_q ‖λ P0‖` by orthogonality.
  have hcost : ∑ q ∈ range (Q + 1), |δ ^ q| * (Nq q * tNorm (wtComp ω q P0))
      ≤ (∑ q ∈ range (Q + 1), Nq q) * tNorm (scaleT ω δ P0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [abs_of_pos (pow_pos hδ q)]
    calc δ ^ q * (Nq q * tNorm (wtComp ω q P0))
        = Nq q * (δ ^ q * tNorm (wtComp ω q P0)) := by ring
      _ ≤ Nq q * tNorm (scaleT ω δ P0) :=
          mul_le_mul_of_nonneg_left (torus_orth ω hδ.le q P0) (hNq q)
  -- Pointwise identity `λ(δ)^{⊗j} P0 = ∑_q δ^q P0^{(q)}` (weights `≤ Q`).
  exact torus_allDecomp_mono G hcost
    (torus_allDecomp_congr G (fun w => (torus_split ω hQ δ P0 w).symm) hlin)

end GwExponent.Algebra

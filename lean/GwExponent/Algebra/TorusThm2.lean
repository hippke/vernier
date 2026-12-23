-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusCore
import GwExponent.Algebra.TorusCatOwn
import GwExponent.Algebra.TorusIdx

/-!
# Thm 2 (torus degenerations; explicit uniform constant), circuit form (package `TorusThm2`)

Source: DEBORDER.md Thm 2 (a), (b). Deviation (see the report): the repaired circuit is
`C' := catCirc (grGates C1 ω Q) C`, the graded gates of `C1` placed next to the original circuit `C` that computes
`p(δ) = p_{C1} ∘ λ(δ)`, instead of the graded gates plus one output gate `∑_{q ≤ q_max} δ^q out^{(q)}`: the latter computes
only the weight-truncation of `p(δ)` (all monomials of weight `> q_max` are lost), so Thm 2 (a) as written fails as soon
as `p` has monomials of weight `> j_hi ω_max` (e.g. `p = x_0 x_1 x_2`, `ω = 1`, `j_hi = 1`: the gadget computes `0`).

Statements.
* `torus_size_rep` (**Thm 2 (a), size**): `size C' = size C + (Q+1)² size C1`.
* `torus_thm2` (**Thm 2 (b)**): `δ > 0`, `j · ω_i ≤ Q` for all `i`, (T) `P_j(C) = λ(δ)^{⊗j} P_j(C1)`, and for every
  `q ≤ Q` a decomposition of `P_j(C1)^{(q)}` in the own spaces of `C1^gr` of cost `N_q ‖P_j(C1)^{(q)}‖` (`N_q ≥ 0`).
  Then `P_j(C')` has a decomposition in the own spaces of `C'` of cost `(∑_q N_q) ‖P_j(C')‖`, uniformly in `δ`.
  (`C'` computes `p` because `C` does: `torus_polTensor_cat`, `torus_cubeFn_cat`.)

Proof plan.
* `size_rep`: `torus_size_cat`, `torus_length_grGates`, `grB`, `sq`, `ring`/`Nat.mul_comm`, `Nat.add_comm`.
* `thm2` (a 10-line proof compiled during design: `TorusThm2_proof.lean`): `torus_core (grCirc C1 ω Q 0)` with `P0 = polTensor C1 j`, `hQ` from `torus_wt_le`; the hypotheses `hG q`
  are about `grCirc C1 ω Q q`, whose own spaces are those of `grCirc C1 ω Q 0` (same gates; `AllDecomp` only reads
  `C.gates` and `C.size`, so `hG q` is accepted by `exact`/`show`). Then `torus_allDecomp_cat (grGates C1 ω Q)
  (grOut C1 ω Q 0) C`, and `torus_allDecomp_congr` with `torus_polTensor_cat` and `hT` (cost: rewrite
  `tNorm (polTensor C' j) = tNorm (scaleT ω δ (polTensor C1 j))` by `funext`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem torus_size_rep (C1 C : Circuit ι) (ω : ι → ℕ) (Q : ℕ) :
    (catCirc (grGates C1 ω Q) C).size = C.size + (Q + 1) ^ 2 * C1.size := by
  rw [torus_size_cat, torus_length_grGates]
  unfold grB
  ring

theorem torus_thm2 (C1 C : Circuit ι) (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) {Q j d : ℕ}
    (hQ : ∀ i, j * ω i ≤ Q) (hT : ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w)
    (Nq : ℕ → ℝ) (hNq : ∀ q, 0 ≤ Nq q)
    (hG : ∀ q ∈ range (Q + 1), AllDecomp (grCirc C1 ω Q q) j d (wtComp ω q (polTensor C1 j))
      (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) :
    AllDecomp (catCirc (grGates C1 ω Q) C) j d (polTensor (catCirc (grGates C1 ω Q) C) j)
      ((∑ q ∈ range (Q + 1), Nq q) * tNorm (polTensor (catCirc (grGates C1 ω Q) C) j)) := by
  -- Uniform bound for the graded circuit `C1^gr` (weight components `q ≤ Q`), with output `P0 = polTensor C1 j`.
  have h1 := torus_core (grCirc C1 ω Q 0) (d := d) ω hδ (torus_wt_le ω hQ) (polTensor C1 j) Nq hNq
    (fun q hq => hG q hq)
  -- Place the graded gates next to the original circuit `C`.
  have h2 := torus_allDecomp_cat (grGates C1 ω Q) (grOut C1 ω Q 0) C h1
  -- `C'` computes `λ(δ)^{⊗j} P_j(C1)`.
  have hP : polTensor (catCirc (grGates C1 ω Q) C) j = scaleT ω δ (polTensor C1 j) := by
    rw [torus_polTensor_cat]
    funext w
    exact hT w
  rw [hP]
  exact h2

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusThm2
import GwExponent.Algebra.NuCirc
import GwExponent.Algebra.NuWalshT

/-!
# Thm F (spine theorem for torus degenerations; finite form) (package `TorusF`)

Source: DEBORDER.md sect. 5, Thm F: hypotheses (H1), (W), (T), (G); conclusion
`(q_max+1)² s + q_max + 1 ≥ N / (4 K C_0 ∑_j (j/3+1)^{d_j} d_j / τ_j)`, no dependence on `δ`.

Statement `torus_size_bound` (generic labels as in `nu_circ_size_bound_all`; `W = j_hi - j_lo + 1`, `d_j = dSp j`):
* (H1) `C` is a circuit with multilinear polynomial, `σ² = nullVar (cubeFn C) > 0`, `(c, K)`-spread, (L), (U).
* (T) `C1` (any circuit, any real constants), weights `ω : ι → ℕ`, `δ > 0`, `Q` with `j_hi ω_i ≤ Q`, and
  `P_j(C) = λ(δ)^{⊗j} P_j(C1)` for every `j` in the window (for `C = scaleCirc C1 ω δ` this is `torus_polTensor_scale`).
* (G) `N_gr > 0` and for every window `j` numbers `N_q ≥ 0`, `∑_{q ≤ Q} N_q ≤ N_gr`, with decompositions of
  `P_j(C1)^{(q)}` in the own spaces of the graded circuit `C1^gr` of cost `N_q ‖P_j(C1)^{(q)}‖`.
Conclusion: `1 < 4 K (size C + (Q+1)² size C1) C0 ∑_j |shapes_j| d_j / tauJ c W (2 N_gr) h j d_j`.
`δ` does not occur in the conclusion. Deviations: the circuit size is `size C + (Q+1)² size C1` (the repaired circuit
keeps `C`, see `TorusThm2`); `τ_j` with `2 N_gr` and the realised-shape count, as in part Nu.

Proof plan (compiled during design: `TorusF_proof.lean`). `C' := catCirc (grGates C1 ω Q) C`; `torus_size_rep` (cast with `Nat.cast_inj`/`congrArg`).
`nu_circ_size_bound_all μ hh hμ hC0 hF hc hK hN C'` with `hC' : IsML (toPoly C')` (`torus_toPoly_cat`), and
`cubeFn C' = cubeFn C` (`torus_cubeFn_cat`) rewritten in `hσ hsp hL hU`. `hAll j hj`: `obtain ⟨Nq, hNq, hsum, hGj⟩ := hG j hj`;
`torus_thm2 C1 C ω hδ (Q := Q)` with `∀ i, j ω_i ≤ Q` (`j ≤ j_hi`, `Nat.mul_le_mul_right`, `le_trans`) gives cost
`(∑ N_q) ‖P_j(C')‖`; `torus_allDecomp_mono`: `‖P_j(C')‖ = ‖walshT (cubeFn C) j‖` (`torus_polTensor_cat`,
`nu_polTensor_eq_walshT hC`) `≤ √(j!) σ` (`nu_tNorm_walshT_le`, `1 ≤ 24 ≤ j_lo ≤ j`), `mul_le_mul hsum _ (nu_tNorm_nonneg _)
hN.le`, `mul_assoc`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem torus_size_bound (μ : Θ → ι → ℝ) {h C0 c K Ngr : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hN : 0 < Ngr) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (C1 : Circuit ι) (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) {Q : ℕ} (hQ : ∀ i, jhi * ω i ≤ Q)
    (hT : ∀ j ∈ Icc jlo jhi, ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w)
    (hG : ∀ j ∈ Icc jlo jhi, ∃ Nq : ℕ → ℝ, (∀ q, 0 ≤ Nq q) ∧ ∑ q ∈ range (Q + 1), Nq q ≤ Ngr ∧
      ∀ q ∈ range (Q + 1), AllDecomp (grCirc C1 ω Q q) j (dSp j) (wtComp ω q (polTensor C1 j))
        (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) :
    1 < 4 * K * ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * Ngr) h j (dSp j) := by
  set C' := catCirc (grGates C1 ω Q) C with hC'
  have hsz : ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) = (C'.size : ℝ) := by
    rw [hC', torus_size_rep]
  have hcube : cubeFn C' = cubeFn C := torus_cubeFn_cat _ _
  rw [hsz]
  refine nu_circ_size_bound_all μ hh hμ hC0 hF hc hK hN C' (by rw [hC', torus_toPoly_cat]; exact hC)
    (by rw [hcube]; exact hσ) (by rw [hcube]; exact hsp) hlo hlh (by rw [hcube]; exact hL)
    (by rw [hcube]; exact hU) ?_
  intro j hj
  obtain ⟨Nq, hNq, hsum, hGj⟩ := hG j hj
  have hjle : j ≤ jhi := (Finset.mem_Icc.mp hj).2
  have h1 := torus_thm2 C1 C ω hδ (fun i => le_trans (Nat.mul_le_mul_right _ hjle) (hQ i)) (hT j hj) Nq hNq hGj
  refine torus_allDecomp_mono _ ?_ h1
  rw [hcube]
  have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hnorm : tNorm (polTensor C' j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [hC', torus_polTensor_cat, nu_polTensor_eq_walshT hC]; exact nu_tNorm_walshT_le _ hj1
  rw [mul_assoc]
  exact mul_le_mul hsum hnorm (nu_tNorm_nonneg _) hN.le

end GwExponent.Algebra

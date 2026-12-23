-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusThm2
import GwExponent.Algebra.NuCircChirp
import GwExponent.Algebra.NuWalshT

/-!
# Thm F, chirp instance (package `TorusChirp`)

No hypothesis on the chirp (via `nu_circ_chirp_all`, which uses `chirp_frame_uncond`).

Statement `torus_size_bound_chirp`: hypotheses of `torus_size_bound` with `μ = chirpMean m h`, `m ≥ 1`;
conclusion `m⁶ < 4 · 729 · Cbox8 · K · (size C + (Q+1)² size C1) · ∑_j |shapes_j| d_j / tauJ c W (2 N_gr) h j d_j`.

Proof plan. Exactly as `torus_size_bound` (design proof in
`TorusF_proof.lean`), with `nu_circ_chirp_all m hm hh hc hK hN C'`
in place of `nu_circ_size_bound_all`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem torus_size_bound_chirp (m : ℕ) (hm : 1 ≤ m) {h c K Ngr : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < Ngr) (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (C1 : Circuit (CIdx m)) (ω : CIdx m → ℕ) {δ : ℝ} (hδ : 0 < δ) {Q : ℕ} (hQ : ∀ i, jhi * ω i ≤ Q)
    (hT : ∀ j ∈ Icc jlo jhi, ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w)
    (hG : ∀ j ∈ Icc jlo jhi, ∃ Nq : ℕ → ℝ, (∀ q, 0 ≤ Nq q) ∧ ∑ q ∈ range (Q + 1), Nq q ≤ Ngr ∧
      ∀ q ∈ range (Q + 1), AllDecomp (grCirc C1 ω Q q) j (dSp j) (wtComp ω q (polTensor C1 j))
        (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * Ngr) h j (dSp j) := by
  set C' := catCirc (grGates C1 ω Q) C with hC'
  have hsz : ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) = (C'.size : ℝ) := by
    rw [hC', torus_size_rep]
  have hcube : cubeFn C' = cubeFn C := torus_cubeFn_cat _ _
  rw [hsz]
  refine nu_circ_chirp_all m hm hh hc hK hN C' (by rw [hC', torus_toPoly_cat]; exact hC)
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

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusAsymp
import GwExponent.Algebra.TorusScaleT

/-!
# Headline: the spine theorem for `C1(λ(δ) x)` with 0/1 weights, any `δ > 0` (package `TorusAsympScale`)

Source: DEBORDER.md sect. 0 item 7 and Thm F asymptotic form: "the spine theorem holds for every circuit of the form
`C1(λ(δ) x)`, with arbitrary `δ > 0` and 0/1 weights, whose graded version is well conditioned: size `≥ n^{2-o(1)}/(K j_hi²)`,
with no dependence on `δ`, on the magnitudes of the constants, or on their precision".

Statement `torus_lower_asymp_scale`: as `torus_lower_asymp` with `C := scaleCirc C1 ω δ` (the circuit `C1` with every
letter of weight 1 rescaled by `δ`, `|ι|` scaling gates), `ω_i ≤ 1`, `Q := j_hi`; (T) is discharged
(`torus_polTensor_scale`). Conclusion: `n^{2-ε} < K (|ι| + size C1 + (j_hi+1)² size C1)`.
Hypotheses that remain: H1, `σ > 0`, spread, (L), (U) for the function computed by `scaleCirc C1 ω δ`, and (G) for the
graded circuit of `C1` (δ-free; satisfiable by `torus_G_own` with the graded circuit's own chain norms).

Proof plan (compiled during design: `TorusAsympScale_proof.lean`). `obtain ⟨δ0, hδ0, N0, h⟩ := torus_lower_asymp ha hB hc hε`; same `δ0, N0`. Apply `h m hm (scaleCirc C1 ω δ) C1 ω δ K jhi jhi`
with `hQ i : jhi * ω i ≤ jhi` (`Nat.mul_le_of_le_one_right`/`nlinarith` from `ω i ≤ 1`) and (T) from
`torus_polTensor_scale` (`congrFun`). Size: `torus_size_scale`, `Nat.cast` arithmetic (`push_cast`, `ring_nf`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem torus_lower_asymp_scale {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ (C1 : Circuit (CIdx m)) (ω : CIdx m → ℕ) (δ K : ℝ) (jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ0 * Real.log ((m : ℝ) ^ 3) → 0 < K → 0 < δ →
      (∀ i, ω i ≤ 1) →
      IsML (toPoly (scaleCirc C1 ω δ)) → 0 < nullVar (cubeFn (scaleCirc C1 ω δ)) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn (scaleCirc C1 ω δ)) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn (scaleCirc C1 ω δ)) j (chirpMean m (hPow a m) θ)|) ≤
        c * Real.sqrt (nullVar (cubeFn (scaleCirc C1 ω δ))) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn (scaleCirc C1 ω δ)) j (chirpMean m (hPow a m) θ)|) ≤
        c * Real.sqrt (nullVar (cubeFn (scaleCirc C1 ω δ))) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∃ Nq : ℕ → ℝ, (∀ q, 0 ≤ Nq q) ∧
        ∑ q ∈ range (jhi + 1), Nq q ≤ ((m : ℝ) ^ 3) ^ B ∧
        ∀ q ∈ range (jhi + 1), AllDecomp (grCirc C1 ω jhi q) j (dSp j) (wtComp ω q (polTensor C1 j))
          (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) →
      ((m : ℝ) ^ 3) ^ (2 - ε) <
        K * ((Fintype.card (CIdx m) + C1.size + (jhi + 1) ^ 2 * C1.size : ℕ) : ℝ) := by
  obtain ⟨δ0, hδ0, N0, h⟩ := torus_lower_asymp ha hB hc hε
  refine ⟨δ0, hδ0, N0, ?_⟩
  intro m hm C1 ω δ K jhi hwin hjhi hK hδ hω hC hσ hsp hL hU hG
  have := h m hm (scaleCirc C1 ω δ) C1 ω δ K jhi jhi hwin hjhi hK hδ
    (fun i => by have := hω i; nlinarith) hC hσ hsp hL hU
    (fun j _ w => by rw [torus_polTensor_scale]) hG
  rw [torus_size_scale] at this
  convert this using 3

end GwExponent.Algebra

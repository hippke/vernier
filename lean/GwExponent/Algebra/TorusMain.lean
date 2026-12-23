-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusAsympScale
import GwExponent.Algebra.TorusChirp
import GwExponent.Algebra.TorusF
import GwExponent.Algebra.TorusOwnG
import GwExponent.Algebra.TorusProp3
import GwExponent.Algebra.TorusScaleML

/-!
# Part `Torus`: headline theorems (DEBORDER.md Thm 2, Thm F, Prop 3)

Restated and closed by `exact`; the others are frozen in their packages:
* `torus_main_thm2` = `torus_thm2` (Thm 2 (b): uniform norm bound for the repaired circuit, constant free of `δ`);
* `torus_main_asymp_scale` = `torus_lower_asymp_scale` (Thm F asymptotic form for `C1(λ(δ) x)`, 0/1 weights, any `δ > 0`);
* `torus_main_prop3` = `torus_prop3_lower` (Prop 3 lower bound, abstract core).
Finite forms: `torus_size_bound` (generic labels), `torus_size_bound_chirp`; explicit constant: `torus_thm2_own`;
size: `torus_grCirc_size`, `torus_size_rep`; construction correctness: `torus_toPoly_grCirc`, `torus_polTensor_grCirc`,
`torus_polTensor_scale`, `torus_isML_scale_iff`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem torus_main_thm2 (C1 C : Circuit ι) (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) {Q j d : ℕ}
    (hQ : ∀ i, j * ω i ≤ Q) (hT : ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w)
    (Nq : ℕ → ℝ) (hNq : ∀ q, 0 ≤ Nq q)
    (hG : ∀ q ∈ range (Q + 1), AllDecomp (grCirc C1 ω Q q) j d (wtComp ω q (polTensor C1 j))
      (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) :
    AllDecomp (catCirc (grGates C1 ω Q) C) j d (polTensor (catCirc (grGates C1 ω Q) C) j)
      ((∑ q ∈ range (Q + 1), Nq q) * tNorm (polTensor (catCirc (grGates C1 ω Q) C) j)) :=
  torus_thm2 C1 C ω hδ hQ hT Nq hNq hG

theorem torus_main_asymp_scale {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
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
        K * ((Fintype.card (CIdx m) + C1.size + (jhi + 1) ^ 2 * C1.size : ℕ) : ℝ) :=
  torus_lower_asymp_scale ha hB hc hε

theorem torus_main_prop3 {j : ℕ} {Ω : Type*} (s : Finset Ω) (V V' : Ω → ((Fin j → ι) → ℝ) → Prop)
    (ω : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) (hVV : ∀ σ T, V' σ T → V σ (scaleT ω δ⁻¹ T)) (P : (Fin j → ι) → ℝ)
    {c0 : ℝ}
    (hc0 : ∀ t' : Ω → (Fin j → ι) → ℝ, (∀ σ ∈ s, V σ (t' σ)) →
      (∀ w, P w = symT (fun w' => ∑ σ ∈ s, t' σ w') w) → c0 ≤ ∑ σ ∈ s, tNorm (wtComp ω 0 (t' σ)))
    (t : Ω → (Fin j → ι) → ℝ) (ht : ∀ σ ∈ s, V' σ (t σ))
    (hP : ∀ w, scaleT ω δ P w = symT (fun w' => ∑ σ ∈ s, t σ w') w) :
    c0 ≤ ∑ σ ∈ s, tNorm (t σ) :=
  torus_prop3_lower s V V' ω hδ hVV P hc0 t ht hP

end GwExponent.Algebra

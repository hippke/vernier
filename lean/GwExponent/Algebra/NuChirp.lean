-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuThm
import GwExponent.Algebra.Unconditional

/-!
# NORMN Thm 7, chirp instance (package `NuChirp`)

No hypothesis on the chirp: `chirp_frame_uncond` (frame bound `729 Cbox8 h^{2ℓ}/m⁶`, `ℓ ≥ 8`) and `chirp_normSq`.
The error condition becomes `∑_j √(729 Cbox8 h^{2j}/(m⁶ j!)) ε_j ≤ c/16` (NORMN: `ε_j` polynomially small,
`√λ_j ≤ h^j/(√(j!) n)`).

Statement `nu_size_bound_chirp`: as `nu_size_bound` with `μ = chirpMean m h`; conclusion
`m⁶ < 4 · 729 · Cbox8 · K · r · ∑_j M_j d_j/τ_j`.

Proof plan. As `SpineChirp`: `nu_size_bound` with `C0 = 729 Cbox8/m⁶` (`hC0` by positivity, `hF` from
`chirp_frame_uncond` after `mul_div_right_comm`-type rewriting, `hμ` from `(chirp_normSq m hm h θ).le`); the error
hypothesis matches after rewriting `C0 * h^(2j) / j! = 729 Cbox8 h^(2j)/(m⁶ j!)` (`div_div`, `mul_div_right_comm`,
`congrArg Real.sqrt`, `Finset.sum_congr`). Multiply the conclusion by `m⁶ > 0` (`field_simp`, `mul_lt_mul_of_pos_left`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem nu_size_bound_chirp (m : ℕ) (hm : 1 ≤ m) {h c K N : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (f : (CIdx m → Bool) → ℝ) (hσ : 0 < nullVar f) (hsp : IsSpread (chirpMean m h) f c K)
    {jlo jhi : ℕ} (hlo : 8 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart f j (chirpMean m h θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart f j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar f) / 8)
    (d : ℕ → ℕ) (hd : ∀ j ∈ Icc jlo jhi, 1 ≤ d j) {r : ℕ} (Ω : ℕ → Type*) [∀ j, Fintype (Ω j)]
    (Fr : (j : ℕ) → Ω j → TFrame (CIdx m) j r)
    (hval : ∀ j ∈ Icc jlo jhi, ∀ ρ, (Fr j ρ).Valid ∧ (Fr j ρ).D + 1 = d j)
    (ε : ℕ → ℝ)
    (hdec : ∀ j ∈ Icc jlo jhi, NuDecomp (walshT f j) (Fr j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f))
      (ε j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f)))
    (herr : ∑ j ∈ Icc jlo jhi,
      Real.sqrt (729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))) * ε j ≤ c / 16) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * r *
      ∑ j ∈ Icc jlo jhi, (Fintype.card (Ω j) : ℝ) * d j / tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (d j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  -- the error hypothesis in the form `√(C0 h^(2j) / j!) ε_j` with the same `C0`
  have e : ∀ j : ℕ, 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * j) / (j.factorial : ℝ) =
      729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)) := fun j => by ring
  have herr' : ∑ j ∈ Icc jlo jhi,
      Real.sqrt (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * j) / (j.factorial : ℝ)) * ε j ≤ c / 16 := by
    simp only [e]
    exact herr
  have key := nu_size_bound (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hK hN f hσ
    hsp hlo hlh hL hU d hd Ω Fr hval ε hdec herr'
  -- `4 K r C0 S = (4 · 729 Cbox8 K r S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have e2 : ∀ S : ℝ, 4 * K * r * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) * S =
      (4 * 729 * (Cbox8 : ℝ) * K * r * S) / (m : ℝ) ^ 6 := fun S => by ring
  rw [e2] at key
  exact (one_lt_div hm6).mp key

end GwExponent.Algebra

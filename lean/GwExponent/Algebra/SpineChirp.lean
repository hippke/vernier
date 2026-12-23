-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineThm
import GwExponent.Algebra.Unconditional

/-!
# Chirp instance of MLS Thm 4.3 (package `SpineChirp`)

No hypothesis on the chirp: the frame bound is `chirp_frame_uncond` (`K = 729 Cbox8 h^{2ℓ}/m⁶ = C0 h^{2ℓ}` with
`C0 = 729 Cbox8 / m⁶`) and `∑ μ² = h²` is `chirp_normSq`.

Proof plan. `spine_size_bound` with `μ = chirpMean m h`, `C0 = 729 * Cbox8 / m^6`; the frame hypothesis by
`chirp_frame_uncond` and `mul_div_right_comm`-type rewriting; `(chirp_normSq m hm h θ).le`; then multiply the
conclusion by `m⁶ > 0` (`mul_lt_mul_of_pos_left`, `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem spine_size_bound_chirp (m : ℕ) (hm : 1 ≤ m) {h c K N : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hNorm : ∀ j ∈ Icc jlo jhi, polTensor C j ≠ 0 →
      ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) ≤ N * tNorm (polTensor C j)) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
      ∑ j ∈ Icc jlo jhi, ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have key := spine_size_bound (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hK hN C
    hC hσ hsp hlo hlh hL hU hNorm
  -- `4 K s C0 S = (4 · 729 Cbox8 K s S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have e : 4 * K * C.size * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
      ∑ j ∈ Icc jlo jhi, ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) =
      (4 * 729 * (Cbox8 : ℝ) * K * C.size *
        ∑ j ∈ Icc jlo jhi, ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) /
        (m : ℝ) ^ 6 := by
    ring
  rw [e] at key
  exact (one_lt_div hm6).mp key

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYThm
import GwExponent.Algebra.SpXTails
import GwExponent.Algebra.Unconditional

/-!
# Chirp instance of the finite theorem, tails as numbers (package `SpYChirp`)

Source: SPINE2.md Thm 5.1 (finite form, chirp data `N = n² = m⁶`, frame (F) for `k ≥ 8`). No hypothesis on the
chirp labels (`chirp_frame_uncond`, `chirp_normSq`), and (L), (U) are replaced by conditions on numbers only:
`winErr m h jlo ≤ c/8` and `∑_{jhi < j ≤ |ι|} √(h^{2j}/j!) ≤ c/8` (via `spx_low_tail`, `spx_high_tail`, which hold for
every cube function). Circuit hypotheses: formal degree `≤ Dmax`, `σ > 0`, spread, (N_X) on the window.
Conclusion: `m⁶ < 4·729·Cbox8·K·s·∑_{jlo ≤ j ≤ jhi} tyB Dmax d_j S · d_j/τ_j`.
Proof plan. As `spine_size_bound_chirp` (SpineChirp, proved): `C0 = 729 Cbox8/m⁶`, `chirp_frame_uncond` rewritten to
`C0 h^{2k}` (`ring`), `spy_size_bound`; (L) from `spx_low_tail` and `hLn` (`mul_le_mul_of_nonneg_left`, `σ ≥ 0`),
(U) from `spx_high_tail` and `hUn`; then `1 < Y/m⁶ ↔ m⁶ < Y` (`one_lt_div`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem spy_size_bound_chirp (m : ℕ) (hm : 1 ≤ m) {h c K N : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (i0 : CIdx m) (C : Circuit (CIdx m)) {Dmax : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dmax)
    (S : ℕ) (hS : 1 ≤ S) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hLn : winErr m h jlo ≤ c / 8)
    (hUn : ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤ c / 8)
    (hNX : ∀ j ∈ Icc jlo jhi,
      nXSum i0 C Dmax j ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
      ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have hσ0 : 0 ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  -- (L): low tail from `spx_low_tail` and `winErr m h jlo ≤ c/8`
  have hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    refine (spx_low_tail m hm h (cubeFn C) jlo).trans ?_
    calc Real.sqrt (nullVar (cubeFn C)) * winErr m h jlo
        ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) := mul_le_mul_of_nonneg_left hLn hσ0
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  -- (U): high tail from `spx_high_tail` and the numeric bound `hUn`
  have hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    refine (spx_high_tail m hm h (cubeFn C) jhi).trans ?_
    calc Real.sqrt (nullVar (cubeFn C)) *
          ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ))
        ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) := mul_le_mul_of_nonneg_left hUn hσ0
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  have key := spy_size_bound (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hK hN i0 C
    hdeg S hS hσ hsp hlo hlh hL hU hNX
  -- `4 K s C0 S = (4 · 729 Cbox8 K s S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have e : 4 * K * C.size * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
      ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) =
      (4 * 729 * (Cbox8 : ℝ) * K * C.size *
        ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) /
        (m : ℝ) ^ 6 := by
    ring
  rw [e] at key
  exact (one_lt_div hm6).mp key

end GwExponent.Algebra

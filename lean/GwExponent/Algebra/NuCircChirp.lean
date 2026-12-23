-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuCirc
import GwExponent.Algebra.Unconditional

/-!
# NORMN Thm 1, chirp instance (package `NuCircChirp`)

No hypothesis on the chirp (`chirp_frame_uncond`, `chirp_normSq`).

Statements: `nu_circ_chirp_all` (all-chain form) and `nu_circ_chirp` (one prefix chain per shape):
`m⁶ < 4 · 729 · Cbox8 · K · s · ∑_j |shapes_j| d_j / tauJ c W (2N) h j d_j`.

Proof plan. As `SpineChirp`: `nu_circ_size_bound_all` with `C0 = 729 Cbox8/m⁶`; multiply by `m⁶`.
`nu_circ_chirp` from `nu_circ_chirp_all` and `nu_own_to_all`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem nu_circ_chirp_all (m : ℕ) (hm : 1 ≤ m) {h c K N : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hAll : ∀ j ∈ Icc jlo jhi, AllDecomp C j (dSp j) (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have key := nu_circ_size_bound_all (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hK hN
    C hC hσ hsp hlo hlh hL hU hAll
  -- `4 K s C0 S = (4 · 729 Cbox8 K s S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have e : 4 * K * C.size * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) =
      (4 * 729 * (Cbox8 : ℝ) * K * C.size *
        ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
          tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j)) / (m : ℝ) ^ 6 := by
    ring
  rw [e] at key
  exact (one_lt_div hm6).mp key

theorem nu_circ_chirp (m : ℕ) (hm : 1 ≤ m) {h c K N : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hOwn : ∀ j ∈ Icc jlo jhi, OwnDecomp C j (dSp j) (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) := by
  exact nu_circ_chirp_all m hm hh hc hK hN C hC hσ hsp hlo hlh hL hU
    (fun j hj => nu_own_to_all C (hOwn j hj))

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabCor
import GwExponent.Algebra.Unconditional

/-!
# Chirp instance of the stable-circuit size bound (package `StabChirp`)

`m⁶ < 4 · 729 · Cbox8 · K · s · ∑_j |shapes_j| d_j / tauJ c W (2N'') h j d_j`, `N'' = (s+1) √(j_hi!) T`; no hypothesis on the chirp.

Proof plan. As `NuCircChirp.nu_circ_chirp_all`: `stab_tf_size_bound` with `μ = chirpMean m h`, `C0 = 729 Cbox8 / m⁶`
(`chirp_frame_uncond` via `convert … using 1; ring`, `chirp_normSq`), then multiply by `m⁶` (`one_lt_div`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stab_tf_chirp (m : ℕ) (hm : 1 ≤ m) {h c K T : ℝ} (hh : 0 < h)
    (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) (C : Circuit (CIdx m)) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (k0 : ℕ → ℕ) (hTF : ∀ j ∈ Icc jlo jhi, TFC C (k0 j) ∧ k0 j * 3 ^ dSp j ≤ j)
    (hStab : ∀ j ∈ Icc jlo jhi, ∀ v ∈ Vset C (k0 j),
      tNorm (plainE C j v) ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T)) h j (dSp j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have key := stab_tf_size_bound (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hK hT
    C hC hσ hsp hlo hlh hL hU k0 hTF hStab
  -- `4 K s C0 S = (4 · 729 Cbox8 K s S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have e : 4 * K * C.size * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T)) h j (dSp j) =
      (4 * 729 * (Cbox8 : ℝ) * K * C.size *
        ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
          tauJ c ((jhi : ℝ) - jlo + 1) (2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T)) h j (dSp j))
        / (m : ℝ) ^ 6 := by
    ring
  rw [e] at key
  exact (one_lt_div hm6).mp key

end GwExponent.Algebra

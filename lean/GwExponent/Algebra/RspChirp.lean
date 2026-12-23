-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspCount
import GwExponent.Algebra.Unconditional

/-!
# Thm E (b), (c) for the chirp, no hypothesis on the chirp (package `RspChirp`)

Source: `RESPFORM.md` sect. 2.3, Thm E (b), (c), with (F) at length 8 from
`chirp_frame_uncond` (Unconditional): `K8 = 729 · Cbox8 · h¹⁶ / m⁶` (`N = m⁶` labels).

Proof plan.
* `rsp_chirp_frame8`: `chirp_frame_uncond m hm h 8 le_rfl`; the constant has `h ^ (2 * 8)`: `norm_num` / `show` to `h ^ 16`.
* `rsp_chirp_K8_nonneg`: `positivity` (`Cbox8` is a natural number cast; `h ^ 16 = (h ^ 8) ^ 2 ≥ 0` via `Even.pow_nonneg`
  or `pow_mul` + `sq_nonneg`; `m ^ 6 > 0` from `hm`).
* `rsp_cell_chirp`: `rsp_cell_mass` with `rsp_chirp_frame8`.
* `rsp_count_chirp`: `rsp_count` with `rsp_chirp_frame8`, `rsp_chirp_K8_nonneg`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {π : Type*} [DecidableEq π]

theorem rsp_chirp_frame8 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  have hF := chirp_frame_uncond m hm h 8 le_rfl
  rw [show (2 : ℕ) * 8 = 16 from rfl] at hF
  exact hF

theorem rsp_chirp_K8_nonneg (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    0 ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  positivity

theorem rsp_cell_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {r : ℕ} {e : Fin r → CIdx m → ℝ} (he : RspOrtho e)
    {f : (CIdx m → Bool) → ℝ} (hf : RspFormPiece e f) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift (chirpMean m h) f θ ^ 2)) ≤
      (r : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) / Real.log (1 + τ ^ 2) ^ 8 := by
  exact rsp_cell_mass (chirpMean m h) he hf (rsp_chirp_frame8 m hm h) hτ

theorem rsp_count_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → CIdx m → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (CIdx m → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (R : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  exact rsp_count (chirpMean m h) (rsp_chirp_frame8 m hm h) (rsp_chirp_K8_nonneg m hm h) T r hr e he Φ hΦ p hp
    hc hN0 hσ hroot hsp

end GwExponent.Algebra

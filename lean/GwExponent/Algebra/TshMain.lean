-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshCount
import GwExponent.Algebra.RspChirp

/-!
# Lemma P4 and the R⁴ counting bound: headline theorems (package `TshMain`)

Source: `TREESHARED.md` sect. 2 (Lemma P4 and its Corollary, Thm E (b'), (c'));.

Generic (hypothesis `FrameBound μ 8 K8`):
* `tsh_main_moment8`: `E_θ (rspFormSq e μ_θ)⁸ ≤ r⁴ K8` (Lemma P4, moment form).
* `tsh_main_markov`: `P_θ(rspFormSq e μ_θ ≥ s) ≤ r⁴ K8 / s⁸` (Lemma P4, Markov form).
* `tsh_main_cell`: `rsp_main_cell` with `r⁴`.
* `tsh_main_count`: `rsp_main_count` with `R⁴`.
Chirp (no hypothesis on the chirp; `K8 = 729 Cbox8 h¹⁶ / m⁶` from `rsp_chirp_frame8`):
* `tsh_main_markov_chirp`, `tsh_main_cell_chirp`, `tsh_main_count_chirp`.

Proof plan: generic ones are `exact` of `tsh_moment8`, `tsh_markov`, `tsh_cell_mass`, `tsh_count`; chirp ones apply the
same with `rsp_chirp_frame8 m hm h` (and `rsp_chirp_K8_nonneg m hm h` for the count), as in RspChirp.lean.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {π : Type*} [DecidableEq π]

/-- Lemma P4, moment form (`tsh_moment8`). -/
theorem tsh_main_moment8 (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) :
    eθ (fun θ => rspFormSq e (μ θ) ^ 8) ≤ (r : ℝ) ^ 4 * K8 := by
  exact tsh_moment8 μ he hF

/-- Lemma P4, Markov form (`tsh_markov`). -/
theorem tsh_main_markov (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ rspFormSq e (μ θ))) ≤ (r : ℝ) ^ 4 * K8 / s ^ 8 := by
  exact tsh_markov μ he hF hs

/-- Thm E (b') (`tsh_cell_mass`). -/
theorem tsh_main_cell (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) {K8 : ℝ} (hF : FrameBound μ 8 K8) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift μ f θ ^ 2)) ≤
      (r : ℝ) ^ 4 * K8 / Real.log (1 + τ ^ 2) ^ 8 := by
  exact tsh_cell_mass μ he hf hF hτ

/-- Thm E (c') (`tsh_count`). -/
theorem tsh_main_count (μ : Θ → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) (hK8 : 0 ≤ K8) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → ι → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (ι → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (ι → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread μ p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤ (T.card : ℝ) * (R : ℝ) ^ 4 * K8 := by
  exact tsh_count μ hF hK8 T r hr e he Φ hΦ p hp hc hN0 hσ hroot hsp

end Generic

section Chirp

variable {π : Type*} [DecidableEq π]

/-- Lemma P4 for the chirp, Markov form. -/
theorem tsh_main_markov_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {r : ℕ} {e : Fin r → CIdx m → ℝ} (he : RspOrtho e)
    {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ rspFormSq e (chirpMean m h θ))) ≤
      (r : ℝ) ^ 4 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) / s ^ 8 := by
  exact tsh_markov (chirpMean m h) he (rsp_chirp_frame8 m hm h) hs

/-- Thm E (b') for the chirp. -/
theorem tsh_main_cell_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {r : ℕ} {e : Fin r → CIdx m → ℝ} (he : RspOrtho e)
    {f : (CIdx m → Bool) → ℝ} (hf : RspFormPiece e f) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift (chirpMean m h) f θ ^ 2)) ≤
      (r : ℝ) ^ 4 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) / Real.log (1 + τ ^ 2) ^ 8 := by
  exact tsh_cell_mass (chirpMean m h) he hf (rsp_chirp_frame8 m hm h) hτ

/-- Thm E (c') for the chirp (R⁴ in place of the R⁸ of `rsp_main_count_chirp`). -/
theorem tsh_main_count_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → CIdx m → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (CIdx m → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (R : ℝ) ^ 4 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  exact tsh_count (chirpMean m h) (rsp_chirp_frame8 m hm h) (rsp_chirp_K8_nonneg m hm h) T r hr e he Φ hΦ p hp hc
    hN0 hσ hroot hsp

end Chirp

end GwExponent.Algebra

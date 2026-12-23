-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QfTsh
import GwExponent.Algebra.QfObstr
import GwExponent.Algebra.RspChirp

/-!
# Quadratic-form frame bound: headline theorems (package `QfMain`)

Source: `CROSSCORR.md` (Thm CC (ii), the finite step "(F) with `c = A^{⊗4}`"),
`SIGNTIL.md` (obstruction).
* generic: `E_θ (μ_θᵀ A μ_θ)⁸ ≤ ‖A‖_F⁸ K8`, `P_θ(|μ_θᵀ A μ_θ| ≥ s) ≤ ‖A‖_F⁸ K8 / s⁸` for any real matrix `A`
  (`qfFrob A = ‖A‖_F²`, so `qfFrob A ^ 4 = ‖A‖_F⁸`), hypothesis `FrameBound μ 8 K8` only;
* chirp: the same with `K8 = 729 Cbox8 h¹⁶ / m⁶`, no hypothesis on the chirp (`rsp_chirp_frame8`);
* special case `A = P` gives `tsh_moment8`; obstruction `qf_obstruction`.
Proof plan: every theorem is `exact` of the named lemma (chirp: pass `rsp_chirp_frame8 m hm h`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem qf_main_moment8 (μ : Θ → ι → ℝ) (A : ι → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) :
    eθ (fun θ => qfForm A (μ θ) ^ 8) ≤ qfFrob A ^ 4 * K8 := by
  exact qf_moment8 μ A hF

theorem qf_main_markov (μ : Θ → ι → ℝ) (A : ι → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ |qfForm A (μ θ)|)) ≤ qfFrob A ^ 4 * K8 / s ^ 8 := by
  exact qf_markov μ A hF hs

theorem qf_main_tsh (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) :
    eθ (fun θ => rspFormSq e (μ θ) ^ 8) ≤ (r : ℝ) ^ 4 * K8 := by
  exact qf_moment8_tshP μ he hF

end Generic

theorem qf_main_moment8_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : CIdx m → CIdx m → ℝ) :
    eθ (fun θ => qfForm A (chirpMean m h θ) ^ 8) ≤
      qfFrob A ^ 4 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  exact qf_moment8 (chirpMean m h) A (rsp_chirp_frame8 m hm h)

theorem qf_main_markov_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : CIdx m → CIdx m → ℝ) {s : ℝ} (hs : 0 < s) :
    lmass (univ.filter (fun θ => s ≤ |qfForm A (chirpMean m h θ)|)) ≤
      qfFrob A ^ 4 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) / s ^ 8 := by
  exact qf_markov (chirpMean m h) A (rsp_chirp_frame8 m hm h) hs

theorem qf_main_obstruction (n : ℕ) :
    ∃ v : Fin n → ℝ, ∀ f : (Fin n → Bool) → ℝ, ∃ g : ℝ → ℝ,
      ∀ x : Fin n → Bool, f x = g (∑ l : Fin n, v l * sgn (x l)) := by
  exact qf_obstruction n

end GwExponent.Algebra

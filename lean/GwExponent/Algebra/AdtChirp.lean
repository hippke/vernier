-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtThm
import GwExponent.Algebra.Unconditional
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.SpineTau
import GwExponent.Algebra.NuTauMono

/-!
# The coverage-cost theorem for the chirp (package `AdtChirp`, ADT Thm 3.3 chirp instance)

Source: `ADT.md` Thm 3.3 / Cor 3.4 (chirp labels, `N = n² = m⁶`, Lean frame `chirp_frame_uncond`).

Statements.
* `kappaMid_mul`, `kappaLow_mul`: both constants are linear in `C0`.
* `kappaMid_nonneg`, `kappaLow_nonneg`; `kappaMid_mono_N`: `κ_mid` is non-decreasing in `N` (for `0 < N ≤ N'`).
* `coverage_cost_chirp`: for the chirp with `0 < h`, no hypothesis on the chirp:
  `(1 - α0 - α1) m⁶ ≤ ∑_r ρ_r (s_r κ_mid(729 Cbox8) + (s_r + 2 m³) κ_low(729 Cbox8))`.

Proof plan.
* `kappaMid_mul`: `unfold kappaMid spineMass`, `Finset.mul_sum`, `ring`. `kappaLow_mul`: `unfold kappaLow sqEps`,
  `Finset.mul_sum`, `ring`.
* Non-negativity: `tauJ_pos` (with `4τ > 0`, `W = jhi - j0 + 1 > 0` when `j0 ≤ jhi`, `N, h > 0`); `sqEps` terms
  `≥ 0` (`pow_nonneg`, `div_nonneg`). `kappaMid_mono_N`: termwise `nu_tauJ_anti`, `div_le_div_of_nonneg_left`.
* `coverage_cost_chirp`: `coverage_cost` with `μ = chirpMean m h`, `C0 = 729 Cbox8 / m⁶`; `hμ` from `chirp_normSq`
  (equality); `hF ℓ` from `chirp_frame_uncond m hm h ℓ` (`729 Cbox8 h^{2ℓ}/m⁶ = (729 Cbox8/m⁶) h^{2ℓ}`, `ring_nf` /
  `div_mul_eq_mul_div`); `Fintype.card (CIdx m) = m³ · 2`; then `kappaMid_mul`, `kappaLow_mul` with `c = 1/m⁶` and multiply
  by `m⁶ > 0` (`Finset.mul_sum`, `div_mul_cancel₀`). `Cbox8 ≥ 0`: `cbox8_nonneg`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]

/-- `κ_mid` is linear in the constant `C0`. -/
theorem kappaMid_mul (c C0 τ N h : ℝ) (j0 jhi : ℕ) :
    kappaMid (c * C0) τ N h j0 jhi = c * kappaMid C0 τ N h j0 jhi := by
  unfold kappaMid spineMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- `κ_low` is linear in the constant `C0`. -/
theorem kappaLow_mul (c C0 h τ : ℝ) (j0 : ℕ) : kappaLow (c * C0) h τ j0 = c * kappaLow C0 h τ j0 := by
  unfold kappaLow sqEps
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

/-- The window length `W = jhi - j0 + 1` is positive when `j0 ≤ jhi`. -/
private lemma window_pos {j0 jhi : ℕ} (hwin : j0 ≤ jhi) : (0 : ℝ) < (jhi : ℝ) - j0 + 1 := by
  have : (j0 : ℝ) ≤ jhi := by exact_mod_cast hwin
  linarith

/-- `κ_mid` is non-negative. -/
theorem kappaMid_nonneg {C0 τ N h : ℝ} (hC0 : 0 ≤ C0) (hτ : 0 < τ) (hN : 0 < N) (hh : 0 < h) {j0 jhi : ℕ}
    (hwin : j0 ≤ jhi) : 0 ≤ kappaMid C0 τ N h j0 jhi := by
  unfold kappaMid
  refine Finset.sum_nonneg (fun j _ => ?_)
  unfold spineMass
  have hτj := tauJ_pos (c := 4 * τ) (by linarith) (window_pos hwin) hN hh j (dSp j)
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) zero_le_one) hC0) hτj.le

/-- `κ_low` is non-negative (the frame constants `C0 h^{2 q_r r}` have even exponents). -/
theorem kappaLow_nonneg {C0 h τ : ℝ} (hC0 : 0 ≤ C0) (hτ : 0 < τ) (j0 : ℕ) : 0 ≤ kappaLow C0 h τ j0 := by
  unfold kappaLow sqEps
  refine Finset.sum_nonneg (fun r _ => ?_)
  refine mul_nonneg (mul_nonneg hC0 ?_) ?_
  · rw [pow_mul]
    positivity
  · positivity

/-- `κ_mid` is non-decreasing in `N`: `τ_j` decreases in `N`, so each term `(…)/τ_j` increases. -/
theorem kappaMid_mono_N {C0 τ N N' h : ℝ} (hC0 : 0 ≤ C0) (hτ : 0 < τ) (hN : 0 < N) (hNN : N ≤ N') (hh : 0 < h)
    {j0 jhi : ℕ} (hwin : j0 ≤ jhi) : kappaMid C0 τ N h j0 jhi ≤ kappaMid C0 τ N' h j0 jhi := by
  unfold kappaMid
  refine Finset.sum_le_sum (fun j _ => ?_)
  unfold spineMass
  have hW := window_pos hwin
  have hτN' := tauJ_pos (c := 4 * τ) (by linarith) hW (lt_of_lt_of_le hN hNN) hh j (dSp j)
  have hanti := nu_tauJ_anti (c := 4 * τ) (W := (jhi : ℝ) - j0 + 1) (by linarith) hW hN hNN hh j (dSp j)
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) zero_le_one) hC0) hτN' hanti

/-- **ADT Thm 3.3 for the chirp** (no hypothesis on the chirp). -/
theorem coverage_cost_chirp (m : ℕ) (hm : 1 ≤ m) {h τ N : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hN : 0 < N)
    {j0 jhi : ℕ} (hj0 : 24 ≤ j0) (hwin : j0 ≤ jhi)
    (a : Label m → ((CIdx m → Bool) → ℝ) → ℝ)
    (hlazy : ∀ θ f, |shift (chirpMean m h) f θ| ≤ τ * Real.sqrt (nullVar f) → a θ f = e0Q f)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (A : R → OProg (CIdx m))
    (hQ : ∀ r, ∀ q ∈ (A r).nullQueries [], QueryOK j0 jhi N q.1 q.2)
    {α0 α1 : ℝ} (hα0 : accProbO ρ A e0Q ≤ α0) (hα1 : eθ (fun θ => 1 - accProbO ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 6 ≤ ∑ r, ρ r * (((A r).nullSize : ℝ) * kappaMid (729 * (Cbox8 : ℝ)) τ N h j0 jhi +
      (((A r).nullSize : ℝ) + 2 * (m : ℝ) ^ 3) * kappaLow (729 * (Cbox8 : ℝ)) h τ j0) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  -- the chirp constant `C0 = 729 Cbox8 / m⁶`
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  have hF : ∀ ℓ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    have e : 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ) = 729 * (Cbox8 : ℝ) * h ^ (2 * ℓ) / (m : ℝ) ^ 6 := by
      ring
    rw [e]
    exact chirp_frame_uncond m hm h ℓ hℓ
  have hμ : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  have hcard : ((Fintype.card (CIdx m) : ℕ) : ℝ) = 2 * (m : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have : Nonempty (Label m) := ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) 2⟩, ⟨0, pow_pos (by omega) 3⟩)⟩
  have key := coverage_cost (chirpMean m h) hh hμ hC0 hF hτ hN hj0 hwin a hlazy ρ hρ0 hρ1 A hQ hα0 hα1
  have hmid : kappaMid (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) τ N h j0 jhi
      = 1 / (m : ℝ) ^ 6 * kappaMid (729 * (Cbox8 : ℝ)) τ N h j0 jhi := by
    rw [show 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 = 1 / (m : ℝ) ^ 6 * (729 * (Cbox8 : ℝ)) by ring, kappaMid_mul]
  have hlow : kappaLow (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) h τ j0
      = 1 / (m : ℝ) ^ 6 * kappaLow (729 * (Cbox8 : ℝ)) h τ j0 := by
    rw [show 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 = 1 / (m : ℝ) ^ 6 * (729 * (Cbox8 : ℝ)) by ring, kappaLow_mul]
  rw [hmid, hlow, hcard] at key
  refine le_trans (mul_le_mul_of_nonneg_right key hm6.le) (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  field_simp

end GwExponent.Algebra

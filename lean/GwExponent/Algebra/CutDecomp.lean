-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutChirp
import GwExponent.Algebra.CutProj

/-!
# The single-cut bound for any cut decomposition (package `CutDecomp`)

CANCEL.md Prop 1.1 (iv) / Thm 1.2 in "every decomposition" form: if `T` is set-multilinear and
`T = ∑ₖ Tₖ` with every `Tₖ` of flattening rank `≤ R` on a balanced cut, `|κ| ≥ 24`, then
`E_θ |T(μ_θ)| ≤ (Lemma-3.1 constant) · ∑ₖ ‖Tₖ‖`. The terms need not be set-multilinear.

Proof plan.
1. `balanced_sides`: `3 |A| ≥ |κ| ≥ 24` gives `|A| ≥ 8` (`omega`), same for `Aᶜ`.
2. `resp_le_of_decomp`: `T = secProj χ T = ∑ₖ secProj χ (Tₖ)` (`secProj_of_setML`, `secProj_sum`);
   `resp_sum_le`; for each `k`, `cut_transfer_geom` applied to `secProj χ (Tₖ)` (`setML_secProj`,
   `cutRank_secProj`, sides from step 1), then `tNorm_secProj_le` and `Finset.mul_sum`
   (the constant is `≥ 0`: `positivity`).
3. `resp_le_of_decomp_chirp`: same with `cut_transfer_chirp`, or `resp_le_of_decomp` with
   `chirp_frame_geom` and the rewriting of `CutChirp` step 2.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A balanced cut of a set of at least `24` rows has both sides of size at least `8`. -/
theorem balanced_sides {A : Finset κ} (hA : Balanced A) (hκ : 24 ≤ Fintype.card κ) :
    8 ≤ A.card ∧ 8 ≤ Aᶜ.card := by
  obtain ⟨h1, h2⟩ := hA
  constructor <;> omega

/-- Decomposition form of the single-cut bound: the section projection of `T` is the sum of the section
projections of the terms, each of which satisfies `cut_transfer_geom`; `secProj` does not increase norms. -/
theorem resp_le_of_decomp (μ : Θ → ι → ℝ) {C0 H D : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < D)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / D)) (χ : ι → κ) (hκ : 24 ≤ Fintype.card κ)
    {R : ℕ} (T : (κ → ι) → ℝ) (hT : SetML χ T) {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ)
    (A : Fin K → Finset κ) (hdec : IsCutDecomp R T Ts A) :
    resp μ T ≤
      C0 * Real.sqrt (2 ^ Fintype.card κ) *
        Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D *
          ∑ k, tNorm (Ts k) := by
  obtain ⟨hsum, hbal⟩ : T = ∑ k, Ts k ∧ ∀ k, Balanced (A k) ∧ CutRankLE (A k) R (Ts k) := hdec
  have hTs : T = ∑ k, secProj χ (Ts k) := by
    calc T = secProj χ T := (secProj_of_setML hT).symm
      _ = secProj χ (∑ k, Ts k) := by rw [← hsum]
      _ = ∑ k, secProj χ (Ts k) := secProj_sum χ Ts
  have hCst : 0 ≤ C0 * Real.sqrt (2 ^ Fintype.card κ) *
      Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hD.le
  have hk : ∀ k, resp μ (secProj χ (Ts k)) ≤
      C0 * Real.sqrt (2 ^ Fintype.card κ) *
        Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D * tNorm (Ts k) := by
    intro k
    obtain ⟨hA8, hB8⟩ := balanced_sides (hbal k).1 hκ
    have h1 := cut_transfer_geom μ hC0 hH hD hfr χ (A k) hA8 hB8 (secProj χ (Ts k))
      (setML_secProj χ (Ts k)) (cutRank_secProj (hbal k).2 χ)
    exact h1.trans (mul_le_mul_of_nonneg_left (tNorm_secProj_le χ (Ts k)) hCst)
  calc resp μ T = resp μ (∑ k, secProj χ (Ts k)) := congrArg (resp μ) hTs
    _ ≤ ∑ k, resp μ (secProj χ (Ts k)) := resp_sum_le μ (fun k => secProj χ (Ts k))
    _ ≤ ∑ k, C0 * Real.sqrt (2 ^ Fintype.card κ) *
          Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D * tNorm (Ts k) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = C0 * Real.sqrt (2 ^ Fintype.card κ) *
          Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D *
            ∑ k, tNorm (Ts k) := by
        rw [Finset.mul_sum]

/-- Decomposition form of the chirp bound (LOWER.md Lemma 3.1 for `CIdx m`): same argument as
`resp_le_of_decomp`, with `cut_transfer_chirp` in place of `cut_transfer_geom`. -/
theorem resp_le_of_decomp_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (hj : 24 ≤ j)
    (χ : CIdx m → Fin j) {R : ℕ} (T : (Fin j → CIdx m) → ℝ) (hT : SetML χ T) {K : ℕ}
    (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)) (hdec : IsCutDecomp R T Ts A) :
    resp (chirpMean m h) T ≤
      729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
        ∑ k, tNorm (Ts k) := by
  obtain ⟨hsum, hbal⟩ : T = ∑ k, Ts k ∧ ∀ k, Balanced (A k) ∧ CutRankLE (A k) R (Ts k) := hdec
  have hTs : T = ∑ k, secProj χ (Ts k) := by
    calc T = secProj χ T := (secProj_of_setML hT).symm
      _ = secProj χ (∑ k, Ts k) := by rw [← hsum]
      _ = ∑ k, secProj χ (Ts k) := secProj_sum χ Ts
  have hCst : 0 ≤ 729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 := by
    positivity
  have hk : ∀ k, resp (chirpMean m h) (secProj χ (Ts k)) ≤
      729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
        tNorm (Ts k) := by
    intro k
    obtain ⟨hA8, hB8⟩ := balanced_sides (hbal k).1 (by rw [Fintype.card_fin]; exact hj)
    have h1 := cut_transfer_chirp m hm h χ (A k) hA8 hB8 (secProj χ (Ts k))
      (setML_secProj χ (Ts k)) (cutRank_secProj (hbal k).2 χ)
    exact h1.trans (mul_le_mul_of_nonneg_left (tNorm_secProj_le χ (Ts k)) hCst)
  calc resp (chirpMean m h) T = resp (chirpMean m h) (∑ k, secProj χ (Ts k)) :=
        congrArg (resp (chirpMean m h)) hTs
    _ ≤ ∑ k, resp (chirpMean m h) (secProj χ (Ts k)) :=
        resp_sum_le (chirpMean m h) (fun k => secProj χ (Ts k))
    _ ≤ ∑ k, 729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
          tNorm (Ts k) := Finset.sum_le_sum fun k _ => hk k
    _ = 729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
          ∑ k, tNorm (Ts k) := by
        rw [Finset.mul_sum]

end GwExponent.Algebra

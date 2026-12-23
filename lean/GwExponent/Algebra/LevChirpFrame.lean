-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevFrameWin
import GwExponent.Algebra.Unconditional

/-!
# Chirp frame constants of subspaces (no hypothesis on the chirp)

Source: LEVELSET.md Lemma 1.2 (a) with the frame of LOWER Lemma 1.4 at every length `j ≥ 8`
(`chirp_frame_uncond`).

Statements (`m ≥ 1`, any real `h`):
* `lev_subFrame_chirp_homog`: subspace of functions homogeneous of degree `j ≥ 8`:
  `SubFrame (chirpMean m h) V (729 Cbox8 · λ_j)`, `λ_j = lamJ m h j = h^{2j}/(j! m⁶)`.
* `lev_subFrame_chirp_window`: Walsh support in sizes `[8, D]`: `SubFrame (chirpMean m h) V (729 Cbox8 ∑_{j=8}^{D} λ_j)`.

Plan. `lev_subFrame_homog` / `lev_subFrame_window` with `Kf j = 729 Cbox8 h^{2j}/m⁶` (`chirp_frame_uncond`),
`0 ≤ Kf j` (`positivity`, `Cbox8` is a natural number cast); rewrite `Kf j / j! = 729 Cbox8 · lamJ m h j`
(`lamJ`, `field_simp`, `Finset.mul_sum`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lev_subFrame_chirp_homog (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (hj : 8 ≤ j)
    (V : Submodule ℝ ((CIdx m → Bool) → ℝ))
    (hV : ∀ f ∈ V, ∀ S : Finset (CIdx m), walsh f S ≠ 0 → S.card = j) :
    SubFrame (chirpMean m h) V (729 * (Cbox8 : ℝ) * lamJ m h j) := by
  have hF := chirp_frame_uncond m hm h j hj
  have hs := lev_subFrame_homog (chirpMean m h) (by omega : 1 ≤ j) hF V hV
  have e : 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 / (j.factorial : ℝ)
      = 729 * (Cbox8 : ℝ) * lamJ m h j := by
    unfold lamJ
    ring
  rw [e] at hs
  exact hs

theorem lev_subFrame_chirp_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ)
    (V : Submodule ℝ ((CIdx m → Bool) → ℝ))
    (hV : ∀ f ∈ V, ∀ S : Finset (CIdx m), walsh f S ≠ 0 → 8 ≤ S.card ∧ S.card ≤ D) :
    SubFrame (chirpMean m h) V (729 * (Cbox8 : ℝ) * ∑ j ∈ Icc 8 D, lamJ m h j) := by
  have hKf : ∀ j ∈ Icc 8 D,
      FrameBound (chirpMean m h) j (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) :=
    fun j hj => chirp_frame_uncond m hm h j (mem_Icc.1 hj).1
  have hK0 : ∀ j ∈ Icc 8 D, 0 ≤ 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 := by
    intro j _
    have hp : 0 ≤ h ^ (2 * j) := by
      rw [pow_mul]
      positivity
    exact div_nonneg (mul_nonneg (by positivity) hp) (by positivity)
  have hs : SubFrame (chirpMean m h) V
      (∑ j ∈ Icc 8 D, (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) / (j.factorial : ℝ)) :=
    lev_subFrame_window (chirpMean m h) (by norm_num : 1 ≤ 8)
      (fun j => 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) hKf hK0 V hV
  have e : ∑ j ∈ Icc 8 D, (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) / (j.factorial : ℝ)
      = 729 * (Cbox8 : ℝ) * ∑ j ∈ Icc 8 D, lamJ m h j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lamJ
    ring
  rw [e] at hs
  exact hs

end GwExponent.Algebra

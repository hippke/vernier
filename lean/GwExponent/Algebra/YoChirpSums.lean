-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Power sums of the Boolean chirp means (package `YoChirpSums`, part Yo)

Statements (`n = m³`, means `chirpMean m h θ = (h/√n)(cos φ, sin φ)` on `CIdx m = Fin n × Fin 2`):
`|μⱼ| ≤ |h|/√n`, `∑ μⱼ² ≤ h²`, `∑ μⱼ⁴ ≤ h⁴/n`, `∑ μⱼ⁶ ≤ h⁶/m⁶`; scaling `c · chirpMean m h = chirpMean m (c h)`,
`L · chirpMean m (h/L) = chirpMean m h` (`L ≠ 0`); the same bound `|μⱼ| ≤ 1/2` when `0 ≤ h ≤ √n/2`.

Proof plan.
* `|cos|, |sin| ≤ 1` (`Real.abs_cos_le_one`, `Real.abs_sin_le_one`), `abs_mul`, `abs_div`, `Real.sqrt_nonneg`.
* Sums: `Fintype.sum_prod_type`, `Fin.sum_univ_two`; per time `(h²/n)^k (cos^{2k} + sin^{2k}) ≤ (h²/n)^k` for
  `k = 1, 2, 3` (`Real.cos_sq_add_sin_sq`; `cos⁴ + sin⁴ ≤ (cos² + sin²)² = 1`, same for the sixth power, `nlinarith`
  with `sq_nonneg`), `(√n)² = n` (`Real.sq_sqrt`, `n ≥ 0`), then `Finset.sum_const`, `Finset.card_univ`,
  `Fintype.card_fin`, `nsmul_eq_mul`: `n (h²/n)^k = h^{2k}/n^{k-1}` (`field_simp` when `m ≠ 0`; the case `m = 0` has
  an empty index type, `Finset.univ_eq_empty`, both sides `≥ 0`). `(m³)² = m⁶` (`pow_mul`).
* Scaling: `unfold chirpMean`, `field_simp`, `ring`.
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

/-- The sign means of one time sample: `(h/√n) cos φ` and `(h/√n) sin φ`. -/
private lemma chirp_pair_eq (m : ℕ) (h : ℝ) (θ : Label m) (l : Fin (m ^ 3)) :
    chirpMean m h θ (l, 0) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphase m θ l) ∧
    chirpMean m h θ (l, 1) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphase m θ l) := by
  constructor <;> simp [chirpMean]

/-- Even power sums of the chirp means, split into time samples. -/
private lemma chirp_sum_pow (m : ℕ) (h : ℝ) (θ : Label m) (p : ℕ) :
    ∑ j, chirpMean m h θ j ^ (2 * p) =
      ∑ l : Fin (m ^ 3), (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) *
        (Real.cos (cphase m θ l) ^ (2 * p) + Real.sin (cphase m θ l) ^ (2 * p)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, (chirp_pair_eq m h θ l).1, (chirp_pair_eq m h θ l).2, mul_pow, mul_pow]
  ring

/-- Bound on an even power sum from a per-time bound `cos^{2p} + sin^{2p} ≤ 1`. -/
private lemma chirp_sum_pow_le (m : ℕ) (h : ℝ) (θ : Label m) (p : ℕ)
    (hb : ∀ φ : ℝ, Real.cos φ ^ (2 * p) + Real.sin φ ^ (2 * p) ≤ 1) :
    ∑ j, chirpMean m h θ j ^ (2 * p) ≤ (m : ℝ) ^ 3 * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) := by
  have h0 : 0 ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  rw [chirp_sum_pow]
  refine (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right h0 (hb (cphase m θ l))).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- `√(m³)² = m³`. -/
private lemma sqrt_cube_sq (m : ℕ) : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 :=
  Real.sq_sqrt (by positivity)

/-- `(h/√n)^{2p} = h^{2p}/n^p` for `n = m³`. -/
private lemma div_sqrt_cube_pow (m : ℕ) (h : ℝ) (p : ℕ) :
    (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) = h ^ (2 * p) / ((m : ℝ) ^ 3) ^ p := by
  rw [div_pow, pow_mul (Real.sqrt _), sqrt_cube_sq]

theorem yo_chirp_abs_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) :
    |chirpMean m h θ j| ≤ |h| / Real.sqrt ((m : ℝ) ^ 3) := by
  unfold chirpMean
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc : |if j.2 = 0 then Real.cos (cphase m θ j.1) else Real.sin (cphase m θ j.1)| ≤ 1 := by
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  exact mul_le_of_le_one_right (by positivity) hc

theorem yo_chirp_abs_le_half (m : ℕ) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ : Label m) (j : CIdx m) : |chirpMean m h θ j| ≤ 1 / 2 := by
  refine (yo_chirp_abs_le m h θ j).trans ?_
  rw [abs_of_nonneg h0]
  rcases (Real.sqrt_nonneg ((m : ℝ) ^ 3)).eq_or_lt with hs | hs
  · rw [← hs, div_zero]; norm_num
  · rw [div_le_iff₀ hs]; linarith

theorem yo_chirp_sum_sq (m : ℕ) (h : ℝ) (θ : Label m) : ∑ j, chirpMean m h θ j ^ 2 ≤ h ^ 2 := by
  have hb : ∀ φ : ℝ, Real.cos φ ^ (2 * 1) + Real.sin φ ^ (2 * 1) ≤ 1 := fun φ => by
    rw [mul_one]; exact (Real.cos_sq_add_sin_sq φ).le
  refine (chirp_sum_pow_le m h θ 1 hb).trans ?_
  rw [div_sqrt_cube_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm, sq_nonneg]
  · field_simp
    exact le_of_eq (by ring)

theorem yo_chirp_sum_four (m : ℕ) (h : ℝ) (θ : Label m) :
    ∑ j, chirpMean m h θ j ^ 4 ≤ h ^ 4 / (m : ℝ) ^ 3 := by
  have hb : ∀ φ : ℝ, Real.cos φ ^ (2 * 2) + Real.sin φ ^ (2 * 2) ≤ 1 := fun φ => by
    have hs := Real.cos_sq_add_sin_sq φ
    have e : Real.cos φ ^ (2 * 2) + Real.sin φ ^ (2 * 2) =
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 - 2 * (Real.cos φ ^ 2 * Real.sin φ ^ 2) := by ring
    rw [e, hs]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos φ)) (sq_nonneg (Real.sin φ))]
  refine (chirp_sum_pow_le m h θ 2 hb).trans (le_of_eq ?_)
  rw [div_sqrt_cube_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp

theorem yo_chirp_sum_six (m : ℕ) (h : ℝ) (θ : Label m) :
    ∑ j, chirpMean m h θ j ^ 6 ≤ h ^ 6 / (m : ℝ) ^ 6 := by
  have hb : ∀ φ : ℝ, Real.cos φ ^ (2 * 3) + Real.sin φ ^ (2 * 3) ≤ 1 := fun φ => by
    have hs := Real.cos_sq_add_sin_sq φ
    have e : Real.cos φ ^ (2 * 3) + Real.sin φ ^ (2 * 3) =
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 3 - 3 * (Real.cos φ ^ 2 * Real.sin φ ^ 2) *
          (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    rw [e, hs]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos φ)) (sq_nonneg (Real.sin φ))]
  refine (chirp_sum_pow_le m h θ 3 hb).trans (le_of_eq ?_)
  rw [div_sqrt_cube_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp

theorem yo_chirp_smul (m : ℕ) (c h : ℝ) (θ : Label m) (j : CIdx m) :
    c * chirpMean m h θ j = chirpMean m (c * h) θ j := by
  unfold chirpMean
  split_ifs <;> ring

theorem yo_chirp_scale (m : ℕ) {L : ℝ} (hL : L ≠ 0) (h : ℝ) (θ : Label m) (j : CIdx m) :
    L * chirpMean m (h / L) θ j = chirpMean m h θ j := by
  unfold chirpMean
  split_ifs <;> field_simp

end GwExponent.Algebra

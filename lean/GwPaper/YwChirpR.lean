-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs
import GwExponent.Algebra.YoLabelR

/-!
# Yw: the chirp means at real labels (package)

`|μⱼ| ≤ |h|/√n`, `∑ μⱼ² ≤ h²`, `∑ μⱼ⁴ ≤ h⁴/n`, `∑_l (μ_{l0}² + μ_{l1}²)² ≤ h⁴/n`, scaling `L μ(h/L) = μ(h)`, and the
rotation identity `rotMeanIdeal m δ ρ₀ (chirpMeanR m h θ) = chirpMeanR m (ρ₀ h/√2) (θ + δ)`.

Proof plan. Each pair has `μ_{l0}² + μ_{l1}² = h²/n` (`Real.cos_sq_add_sin_sq`); `Fintype.sum_prod_type`,
`Fin.sum_univ_two`, `Finset.sum_const`, `Finset.card_fin`; `μ⁴` terms: `cos⁴ + sin⁴ ≤ 1`. `n = m³`;
for `m = 0` all sums are empty. Rotation: `cphaseR m θ l + cphaseR m δ l = cphaseR m (θ + δ) l` (unfold,
`Prod.fst_add`, `Prod.snd_add`, `ring`), `Real.cos_add`, `Real.sin_add`, `ring` (compare `yo_rotC`-lemmas in
YoRot). Scaling: `field_simp`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- The two sign means of one time sample: `(h/√n) cos φ` and `(h/√n) sin φ`. -/
private lemma yw_chirpR_pair (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (l : Fin (m ^ 3)) :
    chirpMeanR m h θ (l, 0) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ l) ∧
    chirpMeanR m h θ (l, 1) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ l) := by
  constructor <;> simp [chirpMeanR]

/-- `√(m³)² = m³`. -/
private lemma yw_chirpR_sqrt_sq (m : ℕ) : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 :=
  Real.sq_sqrt (by positivity)

/-- `(h/√n)² = h²/n` for `n = m³`. -/
private lemma yw_chirpR_sq_eq (m : ℕ) (h : ℝ) :
    (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
  rw [div_pow, yw_chirpR_sqrt_sq]

/-- `(h/√n)^{2p} = h^{2p}/n^p` for `n = m³`. -/
private lemma yw_chirpR_div_pow (m : ℕ) (h : ℝ) (p : ℕ) :
    (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) = h ^ (2 * p) / ((m : ℝ) ^ 3) ^ p := by
  rw [div_pow, pow_mul (Real.sqrt _), yw_chirpR_sqrt_sq]

/-- Even power sums of the chirp means, split into time samples. -/
private lemma yw_chirpR_sum_pow (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (p : ℕ) :
    ∑ j, chirpMeanR m h θ j ^ (2 * p) =
      ∑ l : Fin (m ^ 3), (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) *
        (Real.cos (cphaseR m θ l) ^ (2 * p) + Real.sin (cphaseR m θ l) ^ (2 * p)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, (yw_chirpR_pair m h θ l).1, (yw_chirpR_pair m h θ l).2, mul_pow, mul_pow]
  ring

/-- Bound on an even power sum from a per-time bound `cos^{2p} + sin^{2p} ≤ 1`. -/
private lemma yw_chirpR_sum_pow_le (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (p : ℕ)
    (hb : ∀ φ : ℝ, Real.cos φ ^ (2 * p) + Real.sin φ ^ (2 * p) ≤ 1) :
    ∑ j, chirpMeanR m h θ j ^ (2 * p) ≤ (m : ℝ) ^ 3 * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) := by
  have h0 : 0 ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * p) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  rw [yw_chirpR_sum_pow]
  refine (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right h0 (hb (cphaseR m θ l))).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

theorem yw_chirpR_abs (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (j : CIdx m) :
    |chirpMeanR m h θ j| ≤ |h| / Real.sqrt ((m : ℝ) ^ 3) := by
  unfold chirpMeanR
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc : |if j.2 = 0 then Real.cos (cphaseR m θ j.1) else Real.sin (cphaseR m θ j.1)| ≤ 1 := by
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  exact mul_le_of_le_one_right (by positivity) hc

theorem yw_chirpR_sum_sq (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) : ∑ j, chirpMeanR m h θ j ^ 2 ≤ h ^ 2 := by
  have hb : ∀ φ : ℝ, Real.cos φ ^ (2 * 1) + Real.sin φ ^ (2 * 1) ≤ 1 := fun φ => by
    rw [mul_one]; exact (Real.cos_sq_add_sin_sq φ).le
  refine (yw_chirpR_sum_pow_le m h θ 1 hb).trans ?_
  rw [yw_chirpR_div_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm, sq_nonneg]
  · field_simp
    exact le_of_eq (by ring)

theorem yw_chirpR_sum_four (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) :
    ∑ j, chirpMeanR m h θ j ^ 4 ≤ h ^ 4 / (m : ℝ) ^ 3 := by
  have hb : ∀ φ : ℝ, Real.cos φ ^ (2 * 2) + Real.sin φ ^ (2 * 2) ≤ 1 := fun φ => by
    have hs := Real.cos_sq_add_sin_sq φ
    have e : Real.cos φ ^ (2 * 2) + Real.sin φ ^ (2 * 2) =
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 - 2 * (Real.cos φ ^ 2 * Real.sin φ ^ 2) := by ring
    rw [e, hs]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos φ)) (sq_nonneg (Real.sin φ))]
  refine (yw_chirpR_sum_pow_le m h θ 2 hb).trans (le_of_eq ?_)
  rw [yw_chirpR_div_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp

theorem yw_chirpR_pairs (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) :
    ∑ l : Fin (m ^ 3), (chirpMeanR m h θ (l, 0) ^ 2 + chirpMeanR m h θ (l, 1) ^ 2) ^ 2 ≤ h ^ 4 / (m : ℝ) ^ 3 := by
  have hpair : ∀ l : Fin (m ^ 3),
      (chirpMeanR m h θ (l, 0) ^ 2 + chirpMeanR m h θ (l, 1) ^ 2) ^ 2 = (h ^ 2 / (m : ℝ) ^ 3) ^ 2 := by
    intro l
    have hc := Real.cos_sq_add_sin_sq (cphaseR m θ l)
    rw [(yw_chirpR_pair m h θ l).1, (yw_chirpR_pair m h θ l).2,
      show (h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ l)) ^ 2 +
          (h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ l)) ^ 2 =
        (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (Real.cos (cphaseR m θ l) ^ 2 + Real.sin (cphaseR m θ l) ^ 2) by ring,
      hc, mul_one, yw_chirpR_sq_eq]
  rw [Finset.sum_congr rfl fun l _ => hpair l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp
    exact le_rfl

theorem yw_chirpR_scale (m : ℕ) {L : ℝ} (hL : L ≠ 0) (h : ℝ) (θ : ℝ × ℝ × ℝ) (j : CIdx m) :
    L * chirpMeanR m (h / L) θ j = chirpMeanR m h θ j := by
  unfold chirpMeanR
  split_ifs <;> field_simp

theorem yw_rotMean_chirp (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ h : ℝ) (θ : ℝ × ℝ × ℝ) :
    rotMeanIdeal m δ ρ₀ (chirpMeanR m h θ) = chirpMeanR m (ρ₀ * h / Real.sqrt 2) (θ + δ) := by
  funext j
  obtain ⟨l, k⟩ := j
  have hφ : cphaseR m (θ + δ) l = cphaseR m θ l + cphaseR m δ l := by
    unfold cphaseR
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  fin_cases k <;> simp [rotMeanIdeal, chirpMeanR, hφ, Real.cos_add, Real.sin_add] <;> ring

end GwPaper.Yw

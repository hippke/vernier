-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoSignToGauss
import GwExponent.Algebra.YoGaussToSign
import GwExponent.Algebra.YoChirpSums

/-!
# The two maps on the Boolean chirp problem, explicit errors (package `YoChirpInst`, part Yo)

Statements (`n = m³`, `0 ≤ h ≤ √n/2`, sign means `chirpMean m h θ`).
1. Signs to Gaussian (`L ≥ 1`): for every measurable Gaussian test `g : (CIdx m → ℝ) → [0,1]` and every label `θ`,
   `|expect (prodLaw (chirpMean m h θ)) (simTest L g) - P_{N(chirpMean m (h/L) θ, I)}(g)| ≤ yoChirpErr1 m h L`,
   and the same for the uniform mixtures over the `n²` labels (`mixExpect` against the label average of the Gaussian
   acceptances).
2. Gaussian to signs: for every sign test `f : (CIdx m → Bool) → [0,1]` and every `θ`,
   `|P_{N(chirpMean m (√(π/2) h) θ, I)}(f ∘ signVec) - expect (prodLaw (chirpMean m h θ)) f| ≤ yoChirpErr2 m h`,
   and the mixture version.

Proof plan.
* 1: `yo_sign_to_gauss_err hL g hg hg01 (chirpMean m (h/L) θ)`; hypothesis `|μⱼ| L ≤ 1/2` from `yo_chirp_abs_le`
  (`|h/L|/√n · L = h/√n ≤ 1/2`); rewrite `L * chirpMean m (h/L) θ j = chirpMean m h θ j` (`yo_chirp_scale`, `funext`);
  `yoErr1 L μ ≤ yoChirpErr1 m h L` by `yo_errfun_mono` after `yoS L μ ≤ 2(e-2) h⁴/(L⁴ m³) + 8 e^{-L²/2} h²/L⁴`
  (`yo_chirp_sum_four`, `yo_chirp_sum_sq` at amplitude `h/L`, `div_pow`, coefficients `≥ 0`: `Real.exp_one_gt_d9`).
* 2: `yo_gauss_to_sign_err f hf01 (chirpMean m h θ) (yo_chirp_abs_le_half ...)`; rewrite the Gaussian means with
  `yo_chirp_smul`; `yoErr2 ≤ yoChirpErr2` by `yo_errfun_mono` and `yo_chirp_sum_six`.
* Mixtures: `unfold mixExpect`; `(∑ a)/N - (∑ b)/N = (∑ (a - b))/N` (`Finset.sum_sub_distrib`, `sub_div`),
  `abs_div`, `Finset.abs_sum_le_sum_abs`, each term `≤ err`, `Finset.sum_le_card_nsmul`/`Finset.sum_const`;
  if `N = 0` both sides are `0 ≤ err` (`div_zero`, `yo_errfun_nonneg`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-- Scaling of the chirp means as functions: `L · chirpMean m (h/L) θ = chirpMean m h θ` for `L ≠ 0`. -/
private theorem yo_chirp_scale_fun (m : ℕ) {L : ℝ} (hL : L ≠ 0) (h : ℝ) (θ : Label m) :
    (fun j => L * chirpMean m (h / L) θ j) = chirpMean m h θ :=
  funext fun j => yo_chirp_scale m hL h θ j

/-- Averaging a uniform bound over labels: the difference of two label averages is bounded by the common bound
`E ≥ 0`. -/
private theorem yo_abs_mix_sub_le {Θ : Type*} [Fintype Θ] (a b : Θ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ θ, |a θ - b θ| ≤ E) :
    |(∑ θ, a θ) / (Fintype.card Θ : ℝ) - (∑ θ, b θ) / (Fintype.card Θ : ℝ)| ≤ E := by
  rw [← sub_div, ← Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero, abs_zero]
    exact hE
  · have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc |∑ θ, (a θ - b θ)| ≤ ∑ θ, |a θ - b θ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _θ : Θ, E := Finset.sum_le_sum fun θ _ => h θ
      _ = E * (Fintype.card Θ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Signs to Gaussian, one label: the explicit error at sign amplitude `h` and clip level `L`. -/
private theorem yo_chirp_sign_to_gauss_bound (m : ℕ) {h L : ℝ} (hL : 1 ≤ L) (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (θ : Label m) :
    yoErr1 L (chirpMean m (h / L) θ) ≤ yoChirpErr1 m h L := by
  have hL0 : L ≠ 0 := (lt_of_lt_of_le one_pos hL).ne'
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have h4 : ∑ j, chirpMean m (h / L) θ j ^ 4 ≤ h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3) := by
    have := yo_chirp_sum_four m (h / L) θ
    rw [div_pow, div_div] at this
    exact this
  have h2 : ∑ j, chirpMean m (h / L) θ j ^ 2 ≤ h ^ 2 / L ^ 2 := by
    have := yo_chirp_sum_sq m (h / L) θ
    rw [div_pow] at this
    exact this
  have hS : yoS L (chirpMean m (h / L) θ) ≤
      2 * (Real.exp 1 - 2) * h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3) +
        8 * Real.exp (-(L ^ 2) / 2) * h ^ 2 / L ^ 4 := by
    unfold yoS
    have hc1 : 0 ≤ 2 * (Real.exp 1 - 2) := by linarith [Real.exp_one_gt_d9]
    have hc2 : 0 ≤ 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by positivity
    have e1 : 2 * (Real.exp 1 - 2) * ∑ j, chirpMean m (h / L) θ j ^ 4 ≤
        2 * (Real.exp 1 - 2) * h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3) := by
      calc 2 * (Real.exp 1 - 2) * ∑ j, chirpMean m (h / L) θ j ^ 4
          ≤ 2 * (Real.exp 1 - 2) * (h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left h4 hc1
        _ = 2 * (Real.exp 1 - 2) * h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3) := by ring
    have e2 : 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 * ∑ j, chirpMean m (h / L) θ j ^ 2 ≤
        8 * Real.exp (-(L ^ 2) / 2) * h ^ 2 / L ^ 4 := by
      calc 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 * ∑ j, chirpMean m (h / L) θ j ^ 2
          ≤ 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 * (h ^ 2 / L ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hc2
        _ = 8 * Real.exp (-(L ^ 2) / 2) * h ^ 2 / L ^ 4 := by
            field_simp
    linarith
  unfold yoErr1 yoChirpErr1
  refine yo_errfun_mono ?_
  linarith

/-- Signs to Gaussian, one label. -/
theorem yo_chirp_sign_to_gauss (m : ℕ) {h L : ℝ} (hL : 1 ≤ L) (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (θ : Label m) :
    |expect (prodLaw (chirpMean m h θ)) (simTest L g) - ∫ y, g y ∂(gShift (chirpMean m (h / L) θ))| ≤
      yoChirpErr1 m h L := by
  have hL0 : L ≠ 0 := (lt_of_lt_of_le one_pos hL).ne'
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hμ : ∀ j, |chirpMean m (h / L) θ j| * L ≤ 1 / 2 := by
    intro j
    have h1 : |chirpMean m (h / L) θ j| * L = |L * chirpMean m (h / L) θ j| := by
      rw [abs_mul, abs_of_pos hLpos]
      ring
    rw [h1, yo_chirp_scale m hL0 h θ j]
    exact yo_chirp_abs_le_half m h0 hh θ j
  have key := yo_sign_to_gauss_err hL g hg hg01 (chirpMean m (h / L) θ) hμ
  rw [yo_chirp_scale_fun m hL0 h θ] at key
  exact le_trans key (yo_chirp_sign_to_gauss_bound m hL h0 hh θ)

/-- Signs to Gaussian, uniform label mixture. -/
theorem yo_chirp_sign_to_gauss_mix (m : ℕ) {h L : ℝ} (hL : 1 ≤ L) (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    |mixExpect (chirpMean m h) (simTest L g) -
        (∑ θ : Label m, ∫ y, g y ∂(gShift (chirpMean m (h / L) θ))) / (Fintype.card (Label m) : ℝ)| ≤
      yoChirpErr1 m h L := by
  have hE : 0 ≤ yoChirpErr1 m h L := by
    unfold yoChirpErr1
    positivity
  unfold mixExpect
  exact yo_abs_mix_sub_le (fun θ => expect (prodLaw (chirpMean m h θ)) (simTest L g))
    (fun θ => ∫ y, g y ∂(gShift (chirpMean m (h / L) θ))) hE
    (fun θ => yo_chirp_sign_to_gauss m hL h0 hh g hg hg01 θ)

/-- Gaussian to signs, one label. -/
theorem yo_chirp_gauss_to_sign (m : ℕ) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (θ : Label m) :
    |∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ)) -
        expect (prodLaw (chirpMean m h θ)) f| ≤ yoChirpErr2 m h := by
  have hc : (fun j => Real.sqrt (Real.pi / 2) * chirpMean m h θ j) =
      chirpMean m (Real.sqrt (Real.pi / 2) * h) θ :=
    funext fun j => yo_chirp_smul m _ h θ j
  have key := yo_gauss_to_sign_err f hf01 (chirpMean m h θ)
    (fun j => yo_chirp_abs_le_half m h0 hh θ j)
  rw [hc] at key
  refine le_trans key ?_
  unfold yoErr2 yoChirpErr2
  refine yo_errfun_mono ?_
  have h6 := yo_chirp_sum_six m h θ
  have hc0 : 0 ≤ Real.pi ^ 2 / 108 := by positivity
  have := mul_le_mul_of_nonneg_left h6 hc0
  calc Real.pi ^ 2 / 108 * ∑ j, chirpMean m h θ j ^ 6
      ≤ Real.pi ^ 2 / 108 * (h ^ 6 / (m : ℝ) ^ 6) := this
    _ = Real.pi ^ 2 / 108 * h ^ 6 / (m : ℝ) ^ 6 := by ring

/-- Gaussian to signs, uniform label mixture. -/
theorem yo_chirp_gauss_to_sign_mix (m : ℕ) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ θ : Label m, ∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ))) /
          (Fintype.card (Label m) : ℝ) - mixExpect (chirpMean m h) f| ≤ yoChirpErr2 m h := by
  have hE : 0 ≤ yoChirpErr2 m h := by
    unfold yoChirpErr2
    positivity
  unfold mixExpect
  exact yo_abs_mix_sub_le
    (fun θ => ∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ)))
    (fun θ => expect (prodLaw (chirpMean m h θ)) f) hE
    (fun θ => yo_chirp_gauss_to_sign m h0 hh f hf01 θ)

end GwExponent.Algebra

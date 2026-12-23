-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoLabelR
import GwExponent.Algebra.YoFinTV

/-!
# Total-variation continuity in the label; off-grid gaps; many good labels (package `YoLabelTV`, part Yo)

Statements (`n = m³`, `0 ≤ h ≤ √n/2`).
* Label continuity: for real labels with `‖θ - θ'‖ ≤ r` and every sign test `f : (CIdx m → Bool) → [0,1]`:
  `|E_{θ'} f - E_θ f| ≤ yoLabelErr h r = ½ √(exp(4/3 (7π/64)² h² r²) - 1)`.
* Off-grid gap: if `0 < h`, `0 < Δ ≤ 1`, the gap of `f` at `θ` over the null is `≥ Δ/2`, and `‖θ - θ'‖ ≤ Δ/(4h)`,
  then the gap at `θ'` is `≥ Δ/4` (BOOLEAN.md: radius `r = cΔ/(log n)^a`, TV `≤ Δ/8`; here `c = 1/4` and the TV is
  `≤ 0.071 Δ < Δ/8`).
* Many good labels (reverse Markov): if `G θ ≤ 1` for all `θ` in a finite set and `∑ G ≥ Δ N`, `Δ > 0`, then at least
  `(Δ/2) N` labels have `G θ ≥ Δ/2` (BOOLEAN.md: "at least a constant fraction of grid labels have conditional power
  exceeding null by `Δ/2`").

Proof plan.
* Continuity: `yo_prodLaw_test_le (chirpMeanR m h θ') (chirpMeanR m h θ)` (`|b| ≤ 1/2 < 1` by
  `yo_chirpR_abs_le_half`); `yo_chiProd_le_exp`; `yo_chirpR_diff_sq` (with `θ'`, `θ` swapped: `norm_sub_rev`);
  monotonicity of `t ↦ ½ √(t - 1)` and `Real.exp_le_exp`; `unfold yoLabelErr`, `ring_nf`.
* Off-grid: continuity with `r = Δ/(4h)`: `S := 4/3 (7π/64)² h² r² = 4/3 (7π/64)² Δ²/16 ≤ 1` (`Real.pi_lt_d2`:
  `π < 3.15`), `yo_errfun_small`: error `≤ √(S/2) ≤ Δ/4` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`; numerically
  `S/2 ≤ 0.0050 Δ²`, `√(S/2) ≤ 0.071 Δ`), then `linarith` on the gaps (`abs_le`).
* Good labels: split `∑ G` over `{G ≥ Δ/2}` and its complement (`Finset.sum_filter_add_sum_filter_not`), bound by
  `1 · K + (Δ/2)(N - K)` (`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_filter_add_card_filter_not`-type
  identity `filter_card_add_filter_neg_card_eq_card`), then `Δ N ≤ K + Δ N/2 - Δ K/2 ≤ K + Δ N/2` (`K ≥ 0`, `Δ > 0`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

theorem yo_chirp_label_tv (m : ℕ) {h r : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ θ' : ℝ × ℝ × ℝ) (hr : ‖θ - θ'‖ ≤ r) (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |expect (prodLaw (chirpMeanR m h θ')) f - expect (prodLaw (chirpMeanR m h θ)) f| ≤ yoLabelErr h r := by
  have hb : ∀ j, |chirpMeanR m h θ j| < 1 := fun j =>
    lt_of_le_of_lt (yo_chirpR_abs_le_half m h0 hh θ j) (by norm_num)
  have hb' : ∀ j, |chirpMeanR m h θ j| ≤ 1 / 2 := fun j => yo_chirpR_abs_le_half m h0 hh θ j
  -- continuity of the sign-law test in the two product laws
  have htest := yo_prodLaw_test_le (chirpMeanR m h θ') (chirpMeanR m h θ) hb f hf01
  have hchi := yo_chiProd_le_exp (chirpMeanR m h θ') (chirpMeanR m h θ) hb'
  have hdiff := yo_chirpR_diff_sq m h θ' θ (r := r) (by rw [norm_sub_rev]; exact hr)
  -- exponent bound: `4/3 ∑ (Δμ)² ≤ 4/3 (7π/64)² h² r²`
  have hS : 4 / 3 * ∑ j, (chirpMeanR m h θ' j - chirpMeanR m h θ j) ^ 2
      ≤ 4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * r ^ 2 := by
    have e : h ^ 2 * (7 * Real.pi / 64 * r) ^ 2 = (7 * Real.pi / 64) ^ 2 * h ^ 2 * r ^ 2 := by ring
    linarith [hdiff, e]
  have hchi' : chiProd (chirpMeanR m h θ') (chirpMeanR m h θ)
      ≤ Real.exp (4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * r ^ 2) :=
    hchi.trans (Real.exp_le_exp.mpr hS)
  have hsqrt : Real.sqrt (chiProd (chirpMeanR m h θ') (chirpMeanR m h θ) - 1)
      ≤ Real.sqrt (Real.exp (4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * r ^ 2) - 1) :=
    Real.sqrt_le_sqrt (by linarith [hchi'])
  unfold yoLabelErr
  exact htest.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))

theorem yo_offgrid_gap (m : ℕ) {h Δ : ℝ} (h0 : 0 < h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (θ θ' : ℝ × ℝ × ℝ) (hr : ‖θ - θ'‖ ≤ Δ / (4 * h))
    (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hgap : Δ / 2 ≤ expect (prodLaw (chirpMeanR m h θ)) f - expect nullLaw f) :
    Δ / 4 ≤ expect (prodLaw (chirpMeanR m h θ')) f - expect nullLaw f := by
  -- continuity at radius `r = Δ/(4h)`
  have hcont := yo_chirp_label_tv m h0.le hh θ θ' hr f hf01
  have hq0 : 0 ≤ (7 * Real.pi / 64) ^ 2 := sq_nonneg _
  have hq1 : (7 * Real.pi / 64) ^ 2 ≤ 1 / 4 := by
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have h7 : 7 * Real.pi / 64 ≤ 1 / 2 := by linarith
    nlinarith [mul_le_mul h7 h7 (by positivity) (by norm_num)]
  have hX : 4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * (Δ / (4 * h)) ^ 2
      = 4 / 3 * (7 * Real.pi / 64) ^ 2 * Δ ^ 2 / 16 := by
    field_simp
    ring
  have hqΔ : (7 * Real.pi / 64) ^ 2 * Δ ^ 2 ≤ 1 / 4 * Δ ^ 2 :=
    mul_le_mul_of_nonneg_right hq1 (sq_nonneg Δ)
  have hΔsq : Δ ^ 2 ≤ 1 := by nlinarith
  have hY0 : 0 ≤ 4 / 3 * (7 * Real.pi / 64) ^ 2 * Δ ^ 2 / 16 := by positivity
  have hY1 : 4 / 3 * (7 * Real.pi / 64) ^ 2 * Δ ^ 2 / 16 ≤ 1 := by
    nlinarith
  have herr : yoLabelErr h (Δ / (4 * h)) ≤ Δ / 4 := by
    unfold yoLabelErr
    rw [hX]
    refine (yo_errfun_small hY0 hY1).trans ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hlow := (abs_le.mp hcont).1
  linarith [hgap, herr, hlow]

theorem yo_good_fraction {Θ : Type*} [Fintype Θ] (G : Θ → ℝ) (hG : ∀ θ, G θ ≤ 1) {Δ : ℝ} (hΔ : 0 < Δ)
    (havg : Δ * (Fintype.card Θ : ℝ) ≤ ∑ θ, G θ) :
    Δ / 2 * (Fintype.card Θ : ℝ) ≤ ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Θ)
    (fun θ => Δ / 2 ≤ G θ) G
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Θ))
    (fun θ => Δ / 2 ≤ G θ)
  have hcardR : ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ)
      + ((Finset.univ.filter (fun θ => ¬ Δ / 2 ≤ G θ)).card : ℝ) = (Fintype.card Θ : ℝ) := by
    rw [← Nat.cast_add, hcard, Finset.card_univ]
  -- on the good labels `G ≤ 1`; on the others `G < Δ/2`
  have hA : ∑ θ ∈ Finset.univ.filter (fun θ => Δ / 2 ≤ G θ), G θ
      ≤ ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ) := by
    calc ∑ θ ∈ Finset.univ.filter (fun θ => Δ / 2 ≤ G θ), G θ
        ≤ ∑ θ ∈ Finset.univ.filter (fun θ => Δ / 2 ≤ G θ), (1 : ℝ) :=
          Finset.sum_le_sum (fun θ _ => hG θ)
      _ = ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ) := by simp
  have hB : ∑ θ ∈ Finset.univ.filter (fun θ => ¬ Δ / 2 ≤ G θ), G θ
      ≤ ((Finset.univ.filter (fun θ => ¬ Δ / 2 ≤ G θ)).card : ℝ) * (Δ / 2) := by
    calc ∑ θ ∈ Finset.univ.filter (fun θ => ¬ Δ / 2 ≤ G θ), G θ
        ≤ ∑ θ ∈ Finset.univ.filter (fun θ => ¬ Δ / 2 ≤ G θ), Δ / 2 :=
          Finset.sum_le_sum (fun θ hθ => (not_le.mp (Finset.mem_filter.mp hθ).2).le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hK : 0 ≤ Δ * ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ) :=
    mul_nonneg hΔ.le (Nat.cast_nonneg _)
  rw [← hcardR] at havg ⊢
  linarith [hsplit, hA, hB, hK, havg]

end GwExponent.Algebra

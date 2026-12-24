-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs
import GwPaper.QgTrigSum

/-!
# BBHT Lemma 2 and the angle bounds (package `QgLemma2`)

Statements (`θ = groverAngle t N = arcsin √(t/N)`):
* `sin_two_groverAngle`: `sin(2θ) = 2√(t(N-t))/N` for `t ≤ N`, `0 < N`;
* `lemma2_avg`: average over `j < M` of `sin²((2j+1)θ)` is `1/2 - sin(4Mθ)/(4M sin 2θ)` (BBHT Lemma 2);
* `lemma2_quarter`: if `M sin(2θ) ≥ 1` the average is at least `1/4` (BBHT Lemma 2, second part);
* `fixed_avg`: for `1 ≤ t`, `2t ≤ P`, `M ≥ √P` the average is at least `1/2 - 1/(4√2)` (the quantum-search notes, sect. 2);
* `m0_bound`: for `1 ≤ t`, `4t ≤ 3N`: `sin(2θ) > 0`, `1 ≤ sin(2θ) √(N/t)` and `1 ≤ sin(2θ) √N`
  (i.e. `m₀ = 1/sin 2θ ≤ √(N/t) ≤ √N`, BBHT proof of Theorem 3).

Source: Boyer, Brassard, Høyer, Tapp, Fortschr. Phys. 46 (1998) 493, Lemma 2 and Theorem 3; the quantum-search notes, sect. 2.

Proof plan.
1. `sin 2θ = 2 sin θ cos θ` (`Real.sin_two_mul`), `sin θ = √(t/N)` (`Real.sin_arcsin`, bounds `0 ≤ √(t/N) ≤ 1` from
   `Real.sqrt_le_one`, `div_le_one`), `cos θ = √(1 - t/N)` (`Real.cos_arcsin`, `Real.sq_sqrt`); combine square roots
   (`Real.sqrt_mul_self`, `Real.sqrt_mul`, `field_simp`).
2. `lemma2_avg`: `sum_sin_sq_odd`, multiply by `M⁻¹` (`field_simp`).
3. `lemma2_quarter`: `|sin(4Mθ)| ≤ 1` (`Real.sin_le_one`), so the subtracted term is `≤ 1/(4 M sin 2θ) ≤ 1/4`.
4. `fixed_avg`: `t(P-t) ≥ P/2` (from `1 ≤ t ≤ P/2`: `t(P-t) ≥ t·P/2 ≥ P/2`), so `sin 2θ ≥ 2√(P/2)/P = √2/√P`, hence
   `M sin 2θ ≥ √2` and the subtracted term is `≤ 1/(4√2)`.
5. `m0_bound`: `4t(N-t) ≥ N` when `1 ≤ t` and `N - t ≥ N/4`; `sin 2θ ≥ … ` then `sin(2θ)² · N/t = 4(N-t)/N ≥ 1` and
   `sin(2θ)² N = 4t(N-t)/N ≥ 1`; take square roots (`Real.one_le_sqrt`, `Real.sqrt_mul_self`).
-/

namespace GwPaper.Qg

theorem sin_two_groverAngle (t N : ℕ) (htN : t ≤ N) (hN : 0 < N) :
    Real.sin (2 * groverAngle t N) = 2 * Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) / N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have htN' : (t:ℝ) ≤ N := by exact_mod_cast htN
  have h0 : (0:ℝ) ≤ (t:ℝ) / N := by positivity
  have h1 : (t:ℝ) / N ≤ 1 := (div_le_one hN').mpr htN'
  have hsq1 : Real.sqrt ((t:ℝ) / N) ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  unfold groverAngle
  rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t:ℝ) / N)]) hsq1,
    Real.cos_arcsin, Real.sq_sqrt h0]
  have key : Real.sqrt ((t:ℝ) / N) * Real.sqrt (1 - (t:ℝ) / N) =
      Real.sqrt ((t:ℝ) * ((N:ℝ) - t)) / N := by
    rw [← Real.sqrt_mul h0]
    have e : (t:ℝ) / N * (1 - (t:ℝ) / N) = ((t:ℝ) * ((N:ℝ) - t)) / (N:ℝ) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_div (by nlinarith), Real.sqrt_sq hN'.le]
  calc 2 * Real.sqrt ((t:ℝ) / N) * Real.sqrt (1 - (t:ℝ) / N)
      = 2 * (Real.sqrt ((t:ℝ) / N) * Real.sqrt (1 - (t:ℝ) / N)) := by ring
    _ = 2 * Real.sqrt ((t:ℝ) * ((N:ℝ) - t)) / N := by rw [key]; ring

theorem lemma2_avg (θ : ℝ) (hθ : Real.sin (2 * θ) ≠ 0) (M : ℕ) (hM : 0 < M) :
    (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 =
      1 / 2 - Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [sum_sin_sq_odd θ hθ M]
  field_simp

theorem lemma2_quarter (θ : ℝ) (hθ : 0 < Real.sin (2 * θ)) (M : ℕ) (hM : 1 ≤ (M : ℝ) * Real.sin (2 * θ)) :
    1 / 4 ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 := by
  have hMpos : (0:ℝ) < M := by
    by_contra h
    push Not at h
    nlinarith
  have hM0 : 0 < M := Nat.cast_pos.mp hMpos
  rw [lemma2_avg θ hθ.ne' M hM0]
  have hq : 4 ≤ 4 * (M : ℝ) * Real.sin (2 * θ) := by nlinarith
  have hfrac : Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sin_le_one (4 * M * θ)]
  linarith

theorem fixed_avg (t P M : ℕ) (ht : 1 ≤ t) (htP : 2 * t ≤ P) (hM : Real.sqrt P ≤ M) :
    1 / 2 - 1 / (4 * Real.sqrt 2) ≤
      (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * groverAngle t P) ^ 2 := by
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  have htPR : 2 * (t:ℝ) ≤ P := by exact_mod_cast htP
  have hPpos : (0:ℝ) < P := by linarith
  have hsqP : 0 < Real.sqrt (P:ℝ) := Real.sqrt_pos.mpr hPpos
  have hMpos : (0:ℝ) < M := lt_of_lt_of_le hsqP hM
  have hM0 : 0 < M := Nat.cast_pos.mp hMpos
  have hX : (P:ℝ) / 2 ≤ (t:ℝ) * ((P:ℝ) - t) := by nlinarith
  have hXpos : (0:ℝ) < (t:ℝ) * ((P:ℝ) - t) := by nlinarith
  have hs := sin_two_groverAngle t P (by omega) (by omega)
  have hspos : 0 < Real.sin (2 * groverAngle t P) := by
    rw [hs]
    exact div_pos (by have := Real.sqrt_pos.mpr hXpos; linarith) hPpos
  rw [lemma2_avg _ hspos.ne' M hM0]
  obtain ⟨s, hs_def⟩ : ∃ s, Real.sin (2 * groverAngle t P) = s := ⟨_, rfl⟩
  rw [hs_def] at hspos hs ⊢
  have hsq : s ^ 2 = 4 * ((t:ℝ) * ((P:ℝ) - t)) / (P:ℝ) ^ 2 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hs2P : 2 ≤ s ^ 2 * P := by
    rw [hsq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hM2 : (P:ℝ) ≤ (M:ℝ) ^ 2 := by
    have := Real.sq_sqrt hPpos.le
    nlinarith
  have hMs2 : (2:ℝ) ≤ ((M:ℝ) * s) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hM2 (sq_nonneg s)]
  have hMs : Real.sqrt 2 ≤ (M:ℝ) * s := by
    calc Real.sqrt 2 ≤ Real.sqrt (((M:ℝ) * s) ^ 2) := Real.sqrt_le_sqrt hMs2
      _ = (M:ℝ) * s := Real.sqrt_sq (mul_nonneg hMpos.le hspos.le)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfrac : Real.sin (4 * M * groverAngle t P) / (4 * M * s) ≤ 1 / (4 * Real.sqrt 2) := by
    rw [div_le_iff₀ (by nlinarith)]
    have h1 : 1 / (4 * Real.sqrt 2) * (4 * Real.sqrt 2) = 1 := by field_simp
    have h2 : 1 / (4 * Real.sqrt 2) * (4 * Real.sqrt 2) ≤ 1 / (4 * Real.sqrt 2) * (4 * M * s) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [Real.sin_le_one (4 * M * groverAngle t P)]
  linarith

theorem m0_bound (t N : ℕ) (ht : 1 ≤ t) (htN : 4 * t ≤ 3 * N) :
    0 < Real.sin (2 * groverAngle t N) ∧
      1 ≤ Real.sin (2 * groverAngle t N) * Real.sqrt ((N : ℝ) / t) ∧
      1 ≤ Real.sin (2 * groverAngle t N) * Real.sqrt N := by
  have hN : 0 < N := by omega
  have htN1 : t ≤ N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have htR : (t:ℝ) ≤ N := by exact_mod_cast htN1
  have h4 : (4:ℝ) * t ≤ 3 * N := by exact_mod_cast htN
  have hX : (0:ℝ) < (t:ℝ) * ((N:ℝ) - t) := by nlinarith
  have hs := sin_two_groverAngle t N htN1 hN
  obtain ⟨s, hs_def⟩ : ∃ s, Real.sin (2 * groverAngle t N) = s := ⟨_, rfl⟩
  rw [hs_def]
  rw [hs_def] at hs
  have hsq : s ^ 2 = 4 * ((t:ℝ) * ((N:ℝ) - t)) / (N:ℝ) ^ 2 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt hX.le]
    ring
  have hspos : 0 < s := by
    rw [hs]
    exact div_pos (by have := Real.sqrt_pos.mpr hX; linarith) hN'
  refine ⟨hspos, ?_, ?_⟩
  · have hu0 : 0 ≤ s * Real.sqrt ((N:ℝ) / t) := by positivity
    have hu2 : (s * Real.sqrt ((N:ℝ) / t)) ^ 2 = 4 * ((N:ℝ) - t) / N := by
      have htpos : (0:ℝ) < t := by linarith
      rw [mul_pow, hsq, Real.sq_sqrt (by positivity)]
      field_simp
    have hge : 1 ≤ (s * Real.sqrt ((N:ℝ) / t)) ^ 2 := by
      rw [hu2, le_div_iff₀ hN']
      nlinarith
    nlinarith
  · have hu0 : 0 ≤ s * Real.sqrt (N:ℝ) := by positivity
    have hu2 : (s * Real.sqrt (N:ℝ)) ^ 2 = 4 * ((t:ℝ) * ((N:ℝ) - t)) / N := by
      rw [mul_pow, hsq, Real.sq_sqrt hN'.le]
      field_simp
    have hge : 1 ≤ (s * Real.sqrt (N:ℝ)) ^ 2 := by
      rw [hu2, le_div_iff₀ hN']
      nlinarith
    nlinarith

end GwPaper.Qg

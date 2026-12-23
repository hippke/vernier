-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBBound
import GwExponent.Algebra.CircBH3
import GwExponent.Algebra.CircJcrit

/-!
# CANCEL Thm B in finite form (package `CircBWindow`)

Any arithmetic circuit `C` on the chirp variables (arbitrary constants, reuse, internal cancellation, non-multilinear
output) with `s` gates and formal degree `≤ D_max`, `σ > 0`, `Δ ≥ c σ` (`c > 0`), H2' (`h2Sum C j0 D_max ≤ N σ`),
window `[j0, D_max]` with `2 D_max + 54 ≤ 3 j0`, `D_max² ≤ m³` and window error `≤ c/2`: some window degree `j` has
`(c / (2 (D_max - j0 + 1)))² m⁶ ≤ (1 + C_0)² 144^{D_max} (D_max + 1)² λ_j N² (s + 2 m³ D_max)`.
At the corrected critical window `j0 = J_crit - 1` (`J_crit ≥ 25`, `J_crit ≤ h²`, `λ_j ≤ (h²/J)^{j+1-J}`):
`(c / (2 (D_max - J + 2)))² m⁶ ≤ (1 + C_0)² 144^{D_max} (D_max + 1)² (h²/J)^{D_max+1-J} N² (s + 2 m³ D_max)`.
Source: CANCEL.md sect. 3 Thm B and sect. 4 (pigeonhole over the window; `C_2^{2 D_max}` made explicit as
`144^{D_max} (1 + C_0)²`; the `2^{O(D)}` loss of the notes is `12^{D_max} (D_max + 1)`).

Proof plan.
1. `circB_window`: `circB_h3` (CircBH3) gives `c σ/2 ≤ ∑_{Icc j0 D_max} E|F_j|`; pigeonhole as in `circ_window`
   (CircWindow): `Finset.exists_le_of_sum_le` with the constant `c σ / (2 M)`, `M = D_max - j0 + 1`
   (`Nat.card_Icc`, `Nat.cast_sub`). At that `j`: `circB_degree_bound` (CircBBound; `hwin` at `j ≥ j0`),
   `h2Sum C j D_max ≤ h2Sum C j0 D_max` (sub-sum of nonnegative terms: `Finset.sum_le_sum_of_subset_of_nonneg`,
   `Icc j D_max ⊆ Icc j0 D_max`, `Real.sqrt_nonneg`, `1/D! ≥ 0`) `≤ N σ`. Divide by `σ > 0`; both sides `≥ 0`
   (the right side is `≥ c/(2M) > 0`), square (`pow_le_pow_left₀`), `(12^{D_max})² = 144^{D_max}`,
   `(√x)² = x` for `x = s + 2 m³ D_max ≥ 0` and `x = λ_j ≥ 0` (`lamJ_nonneg`), `(√λ_j/m³)² m⁶ = λ_j`.
2. `circB_window_crit`: step 1 with `j0 = J - 1`, cast `(J - 1 : ℕ) = J - 1` (`J ≥ 1`), `D_max - (J - 1) + 1 = D_max - J + 2`;
   at the chosen `j ∈ [J - 1, D_max]`: `lamJ_le_geom` and `pow_le_pow_right₀` (base `h²/J ≥ 1` from `J ≤ h²`),
   exactly as in `circ_window_crit` (CircWindow).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem circB_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) {c : ℝ} (hc : 0 < c)
    (hσ : 0 < nullVar (cubeFn C))
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C))
    {j0 Dmax : ℕ} (hj : j0 ≤ Dmax) (hdeg : (toPoly C).totalDegree ≤ Dmax)
    (hwin : 2 * Dmax + 54 ≤ 3 * j0) (hn : (Dmax : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) (herr : winErr m h j0 ≤ c / 2)
    {N : ℝ} (hH2 : h2Sum C j0 Dmax ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    ∃ j ∈ Icc j0 Dmax, (c / (2 * ((Dmax : ℝ) - j0 + 1))) ^ 2 * (m : ℝ) ^ 6 ≤
      (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * lamJ m h j * N ^ 2 *
        ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by
  have hσpos : 0 < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.mpr hσ
  have hj0r : (j0 : ℝ) ≤ Dmax := by exact_mod_cast hj
  have hM : (0 : ℝ) < (Dmax : ℝ) - j0 + 1 := by linarith
  have hcard : ((Icc j0 Dmax).card : ℝ) = (Dmax : ℝ) - j0 + 1 := by
    rw [Nat.card_Icc, Nat.cast_sub (show j0 ≤ Dmax + 1 by omega)]
    push_cast
    ring
  have hsum0 : c * Real.sqrt (nullVar (cubeFn C)) / 2 ≤
      ∑ j ∈ Icc j0 Dmax, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) :=
    circB_h3 m hm h C hdeg hgap herr
  have hsum : ∑ _j ∈ Icc j0 Dmax, c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((Dmax : ℝ) - j0 + 1)) ≤
      ∑ j ∈ Icc j0 Dmax, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hne : (Dmax : ℝ) - j0 + 1 ≠ 0 := ne_of_gt hM
    calc ((Dmax : ℝ) - j0 + 1) * (c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((Dmax : ℝ) - j0 + 1)))
        = c * Real.sqrt (nullVar (cubeFn C)) / 2 := by
          field_simp
      _ ≤ _ := hsum0
  obtain ⟨j, hjmem, hjle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_Icc.mpr hj) hsum
  refine ⟨j, hjmem, ?_⟩
  obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hjmem
  have hdegj := circB_degree_bound m hm h C (j := j) (Dmax := Dmax) hdeg (by omega) hn
  -- H2' restricted to the sub-window [j, Dmax] is at most the one on [j0, Dmax]
  have hH : h2Sum C j Dmax ≤ h2Sum C j0 Dmax := by
    unfold h2Sum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc hjl le_rfl
    · intro D _ _
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro A _
      exact Real.sqrt_nonneg _
  have hH' : h2Sum C j Dmax ≤ N * Real.sqrt (nullVar (cubeFn C)) := le_trans hH hH2
  -- the pigeonhole bound, with the degree bound at j
  set Q : ℝ := (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
    Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) with hQ
  have hQnn : 0 ≤ Q := by
    rw [hQ]
    have h1 : (0 : ℝ) ≤ 1 + 729 * (Cbox8 : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    positivity
  have hchain : c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((Dmax : ℝ) - j0 + 1)) ≤
      Q * h2Sum C j Dmax := by
    exact le_trans hjle hdegj
  have key1 : Real.sqrt (nullVar (cubeFn C)) * (c / (2 * ((Dmax : ℝ) - j0 + 1))) ≤
      Real.sqrt (nullVar (cubeFn C)) * (Q * N) := by
    calc Real.sqrt (nullVar (cubeFn C)) * (c / (2 * ((Dmax : ℝ) - j0 + 1)))
        = c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((Dmax : ℝ) - j0 + 1)) := by ring
      _ ≤ Q * h2Sum C j Dmax := hchain
      _ ≤ Q * (N * Real.sqrt (nullVar (cubeFn C))) := mul_le_mul_of_nonneg_left hH' hQnn
      _ = Real.sqrt (nullVar (cubeFn C)) * (Q * N) := by ring
  have key2 : c / (2 * ((Dmax : ℝ) - j0 + 1)) ≤ Q * N :=
    le_of_mul_le_mul_left key1 hσpos
  have hcnn : 0 ≤ c / (2 * ((Dmax : ℝ) - j0 + 1)) := by
    apply div_nonneg hc.le
    linarith
  have hsq := pow_le_pow_left₀ hcnn key2 2
  -- algebra: (Q N)^2 m^6 is the claimed right-hand side
  have hX : 0 ≤ (C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax := by positivity
  have hL : 0 ≤ lamJ m h j := lamJ_nonneg m h j
  have h144 : (144 : ℝ) ^ Dmax = (12 ^ Dmax) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmm : (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ 2 := by ring
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := by positivity
  have hQsq : (Q * N) ^ 2 * (m : ℝ) ^ 6 =
      (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * lamJ m h j * N ^ 2 *
        ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by
    rw [hQ, h144, hmm]
    have e1 := Real.sq_sqrt hX
    have e2 := Real.sq_sqrt hL
    simp only [mul_pow, div_pow]
    rw [e1, e2]
    field_simp
  calc (c / (2 * ((Dmax : ℝ) - j0 + 1))) ^ 2 * (m : ℝ) ^ 6
      ≤ (Q * N) ^ 2 * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := hQsq

theorem circB_window_crit (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) {c : ℝ} (hc : 0 < c)
    (hσ : 0 < nullVar (cubeFn C))
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C))
    (hJ : 25 ≤ Jcrit m h) (hJh : (Jcrit m h : ℝ) ≤ h ^ 2) {Dmax : ℕ} (hj : Jcrit m h - 1 ≤ Dmax)
    (hdeg : (toPoly C).totalDegree ≤ Dmax) (hwin : 2 * Dmax + 54 ≤ 3 * (Jcrit m h - 1))
    (hn : (Dmax : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) (herr : winErr m h (Jcrit m h - 1) ≤ c / 2)
    {N : ℝ} (hH2 : h2Sum C (Jcrit m h - 1) Dmax ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    (c / (2 * ((Dmax : ℝ) - Jcrit m h + 2))) ^ 2 * (m : ℝ) ^ 6 ≤
      (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 *
        (h ^ 2 / (Jcrit m h : ℝ)) ^ (Dmax + 1 - Jcrit m h) * N ^ 2 *
          ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by
  have hJ1 : 1 ≤ Jcrit m h := by omega
  have hJpos : (0 : ℝ) < (Jcrit m h : ℝ) := by exact_mod_cast (show 0 < Jcrit m h by omega)
  obtain ⟨j, hjmem, hmain⟩ := circB_window m hm h C hc hσ hgap hj hdeg hwin hn herr hH2
  obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hjmem
  have hcast : ((Jcrit m h - 1 : ℕ) : ℝ) = (Jcrit m h : ℝ) - 1 := by
    rw [Nat.cast_sub hJ1]
    simp
  rw [hcast] at hmain
  have hden : 2 * ((Dmax : ℝ) - ((Jcrit m h : ℝ) - 1) + 1) = 2 * ((Dmax : ℝ) - Jcrit m h + 2) := by
    ring
  rw [hden] at hmain
  have hJr : (1 : ℝ) ≤ h ^ 2 / (Jcrit m h : ℝ) := by
    rw [le_div_iff₀ hJpos]
    linarith
  have hpow : (h ^ 2 / (Jcrit m h : ℝ)) ^ (j + 1 - Jcrit m h) ≤
      (h ^ 2 / (Jcrit m h : ℝ)) ^ (Dmax + 1 - Jcrit m h) :=
    pow_le_pow_right₀ hJr (by omega)
  have hlam : lamJ m h j ≤ (h ^ 2 / (Jcrit m h : ℝ)) ^ (Dmax + 1 - Jcrit m h) :=
    le_trans (lamJ_le_geom hm h hJ1 hjl) hpow
  have hpos : 0 ≤ (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * N ^ 2 *
      ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by
    positivity
  refine le_trans hmain ?_
  calc (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * lamJ m h j * N ^ 2 *
        ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax)
      = ((1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * N ^ 2 *
          ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax)) * lamJ m h j := by ring
    _ ≤ ((1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 * N ^ 2 *
          ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax)) *
          (h ^ 2 / (Jcrit m h : ℝ)) ^ (Dmax + 1 - Jcrit m h) :=
        mul_le_mul_of_nonneg_left hlam hpos
    _ = (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ Dmax * ((Dmax : ℝ) + 1) ^ 2 *
          (h ^ 2 / (Jcrit m h : ℝ)) ^ (Dmax + 1 - Jcrit m h) * N ^ 2 *
          ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by ring

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgProgDefs

/-!
# The Cooley-Tukey splitting of the DFT (package `QgDftSplit`)

Statement. With `ω_M(k) = exp(-2πi k / 2^M)` and `DFT_M(z)(ℓ) = ∑_{i<2^M} z i · ω_M(i ℓ)`, for `ℓ < 2^m`:
* `DFT_{m+1}(z)(ℓ) = DFT_m(z ∘ (2·))(ℓ) + ω_{m+1}(ℓ) · DFT_m(z ∘ (2·+1))(ℓ)`;
* `DFT_{m+1}(z)(ℓ + 2^m) = DFT_m(z ∘ (2·))(ℓ) - ω_{m+1}(ℓ) · DFT_m(z ∘ (2·+1))(ℓ)`.
Also `ω_M(k) = cos(-2πk/2^M) + i sin(-2πk/2^M)`.

Source: Cooley & Tukey (1965); the quantum-search notes, sect. 2 ("an ordinary radix FFT").

Proof plan.
1. Split `range (2^{m+1})` into even and odd indices: `Finset.sum_range_succ_mul_comm`-free route:
   `∑_{i<2n} g i = ∑_{i<n} g (2i) + ∑_{i<n} g (2i+1)` (induction on `n`, `Finset.sum_range_succ`).
2. `ω_{m+1}(2iℓ) = ω_m(iℓ)` and `ω_{m+1}((2i+1)ℓ) = ω_{m+1}(ℓ) ω_m(iℓ)` (`Complex.exp_add`, `pow_succ`, `push_cast`,
   `ring_nf` in the exponent).
3. Second identity: `ω_m(i(ℓ + 2^m)) = ω_m(iℓ)` (`Complex.exp_int_mul_two_pi_mul_I`-type periodicity:
   `exp(-2πi · i) = 1`) and `ω_{m+1}(ℓ + 2^m) = -ω_{m+1}(ℓ)` (`exp(-πi) = -1`, `Complex.exp_pi_mul_I`).
4. Euler: `Complex.exp_mul_I`, `Complex.ofReal_cos`, `Complex.ofReal_sin` (the exponent is `I` times a real).
-/

namespace GwPaper.Qg

private lemma qgds_sum_split (g : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), g i = ∑ i ∈ Finset.range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma qgds_twid_add (M a b : ℕ) : twid M (a + b) = twid M a * twid M b := by
  unfold twid
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma qgds_twid_period (M j : ℕ) : twid M (j * 2 ^ M) = 1 := by
  unfold twid
  have h : (2 : ℂ) ^ M ≠ 0 := pow_ne_zero _ two_ne_zero
  have : -2 * (Real.pi : ℂ) * Complex.I * ((j * 2 ^ M : ℕ) : ℂ) / 2 ^ M = -((j : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    field_simp
  rw [this, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

private lemma qgds_twid_double (m k : ℕ) : twid (m + 1) (2 * k) = twid m k := by
  unfold twid
  congr 1
  push_cast
  rw [pow_succ]
  have h : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

private lemma qgds_twid_half (m : ℕ) : twid (m + 1) (2 ^ m) = -1 := by
  unfold twid
  have h : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have : -2 * (Real.pi : ℂ) * Complex.I * ((2 ^ m : ℕ) : ℂ) / 2 ^ (m + 1) = -(Real.pi * Complex.I) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem dft_split_lo (m : ℕ) (z : ℕ → ℂ) (ℓ : ℕ) :
    dft (m + 1) z ℓ = dft m (fun i => z (2 * i)) ℓ + twid (m + 1) ℓ * dft m (fun i => z (2 * i + 1)) ℓ := by
  unfold dft
  rw [pow_succ, mul_comm, qgds_sum_split, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [← qgds_twid_double m (i * ℓ)]
    congr 2
    ring
  · rw [← qgds_twid_double m (i * ℓ), show (2 * i + 1) * ℓ = ℓ + 2 * (i * ℓ) by ring, qgds_twid_add]
    ring

theorem dft_split_hi (m : ℕ) (z : ℕ → ℂ) (ℓ : ℕ) :
    dft (m + 1) z (ℓ + 2 ^ m) =
      dft m (fun i => z (2 * i)) ℓ - twid (m + 1) ℓ * dft m (fun i => z (2 * i + 1)) ℓ := by
  unfold dft
  rw [pow_succ, mul_comm, qgds_sum_split, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [show 2 * i * (ℓ + 2 ^ m) = 2 * (i * ℓ) + i * 2 ^ (m + 1) by ring,
      qgds_twid_add, qgds_twid_period, qgds_twid_double]
    ring
  · rw [show (2 * i + 1) * (ℓ + 2 ^ m) = ((ℓ + 2 * (i * ℓ)) + i * 2 ^ (m + 1)) + 2 ^ m by ring,
      qgds_twid_add (m + 1) (ℓ + 2 * (i * ℓ) + i * 2 ^ (m + 1)) (2 ^ m),
      qgds_twid_add (m + 1) (ℓ + 2 * (i * ℓ)) (i * 2 ^ (m + 1)),
      qgds_twid_add (m + 1) ℓ (2 * (i * ℓ)), qgds_twid_period, qgds_twid_double, qgds_twid_half]
    ring

theorem twid_eq (M k : ℕ) :
    twid M k = (Real.cos (-2 * Real.pi * k / 2 ^ M) : ℂ) + (Real.sin (-2 * Real.pi * k / 2 ^ M) : ℂ) * Complex.I := by
  unfold twid
  have : -2 * (Real.pi : ℂ) * Complex.I * k / 2 ^ M = ((-2 * Real.pi * k / 2 ^ M : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

end GwPaper.Qg

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtLowParams
import GwExponent.Algebra.AdtMidParams

/-!
# The coverage-cost theorem, asymptotic form (package `AdtAsymp`, ADT Cor 3.4)

Source: `ADT.md` Cor 3.4.

Statement (`coverage_cost_asymp`). For `a > 0` (`h = L^a`, **no** `a > 1/2`), `B ≥ 0`, `τ > 0`, `ε > 0` there are `δ > 0`
and `N0` such that for `m ≥ N0`, every `jhi` with `adtJ0 m ≤ jhi ≤ δ L`, every `N ∈ (0, n^B]`, every randomized oracle
program whose queried nodes are admissible (`QueryOK (adtJ0 m) jhi N`) and every lazy oracle family:
  `(1 - α0 - α1) n^{2-ε} ≤ E_r s_r + n`.
(The notes' `E_r s_r ≥ (1 - α0 - α1 - o(1)) n^{2-o(1)}`; the `+ n` is the input term `2n κ_low = n^{-1+o(1)}` moved to
the left.)

Proof plan (`n = m³`).
* `low_params ha hτ hε` and `mid_params ha hB hτ hε`; `N0 = max` of both and `2`; `hPow a m > 0` for `m ≥ 2`
  (`Real.log` of `m³ > 1`, `Real.rpow_pos_of_pos`); `24 ≤ adtJ0 m` (`le_max_left`).
* `coverage_cost_chirp` with `j0 = adtJ0 m`; `kappaMid_mono_N` (`N ≤ n^B`) and the two parameter bounds:
  `1 - α0 - α1 ≤ m^{-6} ∑_r ρ_r (s_r n^ε/4 + (s_r + 2n) n^ε/4) ≤ n^ε (E s + n)/n²` (`hρ0`, `hρ1`, `kappa*_nonneg`).
* Multiply by `n^{2-ε}/1` : `n² = (m:ℝ)^6`, `Real.rpow_sub`, `Real.rpow_natCast`; if `1 - α0 - α1 < 0` the claim is
  trivial since the right side is `≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- **ADT Cor 3.4.** -/
theorem coverage_cost_asymp {a B τ ε : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ jhi : ℕ, adtJ0 m ≤ jhi →
      (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → ∀ N : ℝ, 0 < N → N ≤ ((m : ℝ) ^ 3) ^ B →
      ∀ {R : Type} [Fintype R] (ρ : R → ℝ), (∀ r, 0 ≤ ρ r) → ∑ r, ρ r = 1 →
      ∀ (A : R → OProg (CIdx m)) (aO : Label m → ((CIdx m → Bool) → ℝ) → ℝ),
      (∀ θ f, |shift (chirpMean m (hPow a m)) f θ| ≤ τ * Real.sqrt (nullVar f) → aO θ f = e0Q f) →
      (∀ r, ∀ q ∈ (A r).nullQueries [], QueryOK (adtJ0 m) jhi N q.1 q.2) →
      ∀ α0 α1 : ℝ, accProbO ρ A e0Q ≤ α0 → eθ (fun θ => 1 - accProbO ρ A (aO θ)) ≤ α1 →
      (1 - α0 - α1) * ((m : ℝ) ^ 3) ^ (2 - ε) ≤ (∑ r, ρ r * ((A r).nullSize : ℝ)) + (m : ℝ) ^ 3 := by
  obtain ⟨δ, hδ, N0mid, hmid⟩ := mid_params ha hB hτ hε
  obtain ⟨N0low, hlow⟩ := low_params ha hτ hε
  refine ⟨δ, hδ, max (max N0mid N0low) 2, ?_⟩
  intro m hm jhi hjA hjB N hN hNB R instR ρ hρ0 hρ1 A aO haO hQ α0 α1 hα0 hα1
  -- indices and bounds on m
  have hm2 : 2 ≤ m := le_trans (le_max_right _ 2) hm
  have hmid_m : N0mid ≤ m := le_trans (le_trans (le_max_left N0mid N0low) (le_max_left _ 2)) hm
  have hlow_m : N0low ≤ m := le_trans (le_trans (le_max_right N0mid N0low) (le_max_left _ 2)) hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn1 : (1 : ℝ) < (m : ℝ) ^ 3 := one_lt_pow₀ hm1 (by norm_num)
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hL : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hn1
  have hh : 0 < hPow a m := Real.rpow_pos_of_pos hL a
  have hτ' : 0 < τ := hτ
  have hKnn : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  have hj0 : 24 ≤ adtJ0 m := le_max_left _ _
  -- the two parameter bounds
  have hmid' : kappaMid (729 * (Cbox8 : ℝ)) τ N (hPow a m) (adtJ0 m) jhi ≤ ((m : ℝ) ^ 3) ^ ε / 4 :=
    le_trans (kappaMid_mono_N hKnn hτ hN hNB hh hjA) (hmid m hmid_m jhi hjA hjB)
  have hlow' : kappaLow (729 * (Cbox8 : ℝ)) (hPow a m) τ (adtJ0 m) ≤ ((m : ℝ) ^ 3) ^ ε / 4 :=
    hlow m hlow_m
  -- the chirp coverage inequality
  have hchirp := coverage_cost_chirp m (by omega) hh hτ hN hj0 hjA aO haO ρ hρ0 hρ1 A hQ hα0 hα1
  set X : ℝ := ((m : ℝ) ^ 3) ^ ε with hX
  have hP : 0 < X := Real.rpow_pos_of_pos hn0 ε
  set c : ℝ := 2 * (m : ℝ) ^ 3 with hc
  -- the RHS of the chirp bound is at most X/2 (E + m^3)
  have hstep : ∑ r, ρ r * (((A r).nullSize : ℝ) * kappaMid (729 * (Cbox8 : ℝ)) τ N (hPow a m) (adtJ0 m) jhi +
      (((A r).nullSize : ℝ) + c) * kappaLow (729 * (Cbox8 : ℝ)) (hPow a m) τ (adtJ0 m))
      ≤ ∑ r, ρ r * (((A r).nullSize : ℝ) * (X / 4) + (((A r).nullSize : ℝ) + c) * (X / 4)) := by
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (hρ0 r)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hmid' (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left hlow' (by positivity)
  have hcalc : ∑ r, ρ r * (((A r).nullSize : ℝ) * (X / 4) + (((A r).nullSize : ℝ) + c) * (X / 4))
      = X / 2 * (∑ r, ρ r * ((A r).nullSize : ℝ)) + X / 2 * ((m : ℝ) ^ 3) := by
    have h1 : ∑ r, ρ r * (((A r).nullSize : ℝ) * (X / 4) + (((A r).nullSize : ℝ) + c) * (X / 4))
        = ∑ r, (X / 2 * (ρ r * ((A r).nullSize : ℝ)) + X / 2 * ((m : ℝ) ^ 3) * ρ r) :=
      Finset.sum_congr rfl (fun r _ => by rw [hc]; ring)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hρ1]
    ring
  -- the target
  have hE0 : 0 ≤ ∑ r, ρ r * ((A r).nullSize : ℝ) :=
    Finset.sum_nonneg (fun r _ => mul_nonneg (hρ0 r) (Nat.cast_nonneg _))
  have hsum : (1 - α0 - α1) * ((m : ℝ) ^ 3) ^ (2 - ε)
      = (1 - α0 - α1) * ((m : ℝ) ^ 6) / X := by
    rw [Real.rpow_sub hn0, Real.rpow_two, hX, show ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 by ring]
    ring
  rw [hsum, div_le_iff₀ hP]
  have hcombined : (1 - α0 - α1) * (m : ℝ) ^ 6 ≤ X / 2 * ((∑ r, ρ r * ((A r).nullSize : ℝ)) + (m : ℝ) ^ 3) := by
    linarith
  nlinarith [mul_nonneg hP.le (add_nonneg hE0 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3))]

end GwExponent.Algebra

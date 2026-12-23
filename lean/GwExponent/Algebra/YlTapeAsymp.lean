-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeRand
import GwExponent.Algebra.YlAsympAux

/-!
# One-tape machines with polylogarithmic state need `n^{2-o(1)}` steps (package `YlTapeAsymp`)

Source: LOCALITY.md sect. 1: "For a polylogarithmic internal state the result is `n^{2-o(1)}`. Packing a polylog
number of input signs per site changes only logs."

Statement (`yl_tape_asymp`). Fix `0 < Δ ≤ 1`, `a > 0` (`h = (log n)^a`, `hPow a m`), `b ≥ 0`, `ε > 0`. There is `N0`
such that for `m ≥ N0` (`n = m³`), every randomised one-tape machine (finite mixture of halting machines) with
`log₂|St| ≤ (log n)^b`, at most `(log n)^b` input signs per cell and average gap `≥ Δ` on the chirp has
`n^{2-ε} ≤ ∑_ω r_ω E₀ W_ω`. (A deterministic machine is the case `Ω = Unit`.)

Proof plan (`L = log n`, `h = L^a`).
1. `D := max 1 ⌊L^b⌋₊`; every cell has at most `D` signs (`Nat.le_floor`, `le_max_right`), `1 ≤ D ≤ 2 L^b` once `L ≥ 1`
   (`Nat.floor_le`).
2. Constant `c₀ = (Δ/2) ylTapeC(Δ/2) > 0`. From `yl_polylog_le` (several applications, take the max of the `N0`'s):
   `2 L^b · L^{4a} ≤ (Δ/2)²/14400 · n` and `L^{6a} ≤ rereadC(Δ/6)/4 · n` (exponent `ε = 1`; `yl_hPow_pow` turns
   `h^4, h^6, h^10` into powers of `L`), and `(4/c₀) L^{2b + 10a} ≤ n^ε`.
3. `yl_tape_rand` gives `c₀ n²/(D h¹⁰) ≤ (log₂|St| + 1) E` with `E = ∑ r_ω E₀W_ω ≥ 0`; `log₂|St| + 1 ≤ 2 L^b`
   (`L ≥ 1`, `L^b ≥ 1`: `Real.one_le_rpow`), `D ≤ 2 L^b`, so `c₀ n² ≤ 4 L^{2b} h¹⁰ E = 4 L^{2b+10a} E ≤ c₀ n^ε E`
   (`Real.rpow_add`), i.e. `n^{2-ε} ≤ E` (`Real.rpow_sub`, `Real.rpow_natCast`, `n² = (m³)^2`, `div_le_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `rereadC` is positive at a positive argument. -/
private lemma yl_rereadC_pos {x : ℝ} (hx : 0 < x) : 0 < rereadC x := by
  unfold rereadC
  have : 0 < min (x ^ 2 / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
  positivity

theorem yl_tape_asymp {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ {St Γ Ω : Type} [Fintype St] [DecidableEq St] [Fintype Ω] (r : Ω → ℝ), (∀ ω, 0 ≤ r ω) →
        ∑ ω, r ω = 1 → ∀ (M : Ω → YlTape (CIdx m) St Γ), (∀ ω, (M ω).Halts) →
        (∀ ω p, ((univ.filter (fun j => (M ω).pos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
        Real.logb 2 (Fintype.card St) ≤ Real.log ((m : ℝ) ^ 3) ^ b →
        Δ ≤ ∑ ω, r ω * (mixExpect (chirpMean m (hPow a m)) (M ω).acc - expect nullLaw (M ω).acc) →
          ((m : ℝ) ^ 3) ^ (2 - ε) ≤ ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
  set Δ' : ℝ := Δ / 2 with hΔ'
  have hΔ'0 : 0 < Δ' := by positivity
  set R : ℝ := rereadC (Δ' / 3) with hR
  have hR0 : 0 < R := yl_rereadC_pos (by positivity)
  set c₀ : ℝ := Δ' * ylTapeC Δ' with hc₀
  have hC0 : 0 < ylTapeC Δ' := by unfold ylTapeC; positivity
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨N1, hN1⟩ := yl_polylog_le (A := b + 4 * a) (ε := 1) (K := 14400 / Δ' ^ 2) (by positivity)
    one_pos (by positivity)
  obtain ⟨N2, hN2⟩ := yl_polylog_le (A := 6 * a) (ε := 1) (K := 4 / R) (by positivity) one_pos
    (by positivity)
  obtain ⟨N3, hN3⟩ := yl_polylog_le (A := 2 * b + 10 * a) (ε := ε) (K := 2 / c₀) (by positivity) hε
    (by positivity)
  refine ⟨max N1 (max N2 N3), fun m hm St Γ Ω _ _ _ r hr0 hr1 M hM hdens hSt hgap => ?_⟩
  have hm1 := hN1 m (le_trans (le_max_left _ _) hm)
  have hm2 := hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hm3 := hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  obtain ⟨hL1, hP1⟩ := hm1
  obtain ⟨-, hP2⟩ := hm2
  obtain ⟨-, hP3⟩ := hm3
  set n : ℝ := (m : ℝ) ^ 3 with hn
  set L : ℝ := Real.log n with hL
  have hL0 : 0 ≤ L := by linarith
  have hLb : 1 ≤ L ^ b := Real.one_le_rpow hL1 hb
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [hL, hn] at hL1; linarith
    · exact h0
  have hnpos : 0 < n := by rw [hn]; positivity
  -- the density bound
  set D : ℕ := max 1 ⌊L ^ b⌋₊ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDle : (D : ℝ) ≤ L ^ b := by
    rw [hD, Nat.cast_max]
    exact max_le (by simpa using hLb) (Nat.floor_le (by positivity))
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hdens' : ∀ ω, (M ω).DensityLe D := by
    intro ω p
    exact le_trans (Nat.le_floor (hdens ω p)) (le_max_right _ _)
  set h : ℝ := hPow a m with hh
  have hh1 : 1 ≤ h := yl_hPow_ge_one ha.le m hL1
  have hpow : ∀ k : ℕ, h ^ k = L ^ (a * k) := fun k => yl_hPow_pow a m k hL0
  -- size conditions
  have hLA : L ^ (b + 4 * a) = L ^ b * h ^ 4 := by
    rw [Real.rpow_add (by linarith), hpow 4]; congr 2; push_cast; ring
  have hDh : (D : ℝ) * h ^ 4 ≤ Δ' ^ 2 / 14400 * n := by
    have h4 : 0 ≤ h ^ 4 := by positivity
    have : (D : ℝ) * h ^ 4 ≤ L ^ (b + 4 * a) := by
      rw [hLA]; exact mul_le_mul_of_nonneg_right hDle h4
    have h5 : 14400 / Δ' ^ 2 * L ^ (b + 4 * a) ≤ n ^ (1 : ℝ) := hP1
    rw [Real.rpow_one] at h5
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    nlinarith
  have hh6 : h ^ 6 ≤ R / 4 * n := by
    have h5 : 4 / R * L ^ (6 * a) ≤ n ^ (1 : ℝ) := hP2
    rw [Real.rpow_one] at h5
    have e : h ^ 6 = L ^ (6 * a) := by rw [hpow 6]; congr 1; push_cast; ring
    rw [e]
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    nlinarith
  have hrand := yl_tape_rand hΔ hΔ1 m hm_pos h hh1 D hD1 hDh hh6 r hr0 hr1 M hM hdens' hgap
  -- nonnegativity of the expectation
  have hE0 : 0 ≤ ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
    refine Finset.sum_nonneg fun ω _ => mul_nonneg (hr0 ω) ?_
    unfold GwExponent.Streaming.expect
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (nullLaw_isProb.1 x) (Nat.cast_nonneg _)
  set E := ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) with hE
  have hSt1 : Real.logb 2 (Fintype.card St) + 1 ≤ 2 * L ^ b := by linarith
  have hHD : (D : ℝ) * h ^ 10 ≤ L ^ b * L ^ (10 * a) := by
    have e : h ^ 10 = L ^ (a * (10 : ℕ)) := hpow 10
    have e2 : L ^ (a * (10 : ℕ)) = L ^ (10 * a) := by congr 1; push_cast; ring
    rw [e, e2]
    exact mul_le_mul hDle le_rfl (by positivity) (by positivity)
  have hDh10 : 0 < (D : ℝ) * h ^ 10 := by positivity
  -- from the one-tape bound: c₀ n² ≤ (S+1) E D h^10
  have h1 : c₀ * n ^ 2 ≤ (Real.logb 2 (Fintype.card St) + 1) * E * ((D : ℝ) * h ^ 10) := by
    have := hrand
    rw [div_le_iff₀ hDh10] at this
    simpa [hc₀, hΔ', mul_assoc, mul_comm, mul_left_comm] using this
  have h2 : c₀ * n ^ 2 ≤ 2 * L ^ b * E * (L ^ b * L ^ (10 * a)) := by
    refine h1.trans ?_
    have hS0 : 0 ≤ Real.logb 2 (Fintype.card St) + 1 := by
      obtain ⟨ω0⟩ : Nonempty Ω := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        simp at hr1
      have hcard : 1 ≤ Fintype.card St := Fintype.card_pos_iff.mpr ⟨(M ω0).q0⟩
      have : 0 ≤ Real.logb 2 (Fintype.card St) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard)
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hSt1 hE0) hHD hDh10.le (by positivity)
  have e3 : L ^ b * L ^ b * L ^ (10 * a) = L ^ (2 * b + 10 * a) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  have h3 : 2 / c₀ * L ^ (2 * b + 10 * a) ≤ n ^ ε := hP3
  have h4 : c₀ * n ^ 2 ≤ c₀ * (n ^ ε * E) := by
    refine h2.trans ?_
    have : 2 * L ^ b * E * (L ^ b * L ^ (10 * a)) = 2 * L ^ (2 * b + 10 * a) * E := by
      rw [← e3]; ring
    rw [this]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀0] at h3
    nlinarith
  have h5 : n ^ 2 ≤ n ^ ε * E := le_of_mul_le_mul_left h4 hc₀0
  rw [Real.rpow_sub hnpos, Real.rpow_two, div_le_iff₀ (Real.rpow_pos_of_pos hnpos ε)]
  linarith

end GwExponent.Algebra

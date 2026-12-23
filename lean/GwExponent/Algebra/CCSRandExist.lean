-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSAddr
import GwExponent.Algebra.CCSChernoff
import GwExponent.Algebra.CCSUnion
import GwExponent.Algebra.ValChirpBasics

/-!
# Some colouring of the times satisfies (G_η) for the chirp (package `CCSRandExist`)

* `chirp_pair_abs_le`: `|∑_q μ_θ(l,q) μ_θ'(l,q)| ≤ h²/m³` (`m ≥ 1`).
* `ccs_rand_exists`: for `m ≥ 1`, `h ≠ 0`, `2 m³ ≤ 2^e` and `etaRnd m d ≤ 2`, there is a colouring
  `col : Fin (m³) → Fin (2^d)` such that `GEta (chirpMean m h) (colAddr m col e) d e (etaRnd m d) (h²)`.

Source: CCSPREAD Prop 3.2 (random colourings), with the second-moment Chernoff bound `count_tail` instead of
Hoeffding: the resulting `η = √(4 D log(4 D N²)/n)` is about `2√2/√D` times the notes'
`D √(log(2DN²)/(2n))`, so smaller for `D > 8`.

Proof plan.
* `chirp_pair_abs_le`: `chirpMean`, `Fin.sum_univ_two`; the sum is `(h²/n)(cos φ cos φ' + sin φ sin φ') =
  (h²/n) cos(φ - φ')` (`Real.cos_sub`), `|cos| ≤ 1` (`Real.abs_cos_le_one`); `(h/√n)² = h²/n`
  (`div_pow`, `Real.sq_sqrt`); `n = m³ > 0`.
* `ccs_rand_exists`: put `n = m³`, `D = 2^d`, `B = h²/n > 0`, `η = etaRnd m d`, `t = η h²`.
  Bad events indexed by `κ = Label m × Label m × Fin (2^d)`: `P (θ, θ', c) col := t ≤ |devSum c (g θ θ') col|`
  with `g θ θ' l = ∑_q μ_θ(l,q) μ_θ'(l,q)`.
  - `count_tail` (with `t ≤ 2 n B ⇔ η ≤ 2`) bounds each count by `2 exp(-t²/(4 n D B²)) D^n`; and
    `t²/(4 n D B²) = η² n/(4D) = log(4 D m¹²)` (`etaRnd`, `Real.sq_sqrt` with the radicand `≥ 0`:
    `Real.log_nonneg` since `4 D m¹² ≥ 1`), so each count is `≤ 2 D^n / (4 D m¹²)` (`Real.exp_neg`, `Real.exp_log`).
  - `card κ = m¹² D` (`Fintype.card_prod`, `card_label`, `Fintype.card_fin`), so the total is `≤ D^n / 2 < D^n`
    (`Finset.sum_le_sum`, `Finset.sum_const`).
  - `exists_good_col` gives `col` with `|devSum c (g θ θ') col| < t` for all triples; for `c < 2^d`, rewrite the
    (G_η) quantity with `dev_colAddr` (`2 m³ ≤ 2^e`) and conclude (`le_of_lt`, `not_le`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem chirp_pair_abs_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ θ' : Label m) (l : Fin (m ^ 3)) :
    |∑ q : Fin 2, chirpMean m h θ (l, q) * chirpMean m h θ' (l, q)| ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have h2 : (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    rw [div_pow, Real.sq_sqrt hn.le]
  have hsum : ∑ q : Fin 2, chirpMean m h θ (l, q) * chirpMean m h θ' (l, q)
      = h ^ 2 / (m : ℝ) ^ 3 * Real.cos (cphase m θ l - cphase m θ' l) := by
    rw [Real.cos_sub]
    simp only [chirpMean, Fin.sum_univ_two]
    simp
    linear_combination (Real.cos (cphase m θ l) * Real.cos (cphase m θ' l)
      + Real.sin (cphase m θ l) * Real.sin (cphase m θ' l)) * h2
  rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / (m : ℝ) ^ 3)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem ccs_rand_exists (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) (d : ℕ) {e : ℕ} (he : 2 * m ^ 3 ≤ 2 ^ e)
    (hη : etaRnd m d ≤ 2) :
    ∃ col : Fin (m ^ 3) → Fin (2 ^ d), GEta (chirpMean m h) (colAddr m col e) d e (etaRnd m d) (h ^ 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnN : 0 < m ^ 3 := pow_pos (by omega) 3
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmpos 3
  have hDN : 0 < 2 ^ d := by positivity
  have hD : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hh2 : 0 < h ^ 2 := by positivity
  have hB : 0 < h ^ 2 / (m : ℝ) ^ 3 := div_pos hh2 hn
  have hη0 : 0 ≤ etaRnd m d := by unfold etaRnd; positivity
  -- the Chernoff exponent: η² n / (4D) = log (4 D m¹²)
  have hX1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12 := by
    have := one_le_pow₀ (n := 12) hm1
    nlinarith
  have hη2 : etaRnd m d ^ 2 = 4 * (2 : ℝ) ^ d * Real.log (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12) / (m : ℝ) ^ 3 := by
    unfold etaRnd
    rw [Real.sq_sqrt]
    exact div_nonneg (by have := Real.log_nonneg hX1; positivity) hn.le
  -- one count: at most `2 X⁻¹ D^n` colourings are bad for a fixed triple (θ, θ', c)
  have hcount : ∀ (θ θ' : Label m) (c : Fin (2 ^ d)),
      ((Finset.univ.filter (fun col : Fin (m ^ 3) → Fin (2 ^ d) =>
        etaRnd m d * h ^ 2 ≤ |devSum c (fun l => ∑ q : Fin 2, chirpMean m h θ (l, q) * chirpMean m h θ' (l, q))
          col|)).card : ℝ)
        ≤ 2 * (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12)⁻¹ * ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) := by
    intro θ θ' c
    have ht : etaRnd m d * h ^ 2 ≤ 2 * ((m ^ 3 : ℕ) : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
      have e2 : 2 * ((m ^ 3 : ℕ) : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) = 2 * h ^ 2 := by
        push_cast; field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right hη (sq_nonneg h) |>.trans_eq' (by ring)
    have := count_tail (n := m ^ 3) (D := 2 ^ d) (B := h ^ 2 / (m : ℝ) ^ 3) (t := etaRnd m d * h ^ 2)
      hnN hDN c (fun l => ∑ q : Fin 2, chirpMean m h θ (l, q) * chirpMean m h θ' (l, q)) hB
      (fun l => chirp_pair_abs_le m hm h θ θ' l) (mul_nonneg hη0 (sq_nonneg h)) ht
    have hexp : -(etaRnd m d * h ^ 2) ^ 2 / (4 * ((m ^ 3 : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ^ 2)
        = -Real.log (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12) := by
      rw [mul_pow, hη2]
      push_cast
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (by linarith)] at this
    push_cast at this ⊢
    exact this
  -- union bound: the total count is `m¹² D · 2 D^n / (4 D m¹²) = D^n / 2 < D^n`
  have hsum : ∑ k : Label m × Label m × Fin (2 ^ d),
      ((Finset.univ.filter (fun col : Fin (m ^ 3) → Fin (2 ^ d) =>
        etaRnd m d * h ^ 2 ≤ |devSum k.2.2 (fun l => ∑ q : Fin 2, chirpMean m h k.1 (l, q) * chirpMean m h k.2.1 (l, q))
          col|)).card : ℝ) < ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) := by
    calc ∑ k : Label m × Label m × Fin (2 ^ d),
          ((Finset.univ.filter (fun col : Fin (m ^ 3) → Fin (2 ^ d) =>
            etaRnd m d * h ^ 2 ≤ |devSum k.2.2 (fun l => ∑ q : Fin 2, chirpMean m h k.1 (l, q) * chirpMean m h k.2.1 (l, q))
              col|)).card : ℝ)
        ≤ ∑ k : Label m × Label m × Fin (2 ^ d),
            2 * (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12)⁻¹ * ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) :=
          Finset.sum_le_sum (fun k _ => hcount k.1 k.2.1 k.2.2)
      _ = ((m : ℝ) ^ 12 * (2 : ℝ) ^ d) * (2 * (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12)⁻¹ * ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
      _ = ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) / 2 := by
          push_cast
          field_simp
          ring
      _ < ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) := by
          have : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) ^ (m ^ 3) := by positivity
          linarith
  obtain ⟨col, hcol⟩ := exists_good_col
    (fun (k : Label m × Label m × Fin (2 ^ d)) (col : Fin (m ^ 3) → Fin (2 ^ d)) =>
      etaRnd m d * h ^ 2 ≤ |devSum k.2.2 (fun l => ∑ q : Fin 2, chirpMean m h k.1 (l, q) * chirpMean m h k.2.1 (l, q))
        col|) hsum
  refine ⟨col, ?_⟩
  unfold GEta
  intro θ θ' c hc
  have hnot := hcol (θ, θ', ⟨c, hc⟩)
  simp only [not_le] at hnot
  rw [dev_colAddr m d col he (chirpMean m h θ) (chirpMean m h θ') c hc]
  exact le_of_lt hnot

end GwExponent.Algebra

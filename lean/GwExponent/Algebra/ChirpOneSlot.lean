-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs
import GwExponent.Streaming.LargeSieve

/-!
# One-slot bound for the chirp ensemble (package `ChirpOneSlot`)

`‖μ_θ‖² = h²`, `|μ_{θ,i}| ≤ |h|/√n`, and the one-slot estimate behind ORDERED.md (2):
`E_θ ⟨μ_θ, a⟩² ≤ 260 (h²/m) ‖a‖²`  (`n = m³`).

Source: ORDERED.md sect. 1, estimate (2) ("first phase coordinate alone"); LOWER.md Prop. 1.1 uses it.

Proof plan (copy the structure of `Streaming/ChirpLambda.lean`, theorem `chirp_lambda`, but with the
**first** label coordinate `i ∈ Fin m` as the large-sieve frequency and no truncation).
1. `⟨μ_θ, a⟩ = (h/√n) Re ∑_l c_l e^{iφ_l}` with `c_l = a_{l,0} - i a_{l,1}` (`Complex.exp_re`,
   `Complex.mul_re`; cf. `chirp_re_term` in ChirpLambda), so `⟨μ_θ,a⟩² ≤ (h²/n) |∑_l c_l e^{iφ_l}|²`.
2. For fixed `(j, k)` put `c'_l = c_l e^{2πi (j t_l² + k t_l³)/16}` (`‖c'_l‖ = ‖c_l‖`); the remaining phase is
   `2π i y_l` with `y_l = t_l/16`, `|y_l| ≤ 1/32 ≤ 1/4` and `|y_l - y_l'| ≥ 1/(16 n)` for `l ≠ l'`
   (gap lemma as `chirp_ctime_gap` in ChirpLambda, which is private: re-prove it, 10 lines).
3. `large_sieve` (`Streaming/LargeSieve.lean`) with `L = m³`, `n := m`, `δ = 1/(16 m³)`:
   `∑_{i<m} |…|² ≤ (4m + 256 m³) ‖c‖²`. Divide by `m`, average over `(j,k)`, use `‖c‖² = ‖a‖²`:
   `E ≤ (h²/m³)(4 + 256 m²) ‖a‖² ≤ 260 h²/m ‖a‖²` (`m³ ≥ m`).
4. Card of `Label m` is `m · m² · m³` (`Fintype.card_prod`, `Fintype.card_fin`); split the average with
   `Fintype.sum_prod_type`.
`chirp_normSq`: `cos² + sin² = 1` per time (`Real.cos_sq_add_sin_sq`), `Fintype.sum_prod_type`,
`Fin.sum_univ_two`, `Real.sq_sqrt`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Helpers (private copies of the ChirpLambda facts) -/

/-- Sample times lie in `[-1/2, 1/2]`. -/
private lemma oneSlot_ctime_abs_le {m : ℕ} (hm : 0 < m) (l : Fin (m ^ 3)) : |ctime m l| ≤ 1 / 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hl : ((l : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have h1 : (l : ℕ) + 1 ≤ m ^ 3 := l.isLt
    exact_mod_cast h1
  have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := by positivity
  rw [abs_le]
  unfold ctime
  constructor
  · have : 0 ≤ (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 := by positivity
    linarith
  · have : (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 ≤ 1 := by
      rw [div_le_one hn]; linarith
    linarith

/-- Distinct sample times differ by at least `1/n`, `n = m³`. -/
private lemma oneSlot_ctime_gap {m : ℕ} (hm : 0 < m) {l l' : Fin (m ^ 3)} (hne : l ≠ l') :
    1 / (m : ℝ) ^ 3 ≤ |ctime m l - ctime m l'| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have h1 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)| := by
    have hv' : (l : ℕ) ≠ (l' : ℕ) := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv' with h | h
    · have : ((l : ℕ) : ℝ) + 1 ≤ ((l' : ℕ) : ℝ) := by exact_mod_cast h
      rcases abs_cases (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    · have : ((l' : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast h
      rcases abs_cases (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hid : ctime m l - ctime m l' = (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) / (m : ℝ) ^ 3 := by
    unfold ctime; ring
  rw [hid, abs_div, abs_of_pos hn]
  gcongr

/-- Real part of a rotated coefficient `(a₀ - i a₁) e^{iφ}`. -/
private lemma oneSlot_re_term (a0 a1 φ : ℝ) :
    ((a0 - a1 * Complex.I) * Complex.exp (φ * Complex.I)).re = a0 * Real.cos φ + a1 * Real.sin φ := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The squared real part is at most the squared modulus. -/
private lemma oneSlot_re_sq_le (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [mul_self_nonneg z.im]

/-! ### The three statements -/

theorem chirp_normSq (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) :
    ∑ i, chirpMean m h θ i ^ 2 = h ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hx : (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    rw [div_pow, Real.sq_sqrt hn.le]
  -- one time: the two quadrature coordinates carry `h²/n` together
  have key : ∀ l : Fin (m ^ 3), ∑ j : Fin 2, chirpMean m h θ (l, j) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    intro l
    rw [Fin.sum_univ_two]
    have hc := Real.cos_sq_add_sin_sq (cphase m θ l)
    simp [chirpMean]
    linear_combination (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * hc + hx
  rw [Fintype.sum_prod_type]
  simp only [key]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem chirp_abs_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (i : CIdx m) :
    |chirpMean m h θ i| ≤ |h| / Real.sqrt ((m : ℝ) ^ 3) := by
  unfold chirpMean
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : |(if i.2 = 0 then Real.cos (cphase m θ i.1) else Real.sin (cphase m θ i.1))| ≤ 1 := by
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  exact mul_le_of_le_one_right (by positivity) hb

theorem chirp_oneSlot (m : ℕ) (hm : 1 ≤ m) (h : ℝ) : OneSlot (chirpMean m h) (260 * h ^ 2 / m) := by
  intro a
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmR1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  -- complex coefficients and the complex sums `Z θ` over all sample times
  let c : Fin (m ^ 3) → ℂ := fun l => ((a (l, 0) : ℝ) : ℂ) - ((a (l, 1) : ℝ) : ℂ) * Complex.I
  let Z : Label m → ℂ := fun θ =>
    ∑ l : Fin (m ^ 3), c l * Complex.exp (((cphase m θ l : ℝ) : ℂ) * Complex.I)
  have hZre : ∀ θ : Label m, (Z θ).re = ∑ l : Fin (m ^ 3),
      (a (l, 0) * Real.cos (cphase m θ l) + a (l, 1) * Real.sin (cphase m θ l)) := by
    intro θ
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun l _ => oneSlot_re_term _ _ _)
  have hsumθ : ∀ θ : Label m, ∑ i, chirpMean m h θ i * a i =
      h / Real.sqrt ((m : ℝ) ^ 3) * (Z θ).re := by
    intro θ
    rw [hZre, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Fin.sum_univ_two]
    simp [chirpMean]
    ring
  have hT : ∀ θ : Label m, (∑ i, chirpMean m h θ i * a i) ^ 2 =
      h ^ 2 / (m : ℝ) ^ 3 * (Z θ).re ^ 2 := by
    intro θ
    rw [hsumθ, mul_pow, div_pow, Real.sq_sqrt hn.le]
  have hsumT : ∑ θ : Label m, (∑ i, chirpMean m h θ i * a i) ^ 2 ≤
      h ^ 2 / (m : ℝ) ^ 3 * ∑ θ : Label m, ‖Z θ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun θ _ => ?_)
    rw [hT θ]
    exact mul_le_mul_of_nonneg_left (oneSlot_re_sq_le _) (by positivity)
  -- total coefficient mass
  have hcS : ∑ l : Fin (m ^ 3), ‖c l‖ ^ 2 = ∑ x : CIdx m, a x ^ 2 := by
    have hc2 : ∀ l, ‖c l‖ ^ 2 = a (l, 0) ^ 2 + a (l, 1) ^ 2 := by
      intro l
      simp only [c]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [hc2]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  -- for fixed `(j, k)` the large sieve over the first coordinate `i`
  have hsieve : ∀ (j : Fin (m ^ 2)) (k : Fin (m ^ 3)),
      ∑ i : Fin m, ‖Z (i, j, k)‖ ^ 2 ≤
        (4 * (m : ℝ) + 256 * (m : ℝ) ^ 3) * ∑ x : CIdx m, a x ^ 2 := by
    intro j k
    -- the absorbed phase `2π (j t² + k t³)/16` and the separated nodes `y_l = t_l/16`
    let g : Fin (m ^ 3) → ℂ := fun l => c l * Complex.exp
      (((2 * Real.pi * (((j : ℕ) : ℝ) * ctime m l ^ 2 + ((k : ℕ) : ℝ) * ctime m l ^ 3) / 16 : ℝ) : ℂ)
        * Complex.I)
    have hδ : (0 : ℝ) < 1 / (16 * (m : ℝ) ^ 3) := by positivity
    have hy : ∀ l : Fin (m ^ 3), |ctime m l / 16| ≤ 1 / 4 := by
      intro l
      have h1 := oneSlot_ctime_abs_le hm0 l
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num)]
      linarith
    have hsep : ∀ l l' : Fin (m ^ 3), l ≠ l' →
        1 / (16 * (m : ℝ) ^ 3) ≤ |ctime m l / 16 - ctime m l' / 16| := by
      intro l l' hne
      have hg := oneSlot_ctime_gap hm0 hne
      have e : ctime m l / 16 - ctime m l' / 16 = (ctime m l - ctime m l') / 16 := by ring
      rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have e2 : 1 / (16 * (m : ℝ) ^ 3) = (1 / (m : ℝ) ^ 3) / 16 := by ring
      rw [e2]
      gcongr
    have hLS := large_sieve (fun l => ctime m l / 16) hδ hy hsep m g
    have hgn : ∀ l, ‖g l‖ = ‖c l‖ := by
      intro l
      simp only [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    -- `Z(i,j,k)` is the frequency-`i` sum of `g`
    have hZk : ∀ i : Fin m, Z (i, j, k) = ∑ l : Fin (m ^ 3), g l *
        Complex.exp (2 * Real.pi * Complex.I * (((i : ℕ) : ℝ) * (ctime m l / 16) : ℝ)) := by
      intro i
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have hexp : Complex.exp (((cphase m (i, j, k) l : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (((j : ℕ) : ℝ) * ctime m l ^ 2 + ((k : ℕ) : ℝ) * ctime m l ^ 3) / 16 : ℝ) : ℂ)
            * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (((i : ℕ) : ℝ) * (ctime m l / 16) : ℝ)) := by
        rw [← Complex.exp_add]
        congr 1
        unfold cphase
        push_cast
        ring
      show c l * Complex.exp (((cphase m (i, j, k) l : ℝ) : ℂ) * Complex.I) = _
      rw [hexp]
      simp only [g]
      ring
    have hk : ∑ i : Fin m, ‖Z (i, j, k)‖ ^ 2 = ∑ i : Fin m,
        ‖∑ l : Fin (m ^ 3), g l * Complex.exp
          (2 * Real.pi * Complex.I * (((i : ℕ) : ℝ) * (ctime m l / 16) : ℝ))‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hZk i])
    have h16 : (16 : ℝ) / (1 / (16 * (m : ℝ) ^ 3)) = 256 * (m : ℝ) ^ 3 := by
      rw [one_div, div_inv_eq_mul]; ring
    rw [hk]
    refine le_trans hLS (le_of_eq ?_)
    simp only [hgn]
    rw [h16, hcS]
  -- sum over all labels: reorder to `∑_{j,k} ∑_i`
  have hall : ∑ θ : Label m, ‖Z θ‖ ^ 2 ≤
      (m : ℝ) ^ 2 * (m : ℝ) ^ 3 * ((4 * (m : ℝ) + 256 * (m : ℝ) ^ 3) * ∑ x : CIdx m, a x ^ 2) := by
    calc ∑ θ : Label m, ‖Z θ‖ ^ 2
        = ∑ i : Fin m, ∑ j : Fin (m ^ 2), ∑ k : Fin (m ^ 3), ‖Z (i, j, k)‖ ^ 2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ j : Fin (m ^ 2), ∑ k : Fin (m ^ 3), ∑ i : Fin m, ‖Z (i, j, k)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j : Fin (m ^ 2), ∑ k : Fin (m ^ 3),
            (4 * (m : ℝ) + 256 * (m : ℝ) ^ 3) * ∑ x : CIdx m, a x ^ 2 :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hsieve j k))
      _ = (m : ℝ) ^ 2 * (m : ℝ) ^ 3 * ((4 * (m : ℝ) + 256 * (m : ℝ) ^ 3) * ∑ x : CIdx m, a x ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- the label count
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hS0 : 0 ≤ h ^ 2 * ∑ x : CIdx m, a x ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun x _ => sq_nonneg _))
  have hm35 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hmR1 (by norm_num)
  unfold eθ
  rw [hcard, div_le_iff₀ (by positivity)]
  calc ∑ θ : Label m, (∑ i, chirpMean m h θ i * a i) ^ 2
      ≤ h ^ 2 / (m : ℝ) ^ 3 * ∑ θ : Label m, ‖Z θ‖ ^ 2 := hsumT
    _ ≤ h ^ 2 / (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 * (m : ℝ) ^ 3 *
          ((4 * (m : ℝ) + 256 * (m : ℝ) ^ 3) * ∑ x : CIdx m, a x ^ 2)) :=
          mul_le_mul_of_nonneg_left hall (by positivity)
    _ = h ^ 2 * (∑ x : CIdx m, a x ^ 2) * (4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 5) := by
          field_simp
    _ ≤ h ^ 2 * (∑ x : CIdx m, a x ^ 2) * (260 * (m : ℝ) ^ 5) := by
          nlinarith [mul_le_mul_of_nonneg_left hm35 hS0]
    _ = 260 * h ^ 2 / m * (∑ x : CIdx m, a x ^ 2) * ((m : ℝ) * (m : ℝ) ^ 2 * (m : ℝ) ^ 3) := by
          field_simp

end GwExponent.Algebra

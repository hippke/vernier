-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwChirp
import GwExponent.Algebra.LwHReal

/-!
# Thm H: noise-unstable window statistics are dead at every chirp label (package `LwThmH`)

Setting: `m ≥ 1`, `n = m³`, `f` depends only on letters `W` whose times lie in `S`, `|S| ≤ a d` (`a ≥ 0`; `a = 1` for the
notes' real-letter Hankel matrix of `2d - 1` consecutive interleaved letters, `a = 2` for a complex-sample Hankel matrix),
named hypothesis `NoiseStabDecay f C₁ c₁ d` (`Stab_{1/2} f ≤ C₁ e^{-c₁ d} Var₀ f`), `0 < C₁`, `0 < c₁`, `0 < τ`, and
  `4 a h² ≤ c₁ n`,   `2 a h² ln(C₁/τ²) ≤ c₁ n ln(1 + τ²)`.
Statements:
* `lw_thmH_shift`: `ΔF(θ)² ≤ τ² Var₀ f` at EVERY label `θ`.
* `lw_thmH_not_spread`: if moreover `Var₀ f > 0` and `τ < c`, then `f` is not `(c, K)`-spread (any `K`).
* `lw_thmH_family`: for a family `F d` (windows `W d`, times `S d`) satisfying the hypotheses for every `d ≥ 1`
  (NS for the whole family), the bound holds for all `d ≥ 1` and all labels, with the SAME two conditions on `n`
  (no upper limit `d ≤ n` is needed).

Source: SIGNDET.md sect. 2, Thm H (with `a = 1`: `n ≥ 4h²/c₁`, `n ≥ 2h² ln(C₁/τ²)/(c₁ ln(1 + τ²))`).

Proof plan.
1. `lw_thmH_shift`: put `T := |S| h²/m³`, `V := nullVar f`, `E := ΔF(θ)²`.
   * `hE1`: `lw_chirp_shift_sq … (r := 1) one_pos`, `lw_noiseStab_one`, exponent `|S| h²/(1·m³) = T` (`one_mul`).
   * `hE2`: `lw_chirp_shift_sq … (r := 1/2)`, exponent `|S| h²/((1/2) m³) = 2T` (`field_simp; ring`), then
     `mul_le_mul_of_nonneg_right hNS (e^{2T} - 1 ≥ 0)` (`Real.add_one_le_exp`, `T ≥ 0`); `NoiseStabDecay` unfolds by `unfold`.
   * `hTA`: `T ≤ (a h²) d / m³` from `hS` (`mul_le_mul_of_nonneg_right hS (sq_nonneg h)`, `div_le_div_of_nonneg_right`, `ring_nf`).
   * `lw_thmH_real (A := a * h^2) (n := (m:ℝ)^3) (d := d)` with `hn : 0 < (m:ℝ)^3` (`positivity` after `Nat.cast_pos`),
     `hV := nullVar_nonneg f`, `hT` by `positivity`, the two conditions after `ring_nf`/`linarith` (`4 * (a * h^2) = 4 * a * h^2`).
2. `lw_thmH_not_spread`: `intro hsp`; for every `θ`, `ΔF(θ) ≤ |ΔF(θ)| ≤ τ √V < c √V` (`abs_le_of_sq_le_sq'` or
   `Real.sqrt_le_sqrt` of step 1 with `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul'`, `Real.sqrt_sq hτ.le`; `mul_lt_mul_of_pos_right hτc
   (Real.sqrt_pos.2 hσ)`); `wch_eθ_lt (by positivity) : gap < c √V` contradicts `hsp.1`.
3. `lw_thmH_family`: `intro d hd θ; obtain ⟨…⟩ := hfam d hd; exact lw_thmH_shift …`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lw_thmH_shift (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    {d : ℕ} {a C₁ c₁ τ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hS : (S.card : ℝ) ≤ a * d) (hNS : NoiseStabDecay f C₁ c₁ d)
    (hn1 : 4 * a * h ^ 2 ≤ c₁ * (m : ℝ) ^ 3)
    (hn2 : 2 * a * h ^ 2 * Real.log (C₁ / τ ^ 2) ≤ c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2))
    (θ : Label m) :
    shift (chirpMean m h) f θ ^ 2 ≤ τ ^ 2 * nullVar f := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hm3ne : (m : ℝ) ^ 3 ≠ 0 := hm3.ne'
  -- Prop LW at r = 1: the exponent is `T := |S| h² / m³`, and `Stab_1 = Var₀`.
  have hE1 : shift (chirpMean m h) f θ ^ 2 ≤
      nullVar f * (Real.exp ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
    have h0 := lw_chirp_shift_sq m hm h θ hWS hW (r := 1) one_pos
    rw [lw_noiseStab_one, one_mul] at h0
    exact h0
  -- Prop LW at r = 1/2 with the exponent `2T`, then NS.
  have hexp : (S.card : ℝ) * h ^ 2 / (1 / 2 * (m : ℝ) ^ 3) =
      2 * ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3) := by
    field_simp
  have hT0 : 0 ≤ (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have hE2a : shift (chirpMean m h) f θ ^ 2 ≤
      noiseStab f (1 / 2) * (Real.exp (2 * ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3)) - 1) := by
    have h0 := lw_chirp_shift_sq m hm h θ hWS hW (r := 1 / 2) (by norm_num)
    rw [hexp] at h0
    exact h0
  have hpos : 0 ≤ Real.exp (2 * ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hNS' : noiseStab f (1 / 2) ≤ C₁ * Real.exp (-(c₁ * (d : ℝ))) * nullVar f := hNS
  have hE2b : noiseStab f (1 / 2) * (Real.exp (2 * ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3)) - 1) ≤
      C₁ * Real.exp (-(c₁ * (d : ℝ))) * nullVar f *
        (Real.exp (2 * ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3)) - 1) :=
    mul_le_mul_of_nonneg_right hNS' hpos
  have hE2 := hE2a.trans hE2b
  -- The window energy bound `T ≤ (a h²) d / m³`.
  have hS2 : (S.card : ℝ) * h ^ 2 ≤ a * h ^ 2 * d := by
    have := mul_le_mul_of_nonneg_right hS (sq_nonneg h)
    linarith
  have hTA : (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 ≤ a * h ^ 2 * d / (m : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right hS2 hm3.le
  have hn1' : 4 * (a * h ^ 2) ≤ c₁ * (m : ℝ) ^ 3 := by linarith [hn1]
  have hn2' : 2 * (a * h ^ 2) * Real.log (C₁ / τ ^ 2) ≤
      c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2) := by linarith [hn2]
  exact lw_thmH_real (nullVar_nonneg f) hT0 (by positivity) (Nat.cast_nonneg d) hm3 hC₁ hc₁ hτ
    hTA hE1 hE2 hn1' hn2'

theorem lw_thmH_not_spread (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f)
    {d : ℕ} {a C₁ c₁ τ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hS : (S.card : ℝ) ≤ a * d) (hNS : NoiseStabDecay f C₁ c₁ d)
    (hn1 : 4 * a * h ^ 2 ≤ c₁ * (m : ℝ) ^ 3)
    (hn2 : 2 * a * h ^ 2 * Real.log (C₁ / τ ^ 2) ≤ c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2))
    {c K : ℝ} (hτc : τ < c) :
    ¬ IsSpread (chirpMean m h) f c K := by
  rintro ⟨hsp, -⟩
  have hc : 0 < c := lt_trans hτ hτc
  have hσpos : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hsq : Real.sqrt (nullVar f) ^ 2 = nullVar f := Real.sq_sqrt hσ.le
  have hcσ : 0 < c * Real.sqrt (nullVar f) := mul_pos hc hσpos
  have hτ2 : τ ^ 2 < c ^ 2 := by nlinarith
  have hlt : ∀ θ : Label m, shift (chirpMean m h) f θ < c * Real.sqrt (nullVar f) := by
    intro θ
    have h1 := lw_thmH_shift m hm h hWS hW ha hC₁ hc₁ hτ hS hNS hn1 hn2 θ
    have h2 : τ ^ 2 * nullVar f < c ^ 2 * nullVar f := mul_lt_mul_of_pos_right hτ2 hσ
    have h3 : shift (chirpMean m h) f θ ^ 2 < (c * Real.sqrt (nullVar f)) ^ 2 := by
      rw [mul_pow, hsq]
      linarith
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 hcσ.le)
  have hgap : gap (chirpMean m h) f < c * Real.sqrt (nullVar f) := wch_eθ_lt hcσ hlt
  linarith [hsp]

theorem lw_thmH_family (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (F : ℕ → (CIdx m → Bool) → ℝ)
    (Wd : ℕ → Finset (CIdx m)) (Sd : ℕ → Finset (Fin (m ^ 3)))
    {a C₁ c₁ τ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hfam : ∀ d : ℕ, 1 ≤ d → (∀ i ∈ Wd d, i.1 ∈ Sd d) ∧ DepOn (Wd d) (F d) ∧
      ((Sd d).card : ℝ) ≤ a * d ∧ NoiseStabDecay (F d) C₁ c₁ d)
    (hn1 : 4 * a * h ^ 2 ≤ c₁ * (m : ℝ) ^ 3)
    (hn2 : 2 * a * h ^ 2 * Real.log (C₁ / τ ^ 2) ≤ c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2)) :
    ∀ d : ℕ, 1 ≤ d → ∀ θ : Label m, shift (chirpMean m h) (F d) θ ^ 2 ≤ τ ^ 2 * nullVar (F d) := by
  intro d hd θ
  obtain ⟨hWS, hW, hS, hNS⟩ := hfam d hd
  exact lw_thmH_shift m hm h hWS hW ha hC₁ hc₁ hτ hS hNS hn1 hn2 θ

end GwExponent.Algebra

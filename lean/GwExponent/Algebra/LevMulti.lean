-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevMarkov
import GwExponent.Algebra.LevCS

/-!
# Several level sets at once: the abstract form of Cor 4.3 (a)

Source: LEVELSET.md sect. 4.2, Thm 4.2 (Markov for each event, union bound) and Cor 4.3 (a) (proof).

Statement (`multi_level`). Let `d ≥ 1`, `X : Fin d → Θ → ℝ` with `X t ≥ 0` and `E X_t ≤ B_t`,
and `u : Θ → ℝ` with `u² ≤ σ² ∏_t X_t` pointwise. If `0 < c`, `0 < σ`, `c σ ≤ E u`, `E u² ≤ K (E u)²`, then
  `c² ≤ 4 (4 d K)^d ∏_t B_t`.

Plan.
1. `1 ≤ K` (`lev_spread_K_ge_one`), `Δ := E u ≥ c σ > 0`, `B_t ≥ E X_t ≥ 0` (`lev_eθ_nonneg`).
2. If some `B_t = 0`: then `E X_t = 0`, `X_t ≡ 0` (nonneg terms with zero sum, `card Θ > 0`), so `u ≡ 0`
   (from `u² ≤ σ² ∏ X = 0`, `Finset.prod_eq_zero`), `Δ = 0`: contradiction. So all `B_t > 0`.
3. `τ_t := 4 d K B_t > 0`, `F_t := {θ | τ_t ≤ X_t θ}`, `E := ⋃_t F_t` (`univ.biUnion`).
   `lev_lmass_filter_le`: `P(F_t) ≤ B_t/τ_t = 1/(4dK)`; `lev_lmass_biUnion_le`: `P(E) ≤ d/(4dK) = 1/(4K)`.
4. Off `E`: `X_t θ < τ_t` for all `t`, so `u² ≤ σ² ∏ τ_t` (`Finset.prod_le_prod` with `X ≥ 0`).
   `lev_offE_abs_le_const` with `M = σ² ∏ τ_t`: `E[1_{E^c}|u|] ≤ σ √(∏ τ_t)`.
5. `lev_onE_abs_le`: `E[1_E|u|] ≤ √(1/(4K)) √(K Δ²) = Δ/2`.
6. `Δ ≤ E|u| = onE + offE` (`lev_eθ_le_eθ_abs`, `lev_eθ_split`): `c σ/2 ≤ Δ/2 ≤ σ √(∏τ)`; divide by `σ`, square:
   `c²/4 ≤ ∏ τ_t = (4dK)^d ∏ B_t` (`Finset.prod_mul_distrib`, `Finset.prod_const`, `card_fin`).
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- If `E φ = 0` for a nonnegative `φ` on a nonempty `Θ`, then `φ = 0` pointwise. -/
private lemma eq_zero_of_eθ_zero {φ : Θ → ℝ} (hφ : ∀ θ, 0 ≤ φ θ) (hn : (0:ℝ) < Fintype.card Θ)
    (h : eθ φ = 0) (θ : Θ) : φ θ = 0 := by
  have hsum : ∑ θ', φ θ' = 0 := by
    unfold eθ at h
    rcases div_eq_zero_iff.mp h with h' | h'
    · exact h'
    · exact absurd h' hn.ne'
  have hle : φ θ ≤ ∑ θ', φ θ' :=
    Finset.single_le_sum (fun θ' _ => hφ θ') (Finset.mem_univ θ)
  linarith [hφ θ]

omit [DecidableEq Θ] in
/-- A positive `E φ` forces `Θ` to be nonempty. -/
private lemma card_pos_of_eθ_pos {φ : Θ → ℝ} (h : 0 < eθ φ) : (0:ℝ) < Fintype.card Θ := by
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · exfalso
    have : eθ φ = 0 := by
      unfold eθ
      rw [h0]
      simp
    linarith
  · exact_mod_cast h0

theorem multi_level {d : ℕ} (hd : 1 ≤ d) (X : Fin d → Θ → ℝ) (hX : ∀ t θ, 0 ≤ X t θ) (B : Fin d → ℝ)
    (hB : ∀ t, eθ (X t) ≤ B t) {u : Θ → ℝ} {σ c K : ℝ}
    (hu : ∀ θ, u θ ^ 2 ≤ σ ^ 2 * ∏ t, X t θ) (hc : 0 < c) (hσ : 0 < σ) (h1 : c * σ ≤ eθ u)
    (h2 : eθ (fun θ => u θ ^ 2) ≤ K * eθ u ^ 2) :
    c ^ 2 ≤ 4 * (4 * d * K) ^ d * ∏ t, B t := by
  -- Step 1: positivity facts
  have hpos : 0 < eθ u := lt_of_lt_of_le (mul_pos hc hσ) h1
  have hn : (0:ℝ) < Fintype.card Θ := card_pos_of_eθ_pos hpos
  have hK : 1 ≤ K := lev_spread_K_ge_one hc hσ h1 h2
  have hK0 : 0 < K := by linarith
  have hKne : K ≠ 0 := hK0.ne'
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdne : (d:ℝ) ≠ 0 := hd0.ne'
  have hdK : 0 < 4 * (d:ℝ) * K := mul_pos (mul_pos (by norm_num) hd0) hK0
  -- Step 2: every `B t` is positive (a zero `B t` would force `u ≡ 0`)
  have hBpos : ∀ t, 0 < B t := by
    intro t
    refine lt_of_le_of_ne ((lev_eθ_nonneg (hX t)).trans (hB t)) ?_
    intro h0
    have hle : eθ (X t) ≤ 0 := by rw [h0]; exact hB t
    have hXz : eθ (X t) = 0 := le_antisymm hle (lev_eθ_nonneg (hX t))
    have hu0 : ∀ θ, u θ = 0 := by
      intro θ
      have hprod : ∏ t', X t' θ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (eq_zero_of_eθ_zero (hX t) hn hXz θ)
      have h := hu θ
      rw [hprod, mul_zero] at h
      have hsq : u θ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).mp hsq
    have hEu : eθ u = 0 := by
      unfold eθ
      simp [hu0]
    linarith [mul_pos hc hσ]
  have hτ : ∀ t, 0 < 4 * (d:ℝ) * K * B t := fun t => mul_pos hdK (hBpos t)
  -- Step 3: label sets `F t = {X t ≥ τ_t}` with `τ_t = 4 d K B t`, and their union `E`
  set F : Fin d → Finset Θ := fun t => univ.filter (fun θ => 4 * (d:ℝ) * K * B t ≤ X t θ) with hFdef
  have hF : ∀ t, lmass (F t) ≤ 1 / (4 * d * K) := by
    intro t
    refine (lev_lmass_filter_le (hX t) (hτ t)).trans ?_
    rw [div_le_div_iff₀ (hτ t) hdK]
    nlinarith [mul_le_mul_of_nonneg_left (hB t) hdK.le]
  have hL : lmass (univ.biUnion F) ≤ 1 / (4 * K) := by
    refine (lev_lmass_biUnion_le univ F).trans ?_
    calc ∑ t ∈ (univ : Finset (Fin d)), lmass (F t)
        ≤ ∑ _t ∈ (univ : Finset (Fin d)), 1 / (4 * (d:ℝ) * K) := Finset.sum_le_sum fun t _ => hF t
      _ = 1 / (4 * K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  set E : Finset Θ := univ.biUnion F with hEdef
  -- Step 4: off `E`, `u²` is bounded by `σ² ∏ τ_t`
  set P : ℝ := ∏ t, (4 * (d:ℝ) * K * B t) with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun t _ => (hτ t).le
  have hoff : ∀ θ, θ ∉ E → u θ ^ 2 ≤ σ ^ 2 * P := by
    intro θ hθ
    refine (hu θ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ))
    refine Finset.prod_le_prod₀ (fun t _ => hX t θ) fun t _ => ?_
    have hlt : X t θ < 4 * (d:ℝ) * K * B t := by
      by_contra hge
      exact hθ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ θ, not_lt.mp hge⟩⟩)
    exact hlt.le
  have hoffb : offE E (fun θ => |u θ|) ≤ Real.sqrt (σ ^ 2 * P) :=
    lev_offE_abs_le_const E (mul_nonneg (sq_nonneg σ) hP0) hoff
  -- Step 5: on `E`, Cauchy-Schwarz with `lmass E ≤ 1/(4K)` and the spread bound gives `E[1_E|u|] ≤ E u / 2`
  have hL0 : 0 ≤ lmass E := lev_lmass_nonneg E
  have hQ0 : 0 ≤ eθ (fun θ => u θ ^ 2) := lev_eθ_nonneg fun θ => sq_nonneg _
  have hLQ : lmass E * eθ (fun θ => u θ ^ 2) ≤ (eθ u / 2) ^ 2 := by
    have h3 : lmass E * eθ (fun θ => u θ ^ 2) ≤ (1 / (4 * K)) * (K * eθ u ^ 2) :=
      mul_le_mul hL h2 hQ0 (one_div_nonneg.mpr (by linarith))
    have h4 : (1 / (4 * K)) * (K * eθ u ^ 2) = (eθ u / 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hon : onE E (fun θ => |u θ|) ≤ eθ u / 2 := by
    refine (lev_onE_abs_le E u).trans ?_
    rw [← Real.sqrt_mul hL0]
    calc Real.sqrt (lmass E * eθ (fun θ => u θ ^ 2)) ≤ Real.sqrt ((eθ u / 2) ^ 2) :=
          Real.sqrt_le_sqrt hLQ
      _ = eθ u / 2 := Real.sqrt_sq (by linarith)
  -- Step 6: `c σ ≤ E u ≤ E|u| = onE + offE ≤ E u / 2 + σ √P`, then square
  have hsplit := lev_eθ_split E (fun θ => |u θ|)
  have hmono := lev_eθ_le_eθ_abs u
  have hs2 : Real.sqrt (σ ^ 2 * P) ^ 2 = σ ^ 2 * P :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg σ) hP0)
  have hhalf : eθ u / 2 ≤ Real.sqrt (σ ^ 2 * P) := by linarith
  have hcs : c * σ ≤ 2 * Real.sqrt (σ ^ 2 * P) := by linarith
  have hsq := mul_self_le_mul_self (mul_pos hc hσ).le hcs
  have hc2 : c ^ 2 * σ ^ 2 ≤ 4 * P * σ ^ 2 := by nlinarith [hsq, hs2]
  have hc3 : c ^ 2 ≤ 4 * P := le_of_mul_le_mul_right hc2 (pow_pos hσ 2)
  have hP : P = (4 * d * K) ^ d * ∏ t, B t := by
    rw [hPdef, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hP] at hc3
  nlinarith [hc3]

end GwExponent.Algebra

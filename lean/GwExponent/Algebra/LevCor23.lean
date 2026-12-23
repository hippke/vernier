-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevCore
import GwExponent.Algebra.LevL1
import GwExponent.Algebra.CutProduct
import GwExponent.Algebra.ProdDefs

/-!
# Cor 2.3: one cheap factor times anything cannot detect (one-sided product theorem)

Source: LEVELSET.md sect. 2, Cor 2.3 (first claim) via Lemma 2.2 and Thm A with `dim V = 1`.

Statement (`cor23`). `A`, `B` disjoint, `q` depends on `A`, `c'` on `B`, `σ_q > 0`, `σ_{c'} > 0`, and
`E_θ u_{c'}² ≤ Γ σ_{c'}²` (frame bound of the B factor; any B factor, no size or circuit hypothesis).
If `T = (q - E₀q)(c' - E₀c')` is `(c, K)`-spread with `c > 0`, then
  `c² ≤ 16 K Γ γ₁(q)²`,  `γ₁(q) = E_θ|u_q| / σ_q` (`l1Adv`),
i.e. `γ₁(q)² ≥ c²/(16 K Γ)` (the notes' form; here without division, `Γ > 0` is a consequence).

Plan.
1. `product_shift`: `u_T = u_q u_{c'}`; `product_nullVar`: `σ_T² = σ_q² σ_{c'}² > 0`.
2. `X := u_q²/σ_q²`, `Y := σ_q² u_{c'}²`, `σ := √(nullVar T)`: `|u_T| = √X √Y` (`Real.sqrt_sq_eq_abs`,
   `Real.sqrt_div`, `Real.sqrt_mul`), `E Y ≤ Γ σ_q² σ_{c'}² = Γ σ²`. `core_thmA` gives `Γ > 0` and the bound
   `c²/(4Γ) ≤ offE E X` for `P(E) ≤ 1/(4K)`; `1 ≤ K` from `lev_spread_K_ge_one`.
3. `a := E √X = E|u_q|/σ_q = γ₁(q)` (`Real.sqrt_div`, `lev_eθ_smul`/`Finset.sum_div`). If `a = 0` then `u_q ≡ 0`,
   so `u_T ≡ 0` and the gap is `0 < c σ_T`: contradiction. Else `ε := 4 K a² > 0`; `l1_levelset` gives `E`
   with `P(E) ≤ a²/ε = 1/(4K)` and `offE E X ≤ ε`. So `c²/(4Γ) ≤ 4 K a²`, i.e. `c² ≤ 16 K Γ a²` (`div_le_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- Division by a constant commutes with the uniform average over labels. -/
private lemma cor23_eθ_div (φ : Θ → ℝ) (s : ℝ) : eθ (fun θ => φ θ / s) = eθ φ / s := by
  unfold eθ
  rw [← Finset.sum_div]
  ring

omit [DecidableEq Θ] in
/-- A nonnegative function whose uniform average is at most zero vanishes at every label. -/
private lemma cor23_zero_of_eθ {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) (hcard : (0:ℝ) < Fintype.card Θ)
    (hle : eθ φ ≤ 0) (θ : Θ) : φ θ = 0 := by
  unfold eθ at hle
  have hsum : ∑ θ, φ θ ≤ 0 := by
    have := (div_le_iff₀ hcard).mp hle
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => h θ).mp
    (le_antisymm hsum (Finset.sum_nonneg fun θ _ => h θ)) θ (Finset.mem_univ θ)

theorem cor23 (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {q c' : (ι → Bool) → ℝ}
    (hq : DepOn A q) (hc' : DepOn B c') (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {Γ : ℝ}
    (hΓ : eθ (fun θ => shift μ c' θ ^ 2) ≤ Γ * nullVar c') {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread μ (fun x => centre q x * centre c' x) c K) :
    c ^ 2 ≤ 16 * K * Γ * l1Adv μ q ^ 2 := by
  -- Step 1: the product structure of `T = (q - E₀q)(c' - E₀c')`
  have hA0 : 0 ≤ nullVar q := hσq.le
  have hnT : nullVar (fun x => centre q x * centre c' x) = nullVar q * nullVar c' :=
    product_nullVar hAB hq hc'
  have hsT : 0 < nullVar (fun x => centre q x * centre c' x) := by
    rw [hnT]
    exact mul_pos hσq hσc
  have hσT : 0 < Real.sqrt (nullVar (fun x => centre q x * centre c' x)) :=
    Real.sqrt_pos.mpr hsT
  have hσT2 : Real.sqrt (nullVar (fun x => centre q x * centre c' x)) ^ 2
      = nullVar q * nullVar c' := by
    rw [Real.sq_sqrt hsT.le, hnT]
  have hgap : ∀ θ, shift μ (fun x => centre q x * centre c' x) θ
      = shift μ q θ * shift μ c' θ :=
    fun θ => product_shift μ hAB hq hc' θ
  obtain ⟨hsp1, hsp2⟩ := hsp
  have hsp1' : c * Real.sqrt (nullVar (fun x => centre q x * centre c' x))
      ≤ eθ (fun θ => shift μ (fun x => centre q x * centre c' x) θ) := hsp1
  have hsp2' : eθ (fun θ => shift μ (fun x => centre q x * centre c' x) θ ^ 2)
      ≤ K * eθ (fun θ => shift μ (fun x => centre q x * centre c' x) θ) ^ 2 := hsp2
  -- Step 2: `|u_T| ≤ √X √Y` with `X = u_q²/σ_q²`, `Y = σ_q² u_{c'}²`
  obtain ⟨X, hX⟩ : ∃ X : Θ → ℝ, ∀ θ, X θ = shift μ q θ ^ 2 / nullVar q := ⟨_, fun θ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Θ → ℝ, ∀ θ, Y θ = nullVar q * shift μ c' θ ^ 2 := ⟨_, fun θ => rfl⟩
  have hX0 : ∀ θ, 0 ≤ X θ := fun θ => by
    rw [hX θ]
    exact div_nonneg (sq_nonneg _) hA0
  have hY0 : ∀ θ, 0 ≤ Y θ := fun θ => by
    rw [hY θ]
    exact mul_nonneg hA0 (sq_nonneg _)
  have huXY : ∀ θ, |shift μ (fun x => centre q x * centre c' x) θ|
      ≤ Real.sqrt (X θ) * Real.sqrt (Y θ) := by
    intro θ
    rw [← Real.sqrt_mul (hX0 θ), hgap θ, ← Real.sqrt_sq_eq_abs]
    apply le_of_eq
    congr 1
    rw [hX θ, hY θ]
    field_simp
  -- Step 3: the energy bound `E Y ≤ Γ σ_T²`
  have hYΓ : eθ Y ≤ Γ * Real.sqrt (nullVar (fun x => centre q x * centre c' x)) ^ 2 := by
    have hYeq : Y = fun θ => nullVar q * shift μ c' θ ^ 2 := funext hY
    rw [hσT2, hYeq, lev_eθ_smul]
    calc nullVar q * eθ (fun θ => shift μ c' θ ^ 2) ≤ nullVar q * (Γ * nullVar c') :=
          mul_le_mul_of_nonneg_left hΓ hA0
      _ = Γ * (nullVar q * nullVar c') := by ring
  -- Step 4: abstract Thm A core, giving `Γ > 0` and the off-label bound
  have hcore := core_thmA hX0 hY0 huXY hYΓ hc hσT hsp1' hsp2'
  obtain ⟨hΓpos, hcore⟩ := hcore
  have hK1 : 1 ≤ K := lev_spread_K_ge_one hc hσT hsp1' hsp2'
  have hKpos : 0 < K := by linarith
  have hpos : 0 < eθ (fun θ => shift μ (fun x => centre q x * centre c' x) θ) :=
    lt_of_lt_of_le (mul_pos hc hσT) hsp1'
  have hcard : (0:ℝ) < Fintype.card Θ := by
    by_contra h
    have h0 : (Fintype.card Θ : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    unfold eθ at hpos
    rw [h0, div_zero] at hpos
    exact lt_irrefl _ hpos
  -- Step 5: `a := E √X = γ₁(q)`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = eθ (fun θ => Real.sqrt (X θ)) := ⟨_, rfl⟩
  have hsqX : ∀ θ, Real.sqrt (X θ) = |shift μ q θ| / Real.sqrt (nullVar q) := by
    intro θ
    rw [hX θ, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have ha_l1 : a = l1Adv μ q := by
    rw [ha, show (fun θ => Real.sqrt (X θ)) = fun θ => |shift μ q θ| / Real.sqrt (nullVar q)
      from funext hsqX, cor23_eθ_div]
    rfl
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact lev_eθ_nonneg fun θ => Real.sqrt_nonneg _
  have hapos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · exfalso
      -- `a = 0` forces `√X ≡ 0`, hence `u_T ≡ 0`, contradicting the positive gap
      have hsq0 : ∀ θ, Real.sqrt (X θ) = 0 :=
        cor23_zero_of_eθ (fun θ => Real.sqrt_nonneg _) hcard (by linarith)
      have hsh0 : ∀ θ, shift μ (fun x => centre q x * centre c' x) θ = 0 := by
        intro θ
        have h1 := hsq0 θ
        rw [hsqX θ] at h1
        have h2 : |shift μ q θ| = 0 := by
          rcases div_eq_zero_iff.mp h1 with h3 | h3
          · exact h3
          · exact absurd h3 (Real.sqrt_pos.mpr hσq).ne'
        rw [hgap θ, abs_eq_zero.mp h2, zero_mul]
      have hzero : eθ (fun θ => shift μ (fun x => centre q x * centre c' x) θ) = 0 := by
        simp [eθ, hsh0]
      linarith
  -- Step 6: Lemma 2.2 at `ε = 4 K a²` and the off-label bound give the claim
  have hε : 0 < 4 * K * a ^ 2 := mul_pos (mul_pos (by norm_num) hKpos) (pow_pos hapos 2)
  have hmass_eq : a ^ 2 / (4 * K * a ^ 2) = 1 / (4 * K) := by
    rw [div_eq_div_iff hε.ne' (mul_pos (by norm_num) hKpos).ne']
    ring
  obtain ⟨hlm, hoff⟩ := l1_levelset hX0 (by rw [← ha]; exact hapos) hε
  rw [← ha] at hlm hoff
  have key := hcore _ (hlm.trans hmass_eq.le)
  have hΓ4 : 0 < 4 * Γ := by linarith
  have h2 : c ^ 2 / (4 * Γ) ≤ 4 * K * a ^ 2 := key.trans hoff
  rw [div_le_iff₀ hΓ4] at h2
  rw [← ha_l1]
  calc c ^ 2 ≤ 4 * K * a ^ 2 * (4 * Γ) := h2
    _ = 16 * K * Γ * a ^ 2 := by ring

end GwExponent.Algebra

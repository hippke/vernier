-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevMulti
import GwExponent.Algebra.LevBlkProj
import GwExponent.Algebra.LevBlkOrth
import GwExponent.Algebra.LevBlkBound

/-!
# Cor 4.3 (a) / Cor 4.4: spread set-multilinear block-Tucker polynomials need many pieces

Source: LEVELSET.md sect. 4.2, Cor 4.3 (a) and Cor 4.4 (generic frame).

Setting. `e` Tucker blocks and one free block, `b` colour classes each (`j = b (e+1)`); `T` set-multilinear
(`BSetML χ T`), `T = ∑_i ∏_t p_t(i_t) ⊗ C_i` with `R` arbitrary pieces per Tucker block and an arbitrary core
(`IsBlockTucker`); frame `FrameBound μ b Kf` at word length `b`.

Statements.
* `cor44` (product form, Cor 4.3 (a) with `Γ_t ≤ Kf/b!`, `R_t ≤ R`, `d = e + 1`): if `0 < c`, `bNormSq T > 0`
  and `T` is `(c, K)`-spread, then `c² (b!)^{e+1} ≤ 4 (4(e+1)K)^{e+1} R^e Kf^{e+1}`.
* `cor44_max` (Cor 4.4 "max" form, no real powers): if moreover `1 ≤ e`, `0 < Kf` and
  `4(e+1) K Kf ≤ b!` (i.e. `X := b!/Kf ≥ 4dK`), then `min 1 (c²/4) · b! / (4(e+1) K Kf) ≤ R`.

Plan for `cor44`.
1. `lev_blk_proj` (section-project pieces and core; supports by `lev_blkProj_supp`), then `lev_blk_orth`:
   `q`, `D` with `OrthOrZero`, supports, `IsBlockTucker T R q D`.
2. `multi_level` with `d = e + 1`, `X (castSucc t) θ = tAlphaSq μ (q t) θ`,
   `X (last e) θ = (∑_k tEval (D k) (μ θ)²) / bNormSq T`, `B (castSucc t) = Kf/b! · R`, `B (last e) = Kf/b!`,
   `σ = √(bNormSq T)`, `u θ = bEval T (μ θ)` (define `X`, `B` with `Fin.lastCases`; products split by
   `Fin.prod_univ_castSucc`). Pointwise hypothesis from `lev_blk_pointwise` (`Real.sq_sqrt`, `div_mul_cancel₀`);
   means from `lev_blk_eθ_piece`, `lev_blk_eθ_core` (`lev_eθ_smul`/`div` by `bNormSq T > 0`).
3. `∏ B = (Kf R / b!)^e (Kf / b!)`; multiply by `(b!)^{e+1} > 0` (`mul_pow`, `div_pow`, `field_simp`).
Plan for `cor44_max`. `1 ≤ K` (`lev_spread_K_ge_one` on `u = bEval T (μ ·)`). `Y := b!/(4(e+1)K Kf) ≥ 1`,
`a := c²/4`; `cor44` reads `a Y^{e+1} ≤ R^e` (divide by `(4(e+1)K Kf)^{e+1}`). If `R < min 1 a · Y` then
`R^e < (min 1 a)^e Y^e ≤ min 1 a · Y^e ≤ a Y^e ≤ a Y^{e+1}` (`pow_lt_pow_left₀`, `pow_le_one₀`, `min_le_left`,
`min_le_right`, `Y ≥ 1`): contradiction. (`R ≥ 0`, and `R = 0` is covered: then `0 < min 1 a · Y` contradicts
`a Y^{e+1} ≤ 0`.)
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- `E_θ (φ / s) = E_θ φ / s` for a constant `s`. -/
private lemma eθ_div_const {φ : Θ → ℝ} (s : ℝ) :
    eθ (fun θ => φ θ / s) = eθ φ / s := by
  unfold eθ
  rw [← Finset.sum_div]
  ring

theorem cor44 (μ : Θ → ι → ℝ) {e b R : ℕ} (χ : ι → Fin (e + 1) × Fin b)
    {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin b → ι) → ℝ} {C : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R p C) {Kf : ℝ} (hKf : FrameBound μ b Kf) (hKf0 : 0 ≤ Kf) {c K : ℝ}
    (hc : 0 < c) (hσ : 0 < bNormSq T) (hsp : BSpread μ T c K) :
    c ^ 2 * (b.factorial : ℝ) ^ (e + 1) ≤ 4 * (4 * (e + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * Kf ^ (e + 1) := by
  classical
  have hσ0 : (0 : ℝ) ≤ bNormSq T := hσ.le
  have hf : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hf0 : (b.factorial : ℝ) ≠ 0 := hf.ne'
  -- Step 1: section-project the pieces, then orthonormalise them on each Tucker block.
  obtain ⟨q, D, hqo, hqs, hDs, hD, hTk'⟩ := lev_blk_orth χ (lev_blk_proj χ hT hTk)
    (fun t r v hv => lev_blkProj_supp χ _ _ _ hv) (fun i z hz => lev_blkProj_supp χ _ _ _ hz)
  -- Step 2: the `d = e + 1` level functions `X` (Tucker blocks, then the free block) and budgets `B`.
  obtain ⟨X, hXc, hXl⟩ : ∃ X : Fin (e + 1) → Θ → ℝ,
      (∀ t : Fin e, X t.castSucc = fun θ => tAlphaSq μ (q t) θ) ∧
      X (Fin.last e) = fun θ => (∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2) / bNormSq T :=
    ⟨Fin.snoc (α := fun _ => Θ → ℝ) (fun t θ => tAlphaSq μ (q t) θ)
      (fun θ => (∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2) / bNormSq T),
     fun t => by simp, by simp⟩
  obtain ⟨B, hBc, hBl⟩ : ∃ B : Fin (e + 1) → ℝ,
      (∀ t : Fin e, B t.castSucc = Kf / (b.factorial : ℝ) * R) ∧
      B (Fin.last e) = Kf / (b.factorial : ℝ) :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => Kf / (b.factorial : ℝ) * R) (Kf / (b.factorial : ℝ)),
     fun t => by simp, by simp⟩
  have hX : ∀ t θ, 0 ≤ X t θ := by
    intro t
    induction t using Fin.lastCases with
    | last =>
      intro θ
      rw [hXl]
      exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hσ0
    | cast s =>
      intro θ
      rw [hXc s]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
  -- the free-block mean: `E_θ[(∑ tEval²)/σ²] ≤ Kf / b!`
  have hcore : eθ (fun θ => (∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2) / bNormSq T)
      ≤ Kf / (b.factorial : ℝ) := by
    rw [eθ_div_const, div_le_iff₀ hσ]
    exact lev_blk_eθ_core μ χ hqo hDs hD hTk' hKf hKf0
  have hB : ∀ t, eθ (X t) ≤ B t := by
    intro t
    induction t using Fin.lastCases with
    | last =>
      rw [hXl, hBl]
      exact hcore
    | cast s =>
      rw [hXc s, hBc s]
      exact lev_blk_eθ_piece μ χ hqo hqs hKf hKf0 s
  -- pointwise bound `bEval² ≤ σ² ∏_t X_t`, from the block pointwise bound
  have hu : ∀ θ, bEval T (μ θ) ^ 2 ≤ Real.sqrt (bNormSq T) ^ 2 * ∏ t, X t θ := by
    intro θ
    rw [Real.sq_sqrt hσ0, Fin.prod_univ_castSucc]
    simp only [hXc, hXl]
    have hne : bNormSq T ≠ 0 := hσ.ne'
    have hid : bNormSq T * ((∏ s : Fin e, tAlphaSq μ (q s) θ) *
          ((∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2) / bNormSq T))
        = (∏ s : Fin e, ∑ r, tEval (q s r) (μ θ) ^ 2) * ∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2 := by
      simp only [tAlphaSq]
      field_simp
    exact (lev_blk_pointwise hTk' (μ θ)).trans_eq hid.symm
  -- Step 3: the level-set lemma `multi_level`
  have hml := multi_level (by omega : 1 ≤ e + 1) X hX B hB hu hc (Real.sqrt_pos.mpr hσ) hsp.1 hsp.2
  have hPB : ∏ t, B t = (Kf / (b.factorial : ℝ) * R) ^ e * (Kf / (b.factorial : ℝ)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [hBc, hBl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hPB] at hml
  push_cast at hml
  -- Step 4: multiply by `(b!)^{e+1}`; the budget identity `(Kf R / b!)^e (Kf / b!) (b!)^{e+1} = Kf^{e+1} R^e`
  have hbudget : ∀ β : ℝ, β ≠ 0 → (Kf / β * R) ^ e * (Kf / β) * β ^ (e + 1) = Kf ^ (e + 1) * (R : ℝ) ^ e := by
    intro β hβ
    rw [div_mul_eq_mul_div, div_pow, mul_pow, pow_succ]
    field_simp
    ring
  calc c ^ 2 * (b.factorial : ℝ) ^ (e + 1)
      ≤ 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * ((Kf / (b.factorial : ℝ) * R) ^ e *
          (Kf / (b.factorial : ℝ))) * (b.factorial : ℝ) ^ (e + 1) :=
        mul_le_mul_of_nonneg_right hml (by positivity)
    _ = 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * Kf ^ (e + 1) := by
        calc 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * ((Kf / (b.factorial : ℝ) * R) ^ e *
              (Kf / (b.factorial : ℝ))) * (b.factorial : ℝ) ^ (e + 1)
            = 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) *
                ((Kf / (b.factorial : ℝ) * R) ^ e * (Kf / (b.factorial : ℝ)) *
                  (b.factorial : ℝ) ^ (e + 1)) := by ring
          _ = 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * (Kf ^ (e + 1) * (R : ℝ) ^ e) := by
              rw [hbudget _ hf0]
          _ = 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * Kf ^ (e + 1) := by ring

theorem cor44_max (μ : Θ → ι → ℝ) {e b R : ℕ} (he : 1 ≤ e) (χ : ι → Fin (e + 1) × Fin b)
    {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin b → ι) → ℝ} {C : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R p C) {Kf : ℝ} (hKf : FrameBound μ b Kf) (hKf0 : 0 < Kf) {c K : ℝ}
    (hc : 0 < c) (hσ : 0 < bNormSq T) (hsp : BSpread μ T c K)
    (hX : 4 * (e + 1) * K * Kf ≤ (b.factorial : ℝ)) :
    min 1 (c ^ 2 / 4) * ((b.factorial : ℝ) / (4 * (e + 1) * K * Kf)) ≤ R := by
  have hσpos : 0 < Real.sqrt (bNormSq T) := Real.sqrt_pos.mpr hσ
  have hK : 1 ≤ K := lev_spread_K_ge_one hc hσpos hsp.1 hsp.2
  have hK0 : (0 : ℝ) < K := by linarith
  have hml := cor44 μ χ hT hTk hKf hKf0.le hc hσ hsp
  -- abbreviations `F = 4(e+1)K Kf`, `Y = b!/F`, `m = min 1 (c²/4)`
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = 4 * (e + 1) * K * Kf := ⟨_, rfl⟩
  have hF : 0 < F := by
    rw [hFdef]
    have he : (0 : ℝ) < e + 1 := by positivity
    exact mul_pos (mul_pos (mul_pos (by norm_num) he) hK0) hKf0
  have hF0 : F ≠ 0 := hF.ne'
  have hX' : F ≤ (b.factorial : ℝ) := by rw [hFdef]; exact hX
  have hFpow : (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * Kf ^ (e + 1) = F ^ (e + 1) := by
    rw [← mul_pow, hFdef]
  have hml' : c ^ 2 * (b.factorial : ℝ) ^ (e + 1) ≤ 4 * F ^ (e + 1) * (R : ℝ) ^ e := by
    calc c ^ 2 * (b.factorial : ℝ) ^ (e + 1)
        ≤ 4 * (4 * ((e : ℝ) + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * Kf ^ (e + 1) := hml
      _ = 4 * F ^ (e + 1) * (R : ℝ) ^ e := by rw [← hFpow]; ring
  -- `(c²/4) Y^{e+1} ≤ R^e`
  have hkey : c ^ 2 / 4 * ((b.factorial : ℝ) / F) ^ (e + 1) ≤ (R : ℝ) ^ e := by
    have h4 : c ^ 2 / 4 * ((b.factorial : ℝ) / F) ^ (e + 1)
        = c ^ 2 * (b.factorial : ℝ) ^ (e + 1) / (4 * F ^ (e + 1)) := by
      rw [div_pow, div_mul_div_comm]
    have h4pos : 0 < 4 * F ^ (e + 1) := mul_pos (by norm_num) (pow_pos hF _)
    rw [h4, div_le_iff₀ h4pos]
    calc c ^ 2 * (b.factorial : ℝ) ^ (e + 1) ≤ 4 * F ^ (e + 1) * (R : ℝ) ^ e := hml'
      _ = (R : ℝ) ^ e * (4 * F ^ (e + 1)) := by ring
  have hY : 1 ≤ (b.factorial : ℝ) / F := (one_le_div hF).mpr hX'
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (b.factorial : ℝ) / F := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min 1 (c ^ 2 / 4) := ⟨_, rfl⟩
  rw [← hFdef, ← hYdef, ← hmdef]
  rw [← hYdef] at hkey hY
  have hY0 : 0 < Y := by linarith
  have hm0 : 0 < m := by
    rw [hmdef]
    exact lt_min one_pos (div_pos (pow_pos hc 2) (by norm_num))
  have hm1 : m ≤ 1 := by rw [hmdef]; exact min_le_left _ _
  have hma : m ≤ c ^ 2 / 4 := by rw [hmdef]; exact min_le_right _ _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have he0 : e ≠ 0 := by omega
  by_contra hlt
  have hlt' : (R : ℝ) < m * Y := not_le.mp hlt
  -- `R^e < (m Y)^e ≤ m Y^e ≤ (c²/4) Y^e ≤ (c²/4) Y^{e+1} ≤ R^e`
  have h1 : (R : ℝ) ^ e < (m * Y) ^ e := pow_lt_pow_left₀ hlt' hR0 he0
  have h2 : m ^ e ≤ m := pow_le_of_le_one hm0.le hm1 he0
  have h3 : (m * Y) ^ e = m ^ e * Y ^ e := mul_pow m Y e
  have h4 : m ^ e * Y ^ e ≤ m * Y ^ e := mul_le_mul_of_nonneg_right h2 (pow_nonneg hY0.le e)
  have h5 : m * Y ^ e ≤ c ^ 2 / 4 * Y ^ e := mul_le_mul_of_nonneg_right hma (pow_nonneg hY0.le e)
  have h6 : Y ^ e ≤ Y ^ (e + 1) := pow_le_pow_right₀ hY (by omega)
  have h7 : c ^ 2 / 4 * Y ^ e ≤ c ^ 2 / 4 * Y ^ (e + 1) :=
    mul_le_mul_of_nonneg_left h6 (div_nonneg (sq_nonneg c) (by norm_num))
  linarith

end GwExponent.Algebra

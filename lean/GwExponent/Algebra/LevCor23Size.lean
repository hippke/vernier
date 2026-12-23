-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevCor23
import GwExponent.Algebra.ProdAdvBound

/-!
# Cor 2.3, size form: with FACTORS (3.0) on the cheap factor

Source: LEVELSET.md Cor 2.3 (second claim): `s_q + 1 ≥ c² N_A / (16 K Γ(W) B_q² Λ_q)`; FACTORS (3.0) is
`l1Adv_le_advB` (part Prod).

Statement (`cor23_size`). Hypotheses of `cor23` on `(q, c')`, plus the hypotheses of `l1Adv_le_advB` on `q`
(geometric frame `C0 H^k/Dn` at every `k ≥ 8`, (F-L) degree support in `{0} ∪ [24, J1]`, cut decompositions
of every colour-coded part with rank `R j ≤ ρ j (sz + 1)` and norm `≤ N σ_q`). Then
  `c² ≤ 16 K Γ (advB C0 H Dn ρ J1)² N² (sz + 1)`.

Plan. `cor23` gives `c² ≤ 16 K Γ γ₁(q)²`; `l1Adv_le_advB` gives `0 ≤ γ₁(q) ≤ advB · N · √(sz+1)`
(`0 ≤ l1Adv`: `div_nonneg`, `lev_eθ_nonneg`/`abs_nonneg`); square (`pow_le_pow_left₀`, `mul_pow`,
`Real.sq_sqrt`); `16 K Γ ≥ 0` (`K ≥ 1` from `lev_spread_K_ge_one`; `Γ ≥ 0` since `c² > 0` forces
`16KΓγ₁² > 0`), `mul_le_mul_of_nonneg_left`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem cor23_size (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {q c' : (ι → Bool) → ℝ}
    (hq : DepOn A q) (hc' : DepOn B c') (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {Γ : ℝ}
    (hΓ : eθ (fun θ => shift μ c' θ ^ 2) ≤ Γ * nullVar c') {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread μ (fun x => centre q x * centre c' x) c K)
    {C0 H Dn : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < Dn)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / Dn))
    {J1 : ℕ} (hFL : ∀ S : Finset ι, walsh q S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (R : ℕ → ℕ) {sz N : ℝ} (hsz : 0 ≤ sz) (hR : ∀ j ∈ Icc 24 J1, (R j : ℝ) ≤ ρ j * (sz + 1))
    (hdec : ∀ j ∈ Icc 24 J1, ∀ χ : ι → Fin j, ∃ (Kd : ℕ) (Ts : Fin Kd → (Fin j → ι) → ℝ)
        (Ac : Fin Kd → Finset (Fin j)),
        IsCutDecomp (R j) (colTensor q χ) Ts Ac ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar q)) :
    c ^ 2 ≤ 16 * K * Γ * (advB C0 H Dn ρ J1 ^ 2 * N ^ 2 * (sz + 1)) := by
  have h23 : c ^ 2 ≤ 16 * K * Γ * l1Adv μ q ^ 2 :=
    cor23 μ hAB hq hc' hσq hσc hΓ hc hsp
  have hF : l1Adv μ q ≤ advB C0 H Dn ρ J1 * N * Real.sqrt (sz + 1) :=
    l1Adv_le_advB μ hC0 hH hD hfr q hσq hFL ρ R hsz hR hdec
  have hγ0 : 0 ≤ l1Adv μ q :=
    div_nonneg (lev_eθ_nonneg fun θ => abs_nonneg _) (Real.sqrt_nonneg _)
  have hsz1 : 0 ≤ sz + 1 := by linarith
  have hsq : l1Adv μ q ^ 2 ≤ advB C0 H Dn ρ J1 ^ 2 * N ^ 2 * (sz + 1) := by
    have h := pow_le_pow_left₀ hγ0 hF 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hsz1] at h
  -- `16 K Γ ≥ 0`: otherwise `16KΓ γ₁² ≤ 0` contradicts `c² > 0`
  have h16 : 0 ≤ 16 * K * Γ := by
    by_contra hneg
    have hneg' : 16 * K * Γ < 0 := lt_of_not_ge hneg
    have hle : 16 * K * Γ * l1Adv μ q ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg'.le (sq_nonneg _)
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    linarith
  calc c ^ 2 ≤ 16 * K * Γ * l1Adv μ q ^ 2 := h23
    _ ≤ 16 * K * Γ * (advB C0 H Dn ρ J1 ^ 2 * N ^ 2 * (sz + 1)) :=
      mul_le_mul_of_nonneg_left hsq h16

end GwExponent.Algebra

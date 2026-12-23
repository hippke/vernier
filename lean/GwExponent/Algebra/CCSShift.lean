-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSSign
import GwExponent.Algebra.CCSUpper
import GwExponent.Algebra.CCSFactor
import GwExponent.Algebra.CCSListSum

/-!
# Thm A: two-sided bound on the shift of the colour-coded product (package `CCSShift`)

**Statement** (CCSPREAD.md sect. 2, Thm A). `Θ` finite nonempty, `μ : Θ → ι → ℝ`, `D = 2^d` with `d ≥ 4`
(so `D ≥ 16` and `D` even), `0 ≤ η ≤ 1`, `H > 0`, and
* (H) `⟨μ_θ, μ_θ⟩ = H` for all `θ`;
* (G_η) `GEta μ addr d e η H`;
* (F) `∑_θ ⟨μ_θ*, μ_θ⟩^16 ≤ C_F H^16` for all `θ*`.
Then for every `θ*`, with `A = (H/D)^D`, `r(θ*) = P(μ_θ*) = ccPoly univ.toList 1 μ addr d e (μ θ*)`:

  `A · ccsLow D N η ≤ r(θ*) ≤ A · ccsUp D N η C_F`,  `N = card Θ`.

Proof plan (follow the notes' proof).
1. `ccPoly_univ` turns `r(θ*)` into `∑_θ ∏_{c<D} ⟨μ_θ, μ_θ*⟩_c`; `prod_ccLin_factor` (with `H ≠ 0`) turns each
   product into `A · ∏_c x_c(θ)`, `x_c(θ) = D ⟨μ_θ, μ_θ*⟩_c / H`; pull `A` out (`Finset.mul_sum`).
2. Put `y(θ) = ⟨μ_θ, μ_θ*⟩ / H`. Then `|x_c(θ) - y(θ)| ≤ η` (divide (G_η) by `H > 0`: `abs_div`, `div_le_iff₀`,
   `sub_div`) and `|y(θ)| ≤ 1` (`ovl_abs_le`, `abs_div`, `div_le_one`). At `θ = θ*`, `y = 1` (`hnorm`, `div_self`).
3. Lower bound: `Finset.sum_eq_add_sum_diff_singleton` (or `Finset.add_sum_erase`) at `θ*`; the diagonal term is
   `≥ (1-η)^D` (`prod_ge_diag`), each other term `≥ -(2η)^D` (`prod_ge_neg_two_eta`, `Even (2^d)` from `d ≥ 1`:
   `Nat.even_pow.2 ⟨even_two, by omega⟩`); the number of other terms is `N - 1 ≤ N`
   (`Finset.card_erase_of_mem`, `Finset.sum_le_sum`, `Finset.sum_const`), and `(2η)^D ≥ 0`. Hence
   `∑_θ ∏ x ≥ (1-η)^D - N (2η)^D` and multiply by `A > 0` (`mul_le_mul_of_nonneg_left`).
4. Upper bound: `∏ x ≤ |∏ x| ≤ e y^16 + ((D+1)η)^D` (`le_abs_self`, `prod_abs_le_frame` with `16 ≤ 2^d`:
   `Nat.pow_le_pow_right` from `d ≥ 4`, `2^4 = 16`); sum over `θ` (`Finset.sum_le_sum`, `Finset.sum_add_distrib`,
   `Finset.mul_sum`, `Finset.sum_const`, `card_univ`); `∑_θ y(θ)^16 = (∑_θ ⟨μ_θ*, μ_θ⟩^16)/H^16 ≤ C_F`
   (`ovl_comm`, `div_pow`, `Finset.sum_div`, `div_le_iff₀`, `hF`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

/-- Lower bound for a sum: if the diagonal term `F θs` is at least `p` and every other term is at least `-q`
(`q ≥ 0`), then `∑_θ F θ ≥ p - N q` with `N = card Θ`. -/
private lemma sum_ge_diag_sub {Θ : Type*} [Fintype Θ] (θs : Θ) (F : Θ → ℝ) {p q : ℝ} (hq : 0 ≤ q)
    (hd : p ≤ F θs) (ho : ∀ θ, θ ≠ θs → -q ≤ F θ) :
    p - (Fintype.card Θ : ℝ) * q ≤ ∑ θ, F θ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ θs)]
  have h1 : ∑ θ ∈ Finset.univ.erase θs, (-q) ≤ ∑ θ ∈ Finset.univ.erase θs, F θ :=
    Finset.sum_le_sum fun θ hθ => ho θ (Finset.ne_of_mem_erase hθ)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hc : ((Finset.univ.erase θs).card : ℝ) ≤ (Fintype.card Θ : ℝ) := by
    rw [← Finset.card_univ]
    exact_mod_cast Finset.card_erase_le
  have h2 : ((Finset.univ.erase θs).card : ℝ) * q ≤ (Fintype.card Θ : ℝ) * q :=
    mul_le_mul_of_nonneg_right hc hq
  linarith

theorem ccs_shift_bounds [Nonempty Θ] (μ : Θ → ι → ℝ) (addr : ι → ℕ) {d e : ℕ} (hd : 4 ≤ d)
    {η H CF : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hH : 0 < H)
    (hnorm : ∀ θ, ovl (μ θ) (μ θ) = H) (hG : GEta μ addr d e η H)
    (hF : ∀ θs : Θ, ∑ θ, ovl (μ θs) (μ θ) ^ 16 ≤ CF * H ^ 16) (θs : Θ) :
    (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsLow (2 ^ d) (Fintype.card Θ) η ≤
        ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θs) ∧
      ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θs) ≤
        (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsUp (2 ^ d) (Fintype.card Θ) η CF := by
  unfold GEta at hG
  have hD16 : 16 ≤ 2 ^ d := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hDeven : Even (2 ^ d) := Nat.even_pow.2 ⟨even_two, by omega⟩
  have hHne : H ≠ 0 := hH.ne'
  have hD0 : (0 : ℝ) < 2 ^ d := by positivity
  -- Each restricted normalised overlap is within η of the full normalised overlap.
  have hclose : ∀ θ, ∀ c < 2 ^ d,
      |(2 : ℝ) ^ d * ccLin (μ θ) addr e c (μ θs) / H - ovl (μ θ) (μ θs) / H| ≤ η := by
    intro θ c hc
    rw [← sub_div, abs_div, abs_of_pos hH, div_le_iff₀ hH]
    exact hG θ θs c hc
  -- The normalised overlaps are bounded by 1 (Cauchy-Schwarz).
  have hbd : ∀ θ, |ovl (μ θ) (μ θs) / H| ≤ 1 := by
    intro θ
    rw [abs_div, abs_of_pos hH, div_le_one hH]
    exact ovl_abs_le μ hnorm θ θs
  -- At θ = θs the diagonal normalised overlap is exactly 1.
  have hdiag_close : ∀ c < 2 ^ d,
      |(2 : ℝ) ^ d * ccLin (μ θs) addr e c (μ θs) / H - 1| ≤ η := by
    intro c hc
    have h := hclose θs c hc
    rwa [hnorm θs, div_self hHne] at h
  -- Factor the product of restricted overlaps into `A` times the normalised products.
  have hP : ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θs) =
      (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ∑ θ, ∏ c ∈ Finset.range (2 ^ d),
        ((2 : ℝ) ^ d * ccLin (μ θ) addr e c (μ θs) / H) := by
    rw [ccPoly_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => prod_ccLin_factor (μ θ) (μ θs) addr d e hHne
  have hA : 0 ≤ (H / (2 : ℝ) ^ d) ^ (2 ^ d) := pow_nonneg (div_nonneg hH.le hD0.le) _
  rw [hP]
  refine ⟨?_, ?_⟩
  · -- Lower bound: diagonal term ≥ (1-η)^D, the other N-1 terms ≥ -(2η)^D.
    refine mul_le_mul_of_nonneg_left ?_ hA
    unfold ccsLow
    have hq : 0 ≤ (2 * η) ^ (2 ^ d) := pow_nonneg (by linarith) _
    refine sum_ge_diag_sub θs _ hq ?_ ?_
    · exact prod_ge_diag hη1 (fun c => (2 : ℝ) ^ d * ccLin (μ θs) addr e c (μ θs) / H) hdiag_close
    · intro θ _
      exact prod_ge_neg_two_eta hDeven (fun c => (2 : ℝ) ^ d * ccLin (μ θ) addr e c (μ θs) / H)
        (hclose θ)
  · -- Upper bound: each term ≤ e y^16 + ((D+1)η)^D, and ∑_θ y^16 ≤ C_F.
    refine mul_le_mul_of_nonneg_left ?_ hA
    unfold ccsUp
    have hpt : ∀ θ, ∏ c ∈ Finset.range (2 ^ d), ((2 : ℝ) ^ d * ccLin (μ θ) addr e c (μ θs) / H) ≤
        Real.exp 1 * (ovl (μ θ) (μ θs) / H) ^ 16 + ((((2 ^ d : ℕ) : ℝ) + 1) * η) ^ (2 ^ d) := by
      intro θ
      exact le_trans (le_abs_self _)
        (prod_abs_le_frame hD16 hη0 (hbd θ) (fun c => (2 : ℝ) ^ d * ccLin (μ θ) addr e c (μ θs) / H)
          (hclose θ))
    have hy16 : ∑ θ, (ovl (μ θ) (μ θs) / H) ^ 16 ≤ CF := by
      have hsum : ∑ θ, (ovl (μ θ) (μ θs) / H) ^ 16 = (∑ θ, ovl (μ θs) (μ θ) ^ 16) / H ^ 16 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [ovl_comm (μ θ) (μ θs), div_pow]
      rw [hsum, div_le_iff₀ (pow_pos hH 16)]
      exact hF θs
    have hup := Finset.sum_le_sum fun θ (_ : θ ∈ (Finset.univ : Finset Θ)) => hpt θ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hup
    have hmul := mul_le_mul_of_nonneg_left hy16 (Real.exp_pos 1).le
    linarith

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutColCount
import GwExponent.Algebra.Walsh

/-!
# Colour coding (package `CutColAvg`)

`∑_χ F_j^χ = j! j^{|ι|-j} F_j` (i.e. `E_χ f_j^χ = (j!/j^j) f_j`), hence: if `E_θ |F_j^χ(μ_θ)| ≤ B` for every
colouring `χ`, then `E_θ |F_j(μ_θ)| ≤ (j^j/j!) B ≤ e^j B`.
Source: LOWER.md sect. 3.2 (colour coding [proved]).

Proof plan.
1. `colour_avg`: unfold `colPart`, `degPart`; swap `∑_χ ∑_S` into `∑_{|S|=j} (#{χ : InjOn χ S}) f̂(S) y^S`
   (`Finset.sum_comm'` or `Finset.sum_filter` + `Finset.sum_comm`, `Finset.sum_boole`), then
   `card_colourings`. No hypothesis on `j`: for `j > |ι|` both sides are `0` (empty `powersetCard`).
2. `colour_bound`: if `j > |ι|`, `degPart_eq_zero_of_gt` gives `0` on the left and `B ≥ 0` follows from
   `hB (fun _ => ⟨0, hj⟩)` (`eθ` of `|·|` is `≥ 0`). If `j ≤ |ι|`: by step 1,
   `F_j = (∑_χ F_j^χ) / (j! j^{|ι|-j})`; triangle inequality (`Finset.abs_sum_le_sum_abs`), `eθ` linear and
   monotone, `∑_χ B = j^{|ι|} B` (`Fintype.card_fun`, `Fintype.card_fin`), and
   `j^{|ι|} / (j! j^{|ι|-j}) = j^j / j!` (`pow_sub₀` or `← pow_add`, `Nat.sub_add_cancel`).
3. `colour_bound_exp`: `Real.pow_div_factorial_le_exp` (`(j:ℝ)^j / j! ≤ exp j`) and `B ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem colour_avg (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    ∑ χ : ι → Fin j, colPart f χ y =
      ((j.factorial : ℝ) * (j : ℝ) ^ (Fintype.card ι - j)) * degPart f j y := by
  classical
  unfold colPart degPart
  rw [Finset.mul_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S.card = j := (Finset.mem_powersetCard.1 hS).2
  have hite : ∀ χ : ι → Fin j,
      (if Set.InjOn χ (↑S : Set ι) then walsh f S * ∏ i ∈ S, y i else 0) =
        (if Set.InjOn χ (↑S : Set ι) then (1 : ℝ) else 0) * (walsh f S * ∏ i ∈ S, y i) :=
    fun χ => by split_ifs <;> simp
  have hcount : (∑ χ : ι → Fin j, if Set.InjOn χ (↑S : Set ι) then (1 : ℝ) else 0) =
      (j.factorial : ℝ) * (j : ℝ) ^ (Fintype.card ι - j) := by
    rw [Finset.sum_boole]
    have h := card_colourings S hS'
    exact_mod_cast h
  rw [Finset.sum_congr rfl (fun χ _ => hite χ), ← Finset.sum_mul, hcount]

/-- The uniform expectation is monotone for pointwise inequalities. -/
private lemma cab_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform expectation is nonnegative for nonnegative integrands. -/
private lemma cab_eθ_nonneg {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ := by
  unfold eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform expectation is linear in a constant factor. -/
private lemma cab_eθ_const_mul (c : ℝ) (φ : Θ → ℝ) : eθ (fun θ => c * φ θ) = c * eθ φ := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The uniform expectation of a finite sum is the sum of the expectations. -/
private lemma cab_eθ_sum {κ : Type*} (s : Finset κ) (g : κ → Θ → ℝ) :
    eθ (fun θ => ∑ k ∈ s, g k θ) = ∑ k ∈ s, eθ (g k) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- The bound `B` is nonnegative: it dominates an expectation of absolute values. -/
private lemma cab_B_nonneg (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j) {B : ℝ}
    (hB : ∀ χ : ι → Fin j, eθ (fun θ => |colPart f χ (μ θ)|) ≤ B) : 0 ≤ B :=
  (cab_eθ_nonneg fun _ => abs_nonneg _).trans (hB fun _ => ⟨0, hj⟩)

theorem colour_bound (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j) {B : ℝ}
    (hB : ∀ χ : ι → Fin j, eθ (fun θ => |colPart f χ (μ θ)|) ≤ B) :
    eθ (fun θ => |degPart f j (μ θ)|) ≤ ((j : ℝ) ^ j / (j.factorial : ℝ)) * B := by
  have hB0 : 0 ≤ B := cab_B_nonneg μ f hj hB
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  by_cases hjn : j ≤ Fintype.card ι
  · -- main case: `c |F_j| ≤ ∑_χ |F_j^χ|` pointwise, with `c = j! j^{n-j}`
    set c : ℝ := (j.factorial : ℝ) * (j : ℝ) ^ (Fintype.card ι - j) with hc_def
    have hc : 0 < c := by
      rw [hc_def]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      positivity
    have hpt : ∀ θ, c * |degPart f j (μ θ)| ≤ ∑ χ : ι → Fin j, |colPart f χ (μ θ)| := by
      intro θ
      calc c * |degPart f j (μ θ)| = |c * degPart f j (μ θ)| := by
            rw [abs_mul, abs_of_pos hc]
        _ = |∑ χ : ι → Fin j, colPart f χ (μ θ)| := by rw [colour_avg]
        _ ≤ ∑ χ : ι → Fin j, |colPart f χ (μ θ)| := Finset.abs_sum_le_sum_abs _ _
    have hsum : eθ (fun θ => ∑ χ : ι → Fin j, |colPart f χ (μ θ)|) ≤
        ∑ χ : ι → Fin j, B := by
      rw [cab_eθ_sum]
      exact Finset.sum_le_sum fun χ _ => hB χ
    have hcount : ∑ χ : ι → Fin j, B = (j : ℝ) ^ (Fintype.card ι) * B := by
      simp [Finset.sum_const, Fintype.card_fin]
    have hmain : c * eθ (fun θ => |degPart f j (μ θ)|) ≤ c * (((j : ℝ) ^ j / (j.factorial : ℝ)) * B) := by
      rw [← cab_eθ_const_mul]
      have h1 := cab_eθ_mono hpt
      have h2 : c * (((j : ℝ) ^ j / (j.factorial : ℝ)) * B) = (j : ℝ) ^ (Fintype.card ι) * B := by
        have hpow : (j : ℝ) ^ (Fintype.card ι) = (j : ℝ) ^ (Fintype.card ι - j) * (j : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
        rw [hc_def, hpow]
        field_simp
      rw [h2]
      exact h1.trans (hsum.trans hcount.le)
    exact le_of_mul_le_mul_left hmain hc
  · -- degenerate case: `j > |ι|`, so `F_j = 0`
    have hj' : Fintype.card ι < j := Nat.lt_of_not_le hjn
    have h0 : eθ (fun θ => |degPart f j (μ θ)|) = 0 := by
      simp [degPart_eq_zero_of_gt f hj', eθ]
    rw [h0]
    exact mul_nonneg (by positivity) hB0

theorem colour_bound_exp (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j) {B : ℝ}
    (hB : ∀ χ : ι → Fin j, eθ (fun θ => |colPart f χ (μ θ)|) ≤ B) :
    eθ (fun θ => |degPart f j (μ θ)|) ≤ Real.exp j * B := by
  have hB0 : 0 ≤ B := cab_B_nonneg μ f hj hB
  have hexp : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp j :=
    Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg _) j
  exact (colour_bound μ f hj hB).trans (mul_le_mul_of_nonneg_right hexp hB0)

end GwExponent.Algebra

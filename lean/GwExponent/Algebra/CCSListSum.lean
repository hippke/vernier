-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSCS

/-!
# The matched colour-coded product over all labels: list sums as finset sums (package `CCSListSum`)

With `l = univ.toList`, weights `1` and matched forms `a = μ`:
* `ccPoly_univ`: `ccPoly univ.toList 1 μ addr d e y = ∑_θ ∏_{c<2^d} ⟨μ_θ, y⟩_c`.
* `ccVar_univ`: `ccVar univ.toList 1 μ addr d e = ∑_θ' ccPoly univ.toList 1 μ addr d e (μ θ')`
  (CCSPREAD Lemma 1 (b): `σ² = ∑_θ' r(θ')`; uses the symmetry `⟨μ_θ, μ_θ'⟩_c = ⟨μ_θ', μ_θ⟩_c`).
* `ccVar_univ_eq`: `ccVar … = card Θ · eθ (fun θ => ccPoly … (μ θ))` (`σ² = N · gap`).

Proof plan.
* `ccPoly_univ`: `unfold ccPoly`; `one_mul` inside the map (`List.map_congr_left`, `simp`), then `Finset.sum_toList`
  (`(s.toList.map f).sum = ∑ x ∈ s, f x`; in Mathlib `Finset.sum_toList`, or `Finset.sum_map_toList`;
  `simp [Finset.sum_toList]` usually closes it).
* `ccVar_univ`: `unfold ccVar`; inner and outer list sums to finset sums as above, `mul_one`;
  swap the order of summation (`Finset.sum_comm`) and use `ccLin_comm` in each factor (`Finset.prod_congr`), then
  fold with `ccPoly_univ` at `y = μ θ'`.
* `ccVar_univ_eq`: `unfold eθ`; `field_simp` with `card Θ ≠ 0` (`Fintype.card_ne_zero`), then `ccVar_univ`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

theorem ccPoly_univ (μ : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) (y : ι → ℝ) :
    ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e y =
      ∑ θ, ∏ c ∈ range (2 ^ d), ccLin (μ θ) addr e c y := by
  unfold ccPoly
  simp only [one_mul]
  exact Finset.sum_map_toList _ _

theorem ccVar_univ (μ : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    ccVar (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e =
      ∑ θ', ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ') := by
  unfold ccVar
  simp only [one_mul, Finset.sum_map_toList]
  simp only [ccPoly_univ]
  exact Finset.sum_comm

theorem ccVar_univ_eq [Nonempty Θ] (μ : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    ccVar (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e =
      (Fintype.card Θ : ℝ) * eθ (fun θ => ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ)) := by
  have hc : (Fintype.card Θ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ccVar_univ]
  unfold eθ
  field_simp

end GwExponent.Algebra

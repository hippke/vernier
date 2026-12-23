-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Cauchy-Schwarz for overlaps and symmetry of restricted overlaps (package `CCSCS`)

* `ovl_abs_le`: if `⟨μ_θ, μ_θ⟩ = H` for every label, then `|⟨μ_θ, μ_θ'⟩| ≤ H`.
* `ovl_comm`, `ccLin_comm`: `⟨a, b⟩ = ⟨b, a⟩` and `⟨a, b⟩_c = ⟨b, a⟩_c`.

Source: CCSPREAD.md sect. 2, proof of Thm A ("|y| ≤ 1 by Cauchy-Schwarz and (H)").

Proof plan.
* `ovl_abs_le`: `abs_le_of_sq_le_sq'`-style: `(∑ aᵢbᵢ)² ≤ (∑ aᵢ²)(∑ bᵢ²) = H²`
  (`Finset.inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`), then `abs_le_of_sq_le_sq` /
  `sq_le_sq'` with `0 ≤ H` (`H = ∑ μ_θ i² ≥ 0`, `Finset.sum_nonneg`, `sq_nonneg`). Unfold `ovl`; note `μ θ i ^ 2`
  vs `μ θ i * μ θ i` (`sq`).
* `ovl_comm`: `unfold ovl; simp [mul_comm]` (`Finset.sum_congr`).
* `ccLin_comm`: `unfold ccLin; exact Finset.sum_congr rfl fun i _ => mul_comm _ _`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*}

/-- A self-overlap is a sum of squares, hence nonnegative. -/
private theorem ovl_self_nonneg (a : ι → ℝ) : 0 ≤ ovl a a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

/-- Cauchy-Schwarz for the overlap: `⟨a, b⟩² ≤ ⟨a, a⟩ ⟨b, b⟩`. -/
private theorem ovl_sq_le (a b : ι → ℝ) : ovl a b ^ 2 ≤ ovl a a * ovl b b := by
  unfold ovl
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  simpa [sq] using h

theorem ovl_abs_le (μ : Θ → ι → ℝ) {H : ℝ} (hH : ∀ θ, ovl (μ θ) (μ θ) = H) (θ θ' : Θ) :
    |ovl (μ θ) (μ θ')| ≤ H := by
  have h := ovl_sq_le (μ θ) (μ θ')
  rw [hH θ, hH θ'] at h
  have hH0 : 0 ≤ H := hH θ ▸ ovl_self_nonneg (μ θ)
  exact abs_le_of_sq_le_sq (by nlinarith) hH0

theorem ovl_comm (a b : ι → ℝ) : ovl a b = ovl b a := by
  unfold ovl
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem ccLin_comm (a b : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) :
    ccLin a addr e c b = ccLin b addr e c a := by
  unfold ccLin
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end GwExponent.Algebra

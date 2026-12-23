-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtDefs

/-!
# Part Yt, package `YtUniform`: centred uniform sampling is a lattice sampling

Source: THEOREM.md sect. 1 ("B is the uniform sample rate ... t_j lie in the centered observation interval").

Statements.
* `ytUniform_eq`: `ytUniform n B = ytTimes (-(n-1)/(2B)) B (j ↦ j)` for `B ≠ 0`.
* `yt_fin_cast_injective`: `j ↦ (j : ℤ)` is injective on `Fin n`.
* `ytUniform_bound`: if `B > 0` and `n ≤ B T + 1` then every `|ytUniform n B j| ≤ T/2`.

Plan.
* `ytUniform_eq`: `funext j`; unfold; `push_cast`; `field_simp`; `ring`.
* `yt_fin_cast_injective`: `intro a b h; exact Fin.ext (by exact_mod_cast h)` (`Int.ofNat_inj`).
* `ytUniform_bound`: `0 ≤ (j:ℝ) ≤ n - 1` (`Fin.is_lt`, `Nat.cast_le`, `Nat.cast_sub`/`Nat.le_sub_one_of_lt`);
  hence `|j - (n-1)/2| ≤ (n-1)/2 ≤ B T / 2` (`abs_le`, `linarith`); `abs_div`, `abs_of_pos hB`,
  `div_le_iff₀ hB`, `linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem ytUniform_eq (n : ℕ) {B : ℝ} (hB : B ≠ 0) :
    ytUniform n B = ytTimes (-(((n : ℝ) - 1) / (2 * B))) B (fun j : Fin n => ((j : ℕ) : ℤ)) := by
  funext j
  unfold ytUniform ytTimes
  push_cast
  field_simp
  ring

theorem yt_fin_cast_injective (n : ℕ) : Function.Injective (fun j : Fin n => ((j : ℕ) : ℤ)) := by
  intro a b h
  have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
  exact Fin.ext (by exact_mod_cast h')

theorem ytUniform_bound {n : ℕ} {B T : ℝ} (hB : 0 < B) (hn : (n : ℝ) ≤ B * T + 1) (j : Fin n) :
    |ytUniform n B j| ≤ T / 2 := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by
    have : (j : ℕ) + 1 ≤ n := j.is_lt
    exact_mod_cast this
  have hab : |(j : ℝ) - ((n : ℝ) - 1) / 2| ≤ ((n : ℝ) - 1) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnT : ((n : ℝ) - 1) / 2 ≤ B * T / 2 := by linarith
  unfold ytUniform
  rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
  nlinarith

end GwExponent.Algebra

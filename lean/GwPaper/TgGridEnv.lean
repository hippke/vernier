-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: lower envelopes from grid values (cell minima minus Lipschitz margins, running minima)

Sub-part Tg (group Ct), package `TgGridEnv`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S4 (table `abar`: cell minima minus `L_x h_x/2 + L_y h_y/2`, running minima outward, clipping at 0; `W_s := max(0, abar - zeta)^2 <= |amplitude_s|^2`); N2 SC-A item 3.

## Statement
* `tg_grid_env`: if `|F x y - F x' y'| ≤ Lx|x-x'| + Ly|y-y'|`, every point of the cell `[x0,x0+hx]×[y0,y0+hy]` has
  `F ≥ min(4 corner values) - (Lx hx/2 + Ly hy/2)`.
* `tg_runmin_le`, `tg_runmin_anti`: the running minimum of a table is below each entry and antitone.
* `tg_env_sq`: `abar - ζ ≤ ‖A‖ ⟹ max(0, abar - ζ)² ≤ ‖A‖²`.

## Proof plan
* grid: choose the corner `(xc, yc)` with `|x - xc| ≤ hx/2`, `|y - yc| ≤ hy/2` (cases `x ≤ x0 + hx/2`, `y ≤ y0 + hy/2`);
  `abs_sub_le_iff`, `min_le_left/right`, `linarith` with `hF x y xc yc` and `mul_le_mul_of_nonneg_left`.
* runmin: `Finset.inf'_le` (`Finset.self_mem_range_succ`), antitone by `Finset.inf'_mono` (`Finset.range_subset.2`).
* env: `max_le` cases, `pow_le_pow_left₀` (`sq_le_sq'`), `norm_nonneg`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_grid_env (F : ℝ → ℝ → ℝ) (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hF : ∀ x y x' y', |F x y - F x' y'| ≤ Lx * |x - x'| + Ly * |y - y'|)
    (x0 y0 hx hy x y : ℝ) (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hxm : x ∈ Icc x0 (x0 + hx)) (hym : y ∈ Icc y0 (y0 + hy)) :
    min (min (F x0 y0) (F (x0 + hx) y0)) (min (F x0 (y0 + hy)) (F (x0 + hx) (y0 + hy))) -
      (Lx * hx / 2 + Ly * hy / 2) ≤ F x y := by
  have key : ∀ xc yc : ℝ, |x - xc| ≤ hx / 2 → |y - yc| ≤ hy / 2 → F xc yc - (Lx * hx / 2 + Ly * hy / 2) ≤ F x y := by
    intro xc yc hxc hyc
    have h1 := hF x y xc yc
    have h2 : Lx * |x - xc| ≤ Lx * (hx / 2) := mul_le_mul_of_nonneg_left hxc hLx
    have h3 : Ly * |y - yc| ≤ Ly * (hy / 2) := mul_le_mul_of_nonneg_left hyc hLy
    have h4 := (abs_le.mp h1).1
    linarith
  have hxex : ∃ xc : ℝ, (xc = x0 ∨ xc = x0 + hx) ∧ |x - xc| ≤ hx / 2 := by
    rcases le_total x (x0 + hx / 2) with h | h
    · exact ⟨x0, Or.inl rfl, abs_le.mpr ⟨by linarith [hxm.1], by linarith⟩⟩
    · exact ⟨x0 + hx, Or.inr rfl, abs_le.mpr ⟨by linarith, by linarith [hxm.2]⟩⟩
  have hyex : ∃ yc : ℝ, (yc = y0 ∨ yc = y0 + hy) ∧ |y - yc| ≤ hy / 2 := by
    rcases le_total y (y0 + hy / 2) with h | h
    · exact ⟨y0, Or.inl rfl, abs_le.mpr ⟨by linarith [hym.1], by linarith⟩⟩
    · exact ⟨y0 + hy, Or.inr rfl, abs_le.mpr ⟨by linarith, by linarith [hym.2]⟩⟩
  obtain ⟨xc, hxc, hxd⟩ := hxex
  obtain ⟨yc, hyc, hyd⟩ := hyex
  have k := key xc yc hxd hyd
  have m : min (min (F x0 y0) (F (x0 + hx) y0)) (min (F x0 (y0 + hy)) (F (x0 + hx) (y0 + hy))) ≤ F xc yc := by
    rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl <;> simp [min_le_iff]
  linarith

theorem tg_runmin_le (f : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 1)).inf' ⟨n, Finset.self_mem_range_succ n⟩ f ≤ f n := by
  exact Finset.inf'_le f (Finset.self_mem_range_succ n)

theorem tg_runmin_anti (f : ℕ → ℝ) :
    Antitone (fun n : ℕ => (Finset.range (n + 1)).inf' ⟨n, Finset.self_mem_range_succ n⟩ f) := by
  intro m n hmn
  exact Finset.inf'_mono f (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)) _

theorem tg_env_sq (abar ζ : ℝ) (A : ℂ) (h : abar - ζ ≤ ‖A‖) : max 0 (abar - ζ) ^ 2 ≤ ‖A‖ ^ 2 := by
  have h0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hm : max 0 (abar - ζ) ≤ ‖A‖ := max_le h0 h
  exact pow_le_pow_left₀ (le_max_left _ _) hm 2

end GwPaper.Ct

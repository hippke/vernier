-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdFin4

/-!
# Part Yd, package YdPairCoords: pair coordinates for the balanced four-time map

Statements:
* `yd_pair_sub`: `∫∫ G(x₀, x₁) dx₀ dx₁ = ∫∫ G(v + h/2, v - h/2) dh dv` (Jacobian 1);
* `yd_cubicp_pair`: `p(v + h/2) - p(v - h/2) = cubicP (h, v)`;
* `yd_yeF_pt`, `yd_yeH4_pt`: in pair coordinates `yeF yeEps4 = cubicP (h₁, v₁) + cubicP (h₂, v₂)` and
  `yeH4 = h₁ + h₂`;
* `yd_four_pair`: `∫_{ℝ⁴} Ψ = ∫∫∫∫ Ψ(ydPt h₁ v₁ h₂ v₂) dh₁ dv₁ dh₂ dv₂`.
Source: EXTENSION.md sect. C ("Pair a positive time with a negative one twice"); the same change of variables as
`phiMap` in `Footprint/SixthMoment.lean` (private there).

Proof plan:
* `yd_pair_sub`: only translations and Tonelli. `lintegral_lintegral_swap` (measurability from `hG`) gives
  `∫ dx₁ ∫ dx₀`; for fixed `x₁`, `lintegral_add_right_eq_self (fun x0 => G x0 x1) x1` turns the inner integral into
  `∫ dh G (h + x₁) x₁`; swap again to `∫ dh ∫ dx₁ G (h + x₁) x₁`; for fixed `h`,
  `lintegral_add_right_eq_self (fun x1 => G (h + x1) x1) (-(h / 2))` gives `∫ dv G (h + (v + -(h/2))) (v + -(h/2))`;
  finish with `congr` and `ring_nf` (`h + (v + -(h/2)) = v + h/2`, `v + -(h/2) = v - h/2`).
* `yd_cubicp_pair`: `simp only [cubicp, cubicP, Prod.mk_sub_mk, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩`.
* `yd_yeF_pt`: `simp only [yeF, Fin.sum_univ_four, yeEps4, yeSgn, ydPt]` (the `Matrix.cons_val_*` simp lemmas
  evaluate `![…] i`), then `one_smul`, `neg_smul`, and `← yd_cubicp_pair`; close by `abel` or by `Prod.ext` + `ring`.
* `yd_yeH4_pt`: `simp [yeH4, ydPt]; ring`.
* `yd_four_pair`: `yd_lintegral_fin4`, then for fixed `x₀ x₁` apply `yd_pair_sub` to `(x₂, x₃)` (function
  `fun x2 x3 => Ψ ![x0, x1, x2, x3]`), then `yd_pair_sub` to `(x₀, x₁)` with
  `G x0 x1 = ∫⁻ h2, ∫⁻ v2, Ψ ![x0, x1, v2 + h2/2, v2 - h2/2]` (measurable by
  `Measurable.lintegral_prod_right'` twice); the result is `Ψ (ydPt h1 v1 h2 v2)` by `rfl` / `simp [ydPt]`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The map `((p, x₂), x₃) ↦ (p₁, p₂, x₂, x₃)` into `Fin 4 → ℝ` is measurable. -/
private lemma yd_meas_vec4 :
    Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => ![q.1.1.1, q.1.1.2, q.1.2, q.2]) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i <;> fun_prop

/-- Measurability of `p ↦ ∫∫ Ψ(p₁, p₂, x₂, x₃)` (Tonelli, twice). -/
private lemma yd_meas_inner (Ψ : (Fin 4 → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ x2, ∫⁻ x3, Ψ ![p.1, p.2, x2, x3]) := by
  have hk : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Ψ ![q.1.1.1, q.1.1.2, q.1.2, q.2]) :=
    hΨ.comp yd_meas_vec4
  have hf : Measurable (fun r : (ℝ × ℝ) × ℝ => ∫⁻ x3, Ψ ![r.1.1, r.1.2, r.2, x3]) :=
    hk.lintegral_prod_right'
  exact hf.lintegral_prod_right'

/-- Measurability of `(x₂, x₃) ↦ Ψ(a, b, x₂, x₃)` for fixed `a, b`. -/
private lemma yd_meas_inner2 (Ψ : (Fin 4 → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ => Ψ ![a, b, p.1, p.2]) := by
  refine hΨ.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i <;> fun_prop

/-- Pair coordinates on `ℝ²`: `(h, v) ↦ (v + h/2, v - h/2)` preserves Lebesgue measure. -/
theorem yd_pair_sub (G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) :
    ∫⁻ x0, ∫⁻ x1, G x0 x1 = ∫⁻ h, ∫⁻ v, G (v + h / 2) (v - h / 2) := by
  rw [lintegral_lintegral_swap hG.aemeasurable]
  have step : ∀ x1 : ℝ, ∫⁻ x0, G x0 x1 = ∫⁻ h, G (h + x1) x1 := fun x1 =>
    (lintegral_add_right_eq_self (fun x0 => G x0 x1) x1).symm
  simp_rw [step]
  have hm : Measurable (fun q : ℝ × ℝ => G (q.2 + q.1) q.1) :=
    hG.comp (show Measurable (fun q : ℝ × ℝ => (q.2 + q.1, q.1)) by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun h => ?_
  refine (lintegral_add_right_eq_self (fun x1 => G (h + x1) x1) (-(h / 2))).symm.trans ?_
  refine lintegral_congr fun v => ?_
  have e1 : h + (v + -(h / 2)) = v + h / 2 := by ring
  have e2 : v + -(h / 2) = v - h / 2 := by ring
  rw [e1, e2]

/-- `p(v + h/2) - p(v - h/2) = cubicP (h, v)`. -/
theorem yd_cubicp_pair (h v : ℝ) : cubicp (v + h / 2) - cubicp (v - h / 2) = cubicP (h, v) := by
  simp only [cubicp, cubicP, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The balanced four-time map in pair coordinates. -/
theorem yd_yeF_pt (h1 v1 h2 v2 : ℝ) :
    yeF yeEps4 (ydPt h1 v1 h2 v2) = cubicP (h1, v1) + cubicP (h2, v2) := by
  rw [← yd_cubicp_pair h1 v1, ← yd_cubicp_pair h2 v2]
  simp [yeF, Fin.sum_univ_four, yeEps4, yeSgn, ydPt]
  abel

/-- The total lag in pair coordinates. -/
theorem yd_yeH4_pt (h1 v1 h2 v2 : ℝ) : yeH4 (ydPt h1 v1 h2 v2) = h1 + h2 := by
  simp [yeH4, ydPt]

/-- Lebesgue measure on `ℝ⁴` in pair coordinates. -/
theorem yd_four_pair (Ψ : (Fin 4 → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ x, Ψ x = ∫⁻ h1, ∫⁻ v1, ∫⁻ h2, ∫⁻ v2, Ψ (ydPt h1 v1 h2 v2) := by
  rw [yd_lintegral_fin4 Ψ hΨ]
  refine (yd_pair_sub (fun x0 x1 => ∫⁻ x2, ∫⁻ x3, Ψ ![x0, x1, x2, x3])
    (yd_meas_inner Ψ hΨ)).trans ?_
  refine lintegral_congr fun h1 => lintegral_congr fun v1 => ?_
  refine (yd_pair_sub (fun x2 x3 => Ψ ![v1 + h1 / 2, v1 - h1 / 2, x2, x3])
    (yd_meas_inner2 Ψ hΨ (v1 + h1 / 2) (v1 - h1 / 2))).trans ?_
  rfl

end GwExponent.Algebra

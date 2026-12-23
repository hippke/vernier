-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrMargin
import GwExponent.Algebra.XrAnderson
import GwExponent.Algebra.XrLinTail

/-!
# The shift theorem: signal = threshold shift + Gaussian linear term (package `XrShift`)

Source: G1CORNER.md sect. 3, Steps 1 and 3 (route B'), WITHOUT the big/small split, the Lemma STIL/Hölder step and the
split level: after the Anderson reduction the whole signal enters only through `d = μᵀA⁺μ` (threshold shift, paid by
the margin lemma) and the linear term `ℓ = 2⟨A⁺μ, z⟩ ~ N(0, 4w)` (Gaussian tail). See the design report sect. 4
for why the split of G1CORNER is unnecessary.

`xr_shift`: for every spectrum `a`, signal `m`, coordinate `k` with `aₖ > 0`, `r > 0`, `V > 0` with `w ≤ V`, and every `η`:
`P_m(η ≤ Y) ≤ exp(v/2 + √v) · P₀(η ≤ Y) + exp(-r²/(8V))`, `v = (d + r)/aₖ`, `d = xrD a m`, `w = xrW a m`.

Proof plan. `xr_anderson`: replace `m` by `m⁺ = xrMask a m`. `xrPm_eq` and `xrY_add`:
`Y(z + m⁺) = Y(z) + ℓ(z) + d`, `ℓ(z) = ∑ (2 aᵢ m⁺ᵢ) zᵢ`, `∑ aᵢ (m⁺ᵢ)² = d` (`xrMask_sum_d`).
Inclusion `{η ≤ Y(z+m⁺)} ⊆ {η - (d + r) ≤ Y z} ∪ {r < ℓ z}` (if `ℓ z ≤ r` then `Y z ≥ η - d - ℓ ≥ η - d - r`).
`measure_union_le`, `ENNReal.toReal_mono`/`ENNReal.toReal_add`. First term: `xr_margin a hk (u := d + r)`
(`d ≥ 0` by `xrD_nonneg`), note `(η - (d + r))` form. Second term: `xr_lin_tail` with `cᵢ = 2 aᵢ m⁺ᵢ`,
`∑ cᵢ² = 4 w ≤ 4V` (`xrMask_sum_w`), bound `exp(-r²/(2·4V))`; `2 * (4 * V) = 8 * V`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- The null law is a probability measure (helper instance, as in `XrBasic`). -/
private instance xrShift_gNull_isProb : IsProbabilityMeasure (gNull ι) := by
  unfold gNull
  infer_instance

/-- Pointwise inclusion: if the detection event holds for `z + μ` (with `μ` the mask of `m`), then either the
threshold event `η - (d + r) ≤ Y z` holds, or the linear term `ℓ z = ∑ 2 aᵢ μᵢ zᵢ` exceeds `r`. -/
private lemma xr_shift_incl (a m : ι → ℝ) {r : ℝ} (η : ℝ) :
    {z : ι → ℝ | η ≤ xrY a (z + xrMask a m)} ⊆
      {z : ι → ℝ | η - (xrD a m + r) ≤ xrY a z} ∪
        {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i} := by
  intro z hz
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
  rw [xrY_add] at hz
  have hsd := xrMask_sum_d a m
  by_cases h : r < ∑ i, 2 * a i * xrMask a m i * z i
  · exact Or.inr h
  · left
    have h' := not_lt.mp h
    linarith

theorem xr_shift (a m : ι → ℝ) {k : ι} (hk : 0 < a k) {r V : ℝ} (hr : 0 < r) (hV : 0 < V)
    (hW : xrW a m ≤ V) (η : ℝ) :
    xrPm a m η ≤
      Real.exp ((xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k)) * xrP0 a η +
        Real.exp (-(r ^ 2) / (8 * V)) := by
  -- Step 1: Anderson reduction to the mask of `m`.
  have hand : xrPm a m η ≤ xrPm a (xrMask a m) η := xr_anderson a m η
  -- Step 2: the threshold part, via the margin lemma.
  have hu : 0 ≤ xrD a m + r := by linarith [xrD_nonneg a m]
  have hA : (gNull ι {z : ι → ℝ | η - (xrD a m + r) ≤ xrY a z}).toReal ≤
      Real.exp ((xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k)) * xrP0 a η :=
    xr_margin a hk hu η
  -- Step 3: the linear part, via the Gaussian tail.
  have hB : (gNull ι {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i}).toReal ≤
      Real.exp (-(r ^ 2) / (8 * V)) := by
    have hcV : ∑ i, (2 * a i * xrMask a m i) ^ 2 ≤ 4 * V := by
      rw [xrMask_sum_w]
      linarith
    have h := xr_lin_tail (fun i => 2 * a i * xrMask a m i) (V := 4 * V) (r := r) (by linarith) hcV hr.le
    calc (gNull ι {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i}).toReal
        ≤ (ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * (4 * V))))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      _ = Real.exp (-(r ^ 2) / (8 * V)) := by
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
          congr 1
          ring
  -- Step 4: union bound on the detection event for `z + μ`.
  have hsub : gNull ι {z : ι → ℝ | η ≤ xrY a (z + xrMask a m)} ≤
      gNull ι {z : ι → ℝ | η - (xrD a m + r) ≤ xrY a z} +
        gNull ι {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i} :=
    (measure_mono (xr_shift_incl a m η)).trans (measure_union_le _ _)
  have hreal : (gNull ι {z : ι → ℝ | η ≤ xrY a (z + xrMask a m)}).toReal ≤
      (gNull ι {z : ι → ℝ | η - (xrD a m + r) ≤ xrY a z}).toReal +
        (gNull ι {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsub
  -- Step 5: combine.
  calc xrPm a m η ≤ xrPm a (xrMask a m) η := hand
    _ = (gNull ι {z : ι → ℝ | η ≤ xrY a (z + xrMask a m)}).toReal := xrPm_eq a (xrMask a m) η
    _ ≤ (gNull ι {z : ι → ℝ | η - (xrD a m + r) ≤ xrY a z}).toReal +
        (gNull ι {z : ι → ℝ | r < ∑ i, 2 * a i * xrMask a m i * z i}).toReal := hreal
    _ ≤ Real.exp ((xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k)) * xrP0 a η +
        Real.exp (-(r ^ 2) / (8 * V)) := add_le_add hA hB

end GwExponent.Algebra

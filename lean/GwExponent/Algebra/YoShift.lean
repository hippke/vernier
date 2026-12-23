-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoRotNull

/-!
# Fixed cubic-phase shifts of Gaussian data (package `YoShift`, part Yo)

Statements (fixed shift `s ∈ ℝ³`, measurable test `g`).
* `rotC m s` is measurable;
* null unchanged: `∫ g(rotC m s y) dN(0,I) = ∫ g dN(0,I)`;
* covariance: `∫ g(rotC m s y) dN(v,I) = ∫ g dN(rotC m s v, I)` for every `v`;
* chirp: `∫ g(rotC m s y) dN(chirpMeanR m h θ, I) = ∫ g dN(chirpMeanR m h (θ + s), I)` — rotating the data by the
  cubic phase of `s` moves every label `θ` to `θ + s` and leaves the null untouched.
Source: BOOLEAN.md "Continuous detector to Boolean test" and "Boolean test to continuous" (random shifts),
CONVERSE.md sect. 2 "Unknown location".

Proof plan.
* Measurability: `(yo_rotC_continuous m).comp (continuous_const.prodMk continuous_id)` → `.measurable`.
* Null: `← integral_map` (`measurable.aemeasurable`, `hg.aestronglyMeasurable`), `yo_rotC_null`.
* Covariance: `gShift v = gNull.map (· + v)`; `integral_map` twice; `rotC m s (y + v) = rotC m s y + rotC m s v`
  (`yo_rotC_add`); so `∫ g(rotC(y + v)) dN(0,I) = ∫ g(z + rotC v) d(gNull.map (rotC m s))(z)`
  (`integral_map` with the measurable map `rotC m s`) `= ∫ g(z + rotC v) dN(0,I)` (`yo_rotC_null`)
  `= ∫ g dN(rotC v, I)` (`integral_map`, `unfold gShift`).
* Chirp: covariance and `yo_rotC_chirp`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

theorem yo_measurable_rotC (m : ℕ) (s : ℝ × ℝ × ℝ) : Measurable (rotC m s) := by
  have hp : Continuous (fun y : CIdx m → ℝ => (s, y)) := by fun_prop
  have hc : Continuous (fun y : CIdx m → ℝ => rotC m (s, y).1 (s, y).2) :=
    (yo_rotC_continuous m).comp hp
  exact hc.measurable

theorem yo_shift_null (m : ℕ) (s : ℝ × ℝ × ℝ) (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) :
    ∫ y, g (rotC m s y) ∂(gNull (CIdx m)) = ∫ y, g y ∂(gNull (CIdx m)) := by
  rw [← integral_map (yo_measurable_rotC m s).aemeasurable hg.aestronglyMeasurable,
    yo_rotC_null]

theorem yo_shift_cov (m : ℕ) (s : ℝ × ℝ × ℝ) (v : CIdx m → ℝ) (g : (CIdx m → ℝ) → ℝ)
    (hg : Measurable g) :
    ∫ y, g (rotC m s y) ∂(gShift v) = ∫ y, g y ∂(gShift (rotC m s v)) := by
  have hrot := yo_measurable_rotC m s
  have hadd : Measurable (fun x : CIdx m → ℝ => x + v) := measurable_id.add_const v
  have hadd' : Measurable (fun x : CIdx m → ℝ => x + rotC m s v) := measurable_id.add_const _
  have hgr : Measurable (fun y => g (rotC m s y)) := hg.comp hrot
  unfold gShift
  rw [integral_map hadd.aemeasurable hgr.aestronglyMeasurable,
    integral_map hadd'.aemeasurable hg.aestronglyMeasurable]
  have h1 : ∀ y : CIdx m → ℝ, g (rotC m s (y + v)) = (fun z => g (z + rotC m s v)) (rotC m s y) := by
    intro y
    simp only [yo_rotC_add]
  simp_rw [h1]
  have h2 := integral_map (μ := gNull (CIdx m)) hrot.aemeasurable
    (f := fun z => g (z + rotC m s v)) (hg.comp hadd').aestronglyMeasurable
  rw [yo_rotC_null] at h2
  exact h2.symm

theorem yo_shift_chirp (m : ℕ) (h : ℝ) (θ s : ℝ × ℝ × ℝ) (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) :
    ∫ y, g (rotC m s y) ∂(gShift (chirpMeanR m h θ)) = ∫ y, g y ∂(gShift (chirpMeanR m h (θ + s))) := by
  rw [yo_shift_cov m s _ g hg, yo_rotC_chirp]

end GwExponent.Algebra

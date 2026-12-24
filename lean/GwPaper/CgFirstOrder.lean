-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceEmb

/-!
# CgFirstOrder: first-order condition along a face

If `v₀` is a local maximum of `g v = G (faceEmb J v) - ⟨z, faceEmb J v⟩` and `G` is differentiable, then the face gradient
of `G` at `faceEmb J v₀` equals `cgW J z = (⟨z, faceTan J i⟩)_i`.

## Proof plan
`funext i`. Let `θ₀ = faceEmb J v₀`, `φ t = g (v₀ + t • Pi.single i 1)`. By `cg_faceEmb_line`,
`φ t = G (θ₀ + t • faceTan J i) - cgDot z θ₀ - t * cgDot z (faceTan J i)` (`cgDot` is linear: `simp [cgDot, Finset.sum_add_distrib,
mul_add, Finset.mul_sum]`; ring).
* `IsLocalMax φ 0`: `hloc.comp_continuous` (or `IsLocalMax.comp_continuous`) with `t ↦ v₀ + t • e_i` continuous, value `v₀` at 0.
* `deriv φ 0 = 0`: `IsLocalMax.deriv_eq_zero`.
* `HasDerivAt φ (fderiv ℝ G θ₀ (faceTan J i) - cgDot z (faceTan J i)) 0`: `(hG θ₀).hasFDerivAt.comp_hasDerivAt` with
  `hasDerivAt_id.smul_const`, `.const_add`; then `.sub_const`, `.sub` of `(hasDerivAt_id.mul_const _)`; simp `zero_smul, add_zero`.
* Combine: `HasDerivAt.deriv` and `sub_eq_zero`; unfold `cgGrad cgW`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_first_order {G : Θ → ℝ} (hG : Differentiable ℝ G) {z : Θ} {J : Face} {v₀ : FreeIdx J → ℝ}
    (hloc : IsLocalMax (fun v => G (faceEmb J v) - cgDot z (faceEmb J v)) v₀) :
    cgGrad G J (faceEmb J v₀) = cgW J z := by
  funext i
  set g : (FreeIdx J → ℝ) → ℝ := fun v => G (faceEmb J v) - cgDot z (faceEmb J v) with hg
  have hdot_add : ∀ a b : Θ, ∀ t : ℝ, cgDot z (a + t • b) = cgDot z a + t * cgDot z b := by
    intro a b t
    simp [cgDot, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  set φ : ℝ → ℝ := fun t => g (v₀ + t • Pi.single i (1 : ℝ)) with hφ
  have hφeq : φ = fun t => G (faceEmb J v₀ + t • faceTan J i.1) - cgDot z (faceEmb J v₀)
      - t * cgDot z (faceTan J i.1) := by
    funext t
    simp only [hφ, hg, cg_faceEmb_line, hdot_add]
    ring
  have hcont : Continuous (fun t : ℝ => v₀ + t • (Pi.single i (1 : ℝ) : FreeIdx J → ℝ)) := by fun_prop
  have hloc' : IsLocalMax φ 0 := by
    have h0 : v₀ + (0 : ℝ) • (Pi.single i (1 : ℝ) : FreeIdx J → ℝ) = v₀ := by simp
    have h1 : IsLocalMax g (v₀ + (0 : ℝ) • (Pi.single i (1 : ℝ) : FreeIdx J → ℝ)) := by rw [h0]; exact hloc
    exact IsLocalMax.comp_continuous (g := fun t : ℝ => v₀ + t • (Pi.single i (1 : ℝ) : FreeIdx J → ℝ))
      (b := (0 : ℝ)) h1 hcont.continuousAt
  have hd : HasDerivAt φ (fderiv ℝ G (faceEmb J v₀) (faceTan J i.1) - cgDot z (faceTan J i.1)) 0 := by
    rw [hφeq]
    have h1 : HasDerivAt (fun t : ℝ => faceEmb J v₀ + t • faceTan J i.1) (faceTan J i.1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (faceTan J i.1)).const_add (faceEmb J v₀)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => G (faceEmb J v₀ + t • faceTan J i.1))
        (fderiv ℝ G (faceEmb J v₀) (faceTan J i.1)) 0 := by
      have hG' : HasFDerivAt G (fderiv ℝ G (faceEmb J v₀)) (faceEmb J v₀ + (0 : ℝ) • faceTan J i.1) := by
        simpa using (hG (faceEmb J v₀)).hasFDerivAt
      exact hG'.comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun t : ℝ => t * cgDot z (faceTan J i.1)) (cgDot z (faceTan J i.1)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cgDot z (faceTan J i.1))
    exact (h2.sub_const _).sub h3
  have h0 := hloc'.deriv_eq_zero
  rw [hd.deriv] at h0
  simpa [cgGrad, cgW, sub_eq_zero] using h0

end GwPaper.Cr

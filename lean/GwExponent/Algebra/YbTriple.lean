-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbInj
import GwExponent.Algebra.YbVand
import GwExponent.Algebra.YbVandLB
import GwExponent.Algebra.YbTransfer

/-!
# Yb: the triple density bound via the area formula (`YbTriple`)

Mathematics. Let `S ⊆ yePiece 0 1 2 R c δ` (`k = 3`) be measurable, `w ∈ ℝ³`, and `T ⊆ ℝ³` measurable with
`w + yeF ε t ∈ T` for `t ∈ S`. Then
  `∫_S φ(w + yeF ε t) dt ≤ 4/(δR³) · ∫_T φ`.
Since `ybG3 ε` is injective on `S` (`YbInj`) with `|det| = |V|/2 ≥ δR³/4` (`YbVand`, `YbVandLB`), the area formula gives
`∫_S |det| ψ(ybG3 t) dt = ∫_{ybG3(S)} ψ ≤ ∫_{ybE⁻¹(T - w)} ψ` for `ψ z = φ(w + ybE z)`.

Proof plan (about 80 lines). Let `C := 4 / (δ * R ^ 3)`.
1. Pointwise on `S`: `1 ≤ ofReal C * ofReal |(ybDG ε t).det|` (`← ENNReal.ofReal_mul`, `ENNReal.one_le_ofReal`,
   `yb_abs_det_DG`, `yb_vand_lb` (via `hSP`), `div_mul_eq`, `le_div_iff₀`). Hence
   `φ (w + yeF ε t) ≤ ofReal C * (ofReal |det| * φ (w + ybE (ybG3 ε t)))` (`yb_yeF_three`, `le_mul_of_one_le_left`,
   `mul_assoc`). Integrate: `setLIntegral_mono'` (or `lintegral_mono` on the restricted measure with `ae_restrict`).
2. `lintegral_const_mul'` (`ENNReal.ofReal_ne_top`) pulls `ofReal C` out.
3. `← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun t _ => (yb_hasFDerivAt_G3 ε t).hasFDerivWithinAt)
   ((yb_injOn_G3 ε hR hδ).mono hSP) (fun z => φ (w + ybE z))` (`MeasureTheory/Function/Jacobian.lean:1184`).
4. `lintegral_mono_set`: `ybG3 ε '' S ⊆ ybE ⁻¹' ((fun y => w + y) ⁻¹' T)` (from `hST` and `yb_yeF_three`).
5. `yb_ybE_mp.setLIntegral_comp_preimage_emb ybE.measurableEmbedding` turns the set integral into
   `∫⁻ y in (w + ·)⁻¹' T, φ (w + y)`; then translation invariance:
   `(measurePreserving_add_left (volume : Measure (ℝ × ℝ × ℝ)) w).setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft w).measurableEmbedding`
   gives `∫⁻ y in T, φ y`. (`volume` on `ℝ × ℝ × ℝ` is an additive Haar measure; `IsAddLeftInvariant` by instance.)
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Triple density bound on a measurable subset of a `k = 3` piece, translated by `w`, with image in `T`. -/
theorem yb_triple_bound (ε : Fin 3 → Bool) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) (hSP : S ⊆ yePiece (0 : Fin 3) 1 2 R c δ)
    (w : ℝ × ℝ × ℝ) {T : Set (ℝ × ℝ × ℝ)} (hT : MeasurableSet T) (hST : ∀ t ∈ S, w + yeF ε t ∈ T)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ t in S, φ (w + yeF ε t) ≤ ENNReal.ofReal (4 / (δ * R ^ 3)) * ∫⁻ y in T, φ y := by
  set C : ℝ := 4 / (δ * R ^ 3) with hC
  have hδR : 0 < δ * R ^ 3 := by positivity
  -- Step 1: pointwise domination on `S`.
  have hpt : ∀ t ∈ S, φ (w + yeF ε t) ≤
      ENNReal.ofReal C * (ENNReal.ofReal |(ybDG ε t).det| * φ (w + ybE (ybG3 ε t))) := by
    intro t ht
    have hV := yb_vand_lb hR hδ (hSP ht)
    have h1 : 1 ≤ ENNReal.ofReal C * ENNReal.ofReal |(ybDG ε t).det| := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, yb_abs_det_DG, hC]
      rw [div_mul_eq_mul_div, le_div_iff₀ hδR]
      linarith
    rw [yb_yeF_three, ← mul_assoc]
    exact le_mul_of_one_le_left bot_le h1
  -- Step 2: integrate and apply the area formula.
  have hmono : ∫⁻ t in S, φ (w + yeF ε t) ≤
      ∫⁻ t in S, ENNReal.ofReal C * (ENNReal.ofReal |(ybDG ε t).det| * φ (w + ybE (ybG3 ε t))) :=
    setLIntegral_mono' hS hpt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmono
  have harea := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun t _ => (yb_hasFDerivAt_G3 ε t).hasFDerivWithinAt) ((yb_injOn_G3 ε hR hδ).mono hSP)
    (fun z => φ (w + ybE z))
  rw [← harea] at hmono
  -- Step 3: enlarge the image set and undo the coordinate change and the translation.
  have hsub : ybG3 ε '' S ⊆ ybE ⁻¹' ((fun y => w + y) ⁻¹' T) := by
    rintro _ ⟨t, ht, rfl⟩
    show w + ybE (ybG3 ε t) ∈ T
    rw [← yb_yeF_three]
    exact hST t ht
  have h2 : ∫⁻ z in ybE ⁻¹' ((fun y => w + y) ⁻¹' T), φ (w + ybE z) =
      ∫⁻ y in (fun y => w + y) ⁻¹' T, φ (w + y) :=
    yb_ybE_mp.setLIntegral_comp_preimage_emb ybE.measurableEmbedding (fun y => φ (w + y)) _
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h3 : ∫⁻ y in (fun y => w + y) ⁻¹' T, φ (w + y) = ∫⁻ y in T, φ y :=
    (measurePreserving_add_left (volume : Measure (ℝ × ℝ × ℝ)) w).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft w).measurableEmbedding φ T
  calc ∫⁻ t in S, φ (w + yeF ε t) ≤ ENNReal.ofReal C * ∫⁻ z in ybG3 ε '' S, φ (w + ybE z) := hmono
    _ ≤ ENNReal.ofReal C * ∫⁻ z in ybE ⁻¹' ((fun y => w + y) ⁻¹' T), φ (w + ybE z) := by
        gcongr
    _ = ENNReal.ofReal C * ∫⁻ y in T, φ y := by rw [h2, h3]

end GwExponent.Algebra

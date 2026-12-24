-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgSliceGen: slicing a cube by "projection + linear shear" (generic)

`ι` finite, `p` a predicate (the free coordinates), `L` linear from the non-free to the free coordinates,
`w z = z|_p + L (z|_{¬p})`. For every set `S` (no measurability assumed) and `ε ≥ 0`:
`vol([-ε,ε]^ι ∩ w⁻¹ S) ≤ (2ε)^{#¬p} · vol S`.

## Proof plan
1. Replace `S` by `S' = toMeasurable volume S` (`subset_toMeasurable`, `measure_toMeasurable`); the LHS is monotone.
2. `e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p`, measure preserving for `volume`
   (`volume_preserving_piEquivPiSubtypeProd`, Mathlib/MeasureTheory/Constructions/Pi.lean). Image of the set:
   `T = {(a, b) | a ∈ cube_p ∧ b ∈ cube_{¬p} ∧ a + L b ∈ S'}` (cube of a subtype: `Set.pi univ`), measurable
   (`L` is continuous: `LinearMap.continuous_of_finiteDimensional`; `measurableSet_lt`-free: preimage of `S'` under the
   measurable map `(a, b) ↦ a + L b`, intersected with products of `Icc`-boxes).
   `vol(cube ∩ w⁻¹ S') = (volume.prod volume) T` (`MeasurePreserving.measure_preimage` for `e.symm`, `volume_pi` /
   `Measure.volume_eq_prod`).
3. `Measure.prod_apply_symm` (integrate over `b` first): `= ∫⁻ b, vol{a ∈ cube_p | a + L b ∈ S'} · 1_{cube_{¬p}}(b)`
   `≤ ∫⁻ b in cube_{¬p}, vol((· + L b)⁻¹ S') = ∫⁻ b in cube_{¬p}, vol S'` (`measure_preimage_add_right`)
   `= vol(cube_{¬p}) · vol S'` (`setLIntegral_const`, `mul_comm`).
4. `vol(cube_{¬p}) = ∏ ofReal(2ε) = ofReal((2ε)^{#¬p})` (`Real.volume_pi_Icc` or `volume_pi_pi` + `Real.volume_Icc`,
   `Finset.prod_const`, `ENNReal.ofReal_pow`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_slice_generic {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (L : ({i // ¬ p i} → ℝ) →ₗ[ℝ] ({i // p i} → ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (S : Set ({i // p i} → ℝ)) :
    volume ((Set.pi univ fun _ : ι => Icc (-ε) ε) ∩
        (fun z : ι → ℝ => (fun i : {i // p i} => z i) + L (fun i : {i // ¬ p i} => z i)) ⁻¹' S) ≤
      ENNReal.ofReal ((2 * ε) ^ Fintype.card {i // ¬ p i}) * volume S := by
  classical
  set S' : Set ({i // p i} → ℝ) := toMeasurable volume S with hS'
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hS'v : volume S' = volume S := measure_toMeasurable S
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p with he
  have hmp : MeasurePreserving e volume volume := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  set cA : Set ({i // p i} → ℝ) := Set.pi univ fun _ : {i // p i} => Icc (-ε) ε with hcA
  set cB : Set ({i // ¬ p i} → ℝ) := Set.pi univ fun _ : {i // ¬ p i} => Icc (-ε) ε with hcB
  have hcAm : MeasurableSet cA := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcBm : MeasurableSet cB := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set T : Set (({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) := {x | x.1 ∈ cA ∧ x.2 ∈ cB ∧ x.1 + L x.2 ∈ S'} with hT
  have hTm : MeasurableSet T := by
    have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
    have h1 : MeasurableSet {x : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) | x.1 ∈ cA} := measurable_fst hcAm
    have h2 : MeasurableSet {x : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) | x.2 ∈ cB} := measurable_snd hcBm
    have h3 : MeasurableSet {x : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) | x.1 + L x.2 ∈ S'} :=
      (measurable_fst.add (hLc.measurable.comp measurable_snd)) hS'm
    exact h1.inter (h2.inter h3)
  have hsub : ((Set.pi univ fun _ : ι => Icc (-ε) ε) ∩
        (fun z : ι → ℝ => (fun i : {i // p i} => z i) + L (fun i : {i // ¬ p i} => z i)) ⁻¹' S) ⊆
        e ⁻¹' T := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · intro i _; exact hz1 i.1 (mem_univ _)
    · intro i _; exact hz1 i.1 (mem_univ _)
    · exact subset_toMeasurable _ _ hz2
  have hvol : volume (e ⁻¹' T) = volume T := by
    have := hmp.measure_preimage hTm.nullMeasurableSet
    simpa [Measure.volume_eq_prod] using this
  have hcard : volume cB = ENNReal.ofReal ((2 * ε) ^ Fintype.card {i // ¬ p i}) := by
    rw [hcB, volume_pi_pi]
    simp only [Real.volume_Icc]
    rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by linarith)]
    congr 2; ring
  have hTv : volume T ≤ volume S' * volume cB := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
    calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' T) ∂volume
        ≤ ∫⁻ y, cB.indicator (fun _ => volume S') y ∂volume := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ cB
          · rw [indicator_of_mem hy]
            calc volume ((fun x => (x, y)) ⁻¹' T)
                ≤ volume ((fun a : {i // p i} → ℝ => a + L y) ⁻¹' S') := by
                  refine measure_mono fun a ha => ?_
                  exact ha.2.2
              _ = volume S' := measure_preimage_add_right _ _ _
          · rw [indicator_of_notMem hy]
            have : (fun x => (x, y)) ⁻¹' T = ∅ := by
              ext a; simp only [mem_preimage, hT, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              intro h; exact hy h.2.1
            rw [this]; simp
      _ = volume S' * volume cB := by
          rw [lintegral_indicator_const hcBm]
  calc _ ≤ volume (e ⁻¹' T) := measure_mono hsub
    _ = volume T := hvol
    _ ≤ volume S' * volume cB := hTv
    _ = _ := by rw [hS'v, hcard, mul_comm]

end GwPaper.Cr

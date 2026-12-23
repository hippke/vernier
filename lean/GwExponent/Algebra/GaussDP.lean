-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Data processing from the weak-block hypothesis (package `GaussDP`)

Source: GE.md Thm 3.2 proof ("`ζ ≤ E|s|²/2 ≤ Nt β²/2` by data processing"). Here it is derived from the named
hypothesis `WeakBlockGauss` itself, applied with everything revealed (`R = univ`), one block, `T = Bool` and `Λ = 0`.

Proof plan. Instantiate `hWB univ Unit (fun _ => ()) Bool (fun x => decide (x ∈ A)) {true}` (classical decidability):
fibres are `A` and `Aᶜ` (measurable); `RectRel univ`: inputs that agree on `univ` are equal (`funext`), and the mixed input
is `y` (all coordinates are in the single block), so `H (mix) = H y = H x`; block energies are sums over `univᶜ = ∅`;
`SepConst μ s univ 0` (sums over `∅`, `integral_zero`); `V4G μ s univ _ = 0` (`Finset.sum_empty`); `H ⁻¹' {true} = A`.
Then `rhoG μ s univ ≤ E0` (`integral_mono_of_nonneg` against the constant, `integral_const`, probability measure;
non-integrable case: integral `0 ≤ E0`, and `E0 ≥ 0` from `htot` at any `θ`, which exists since `μ univ = 1`).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem avgKL_le_total {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (s : Θ → ι → ℝ) (hWB : WeakBlockGauss μ s) {E0 : ℝ}
    (htot : ∀ θ, ∑ j, s θ j ^ 2 ≤ E0) (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
    avgKL μ s A ≤ E0 / 2 := by
  classical
  -- the two-valued transcript `x ↦ [x ∈ A]`, with `H x = decide (x ∈ A)`
  obtain ⟨H, hHdef⟩ : ∃ H : (ι → ℝ) → Bool, ∀ x, H x = decide (x ∈ A) := ⟨_, fun _ => rfl⟩
  have hH : ∀ t, MeasurableSet (H ⁻¹' {t}) := by
    intro t
    cases t
    · have hfalse : H ⁻¹' {false} = Aᶜ := by
        ext x
        simp [hHdef]
      rw [hfalse]
      exact hA.compl
    · have htrue : H ⁻¹' {true} = A := by
        ext x
        simp [hHdef]
      rw [htrue]
      exact hA
  -- one block, everything revealed: inputs agreeing on `univ` are equal, so the mixed input is `x`
  have hRect : RectRel (Finset.univ : Finset ι) (fun _ : ι => ()) H := by
    intro x y b hxy _
    have hxy' : x = y := funext fun j => hxy j (Finset.mem_univ j)
    subst hxy'
    simp only [ite_self]
  have hsep0 : ∀ θ b, ∑ j ∈ (Finset.univ : Finset ι)ᶜ.filter (fun j => (fun _ : ι => ()) j = b), s θ j ^ 2 ≤ 1 := by
    intro θ b
    simp
  have hSep : SepConst μ s (Finset.univ : Finset ι) 0 := by
    intro u
    simp
  have key := hWB (Finset.univ : Finset ι) Unit (fun _ : ι => ()) Bool H {true} hH hRect hsep0 0 le_rfl hSep
  have hset : H ⁻¹' {true} = A := by
    ext x
    simp [hHdef]
  have hV4 : V4G μ s (Finset.univ : Finset ι) (fun _ : ι => ()) = 0 := by
    simp [V4G]
  have hrho : rhoG μ s (Finset.univ : Finset ι) ≤ E0 := by
    unfold rhoG
    calc ∫ θ, ∑ j ∈ (Finset.univ : Finset ι), s θ j ^ 2 ∂μ
        ≤ ∫ _θ, E0 ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => by positivity)
            (integrable_const E0) (Filter.Eventually.of_forall fun θ => htot θ)
      _ = E0 := by simp
  rw [hset, hV4] at key
  have h0 : (8 : ℝ) * 0 * Real.log (Fintype.card Bool) = 0 := by ring
  rw [h0] at key
  linarith

end GwExponent.Algebra

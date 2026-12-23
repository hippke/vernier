-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Gaussian shifts are equivalent to the null law (package `GaussEquiv`)

Discharges the named hypothesis `GaussShiftEquiv ι` (used only for the Pinsker edge cases `P_θ(E) ∈ {0, 1}`).

Proof plan.
* `gShift_eq_pi`: `gShift v = Measure.pi (fun j => gaussianReal (v j) 1)`: `Measure.pi_map_pi`-type lemma
  (`MeasureTheory.Measure.pi_map_pi` with `f j = (· + v j)`, measurable) and `ProbabilityTheory.gaussianReal_map_add_const`
  (`0 + v j = v j`); the map `x ↦ x + v` is the product map.
* `pi_gauss_ac`: for any means `m m'`, `Measure.pi (gaussianReal (m ·) 1) ≪ Measure.pi (gaussianReal (m' ·) 1)`.
  Route (revised): each one-dimensional Gaussian is equivalent to Lebesgue measure
  (`gaussianReal_absolutelyContinuous`, `gaussianReal_absolutelyContinuous'`), so the coordinatewise
  absolute continuity passes to the product by induction on the index set (`pi_ac_fin`, `pi_ac_fintype`,
  using `Measure.AbsolutelyContinuous.prod` and `measurePreserving_piFinSuccAbove`). This avoids the explicit
  product density.
* `gaussShiftEquiv`: both directions of `pi_gauss_ac` with `m = 0`, `m' = v` and vice versa.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- Product of absolutely continuous families indexed by `Fin n`: `pi μ ≪ pi ν` when `μ i ≪ ν i` for every `i`.
Induction on `n`: split off coordinate `0` (`measurePreserving_piFinSuccAbove`) and use
`Measure.AbsolutelyContinuous.prod` on the head and the tail. -/
private theorem pi_ac_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ),
    (∀ i, SigmaFinite (μ i)) → (∀ i, SigmaFinite (ν i)) → (∀ i, μ i ≪ ν i) →
      Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
      rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, hμ, hν, h => by
      have := hμ
      have := hν
      have hμe := measurePreserving_piFinSuccAbove μ 0
      have hνe := measurePreserving_piFinSuccAbove ν 0
      have IH := pi_ac_fin n (fun j => μ (Fin.succAbove 0 j)) (fun j => ν (Fin.succAbove 0 j))
        (fun j => hμ _) (fun j => hν _) (fun j => h _)
      have hp := (h 0).prod IH
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
      have h1 : Measure.pi μ s = ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j)))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' s) := by
        rw [← hμe.measure_preimage_equiv]
        congr 1
        ext x
        simp
      have h2 : Measure.pi ν s = ((ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j)))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' s) := by
        rw [← hνe.measure_preimage_equiv]
        congr 1
        ext x
        simp
      rw [h1]
      rw [h2] at hνs
      exact hp hνs

/-- Product of absolutely continuous families over an arbitrary finite index type. -/
private theorem pi_ac_fintype {ι : Type*} [Fintype ι] (μ ν : ι → Measure ℝ)
    (hμ : ∀ i, SigmaFinite (μ i)) (hν : ∀ i, SigmaFinite (ν i)) (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f
  have hμE := measurePreserving_piCongrLeft μ f
  have hνE := measurePreserving_piCongrLeft ν f
  have key := pi_ac_fin (Fintype.card ι) (fun k => μ (f k)) (fun k => ν (f k))
    (fun k => hμ _) (fun k => hν _) (fun k => h _)
  refine Measure.AbsolutelyContinuous.mk fun s _ hνs => ?_
  rw [← hμE.measure_preimage_equiv s]
  rw [← hνE.measure_preimage_equiv s] at hνs
  exact key hνs

theorem gShift_eq_pi {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    gShift v = Measure.pi (fun j => gaussianReal (v j) 1) := by
  unfold gShift gNull
  have hfun : (fun x : ι → ℝ => x + v) = (fun x i => (fun y : ℝ => y + v i) (x i)) := rfl
  rw [hfun, Measure.pi_map_pi (fun i => (by fun_prop : Measurable fun y : ℝ => y + v i).aemeasurable)]
  congr 1
  funext i
  simp [gaussianReal_map_add_const]

theorem pi_gauss_ac {ι : Type*} [Fintype ι] (m m' : ι → ℝ) :
    Measure.pi (fun j => gaussianReal (m j) 1) ≪ Measure.pi (fun j => gaussianReal (m' j) 1) := by
  refine pi_ac_fintype _ _ (fun _ => inferInstance) (fun _ => inferInstance) fun j => ?_
  exact (gaussianReal_absolutelyContinuous (m j) one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' (m' j) one_ne_zero)

theorem gaussShiftEquiv (ι : Type*) [Fintype ι] : GaussShiftEquiv ι := by
  intro v E _
  have A : gShift v ≪ gNull ι := by
    rw [gShift_eq_pi]
    exact pi_gauss_ac v 0
  have B : gNull ι ≪ gShift v := by
    rw [gShift_eq_pi]
    exact pi_gauss_ac 0 v
  exact ⟨fun h => A h, fun h => B h⟩

end GwExponent.Algebra

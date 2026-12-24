-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs
import GwQ4.CharFun

/-!
# MxModels — vacuity guard: the null and signal models of the headline theorems exist

**Statements.**
* For all `n, N` there is a probability space with statistics `X g j` satisfying every null-model hypothesis
  used in `MxMain` (measurable; law `χ²₄` for `g ≤ N`; segment vectors independent; ANY two distinct cells of a
  segment independent).
* For all `M` and non-centralities `ν_g ≥ 0` there is a probability space with independent `Y_g ~ ncx2 ν_g`.

**Proof plan.**
* Null: `Ω := Fin (N+1) → Fin n → ℝ`, `P := Measure.pi (fun _ => Measure.pi (fun _ => GwQ1.chi2 1))`
  (probability: `GwQ1` instance `IsProbabilityMeasure (chi2 n)`; `Measure.pi.instIsProbabilityMeasure`),
  `X g j ω := if h : g < N + 1 then ω ⟨g, h⟩ j else 0`. Measurability: `measurable_pi_apply` (twice), `dite` on a
  constant condition (`Measurable.dite`/`split`). Laws: `(measurePreserving_eval _ g).map_eq` twice
  (`Measure.map_map`). Segment independence: `iIndepFun_pi` (outer product; the functions are `fun ω => ω g`
  after `dif_pos`). Cell independence within a segment: `iIndepFun_pi` for the inner product gives
  `iIndepFun` of the coordinates under `Measure.pi`, hence `IndepFun` of two distinct coordinates
  (`iIndepFun.indepFun`), transported along the measure-preserving evaluation `ω ↦ ω g`
  (`IndepFun.comp`/`MeasurePreserving` + `indepFun_iff_map_prod_eq_prod_map_map`).
* Signal: `Ω := Fin M → ℝ`, `P := Measure.pi (fun g => GwQ1.ncx2 (ν g))`, `Y g ω := ω g`; `iIndepFun_pi`,
  `measurePreserving_eval`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem mx_null_model_exists (n N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Fin n → Ω → ℝ),
      (∀ g j, Measurable (X g j)) ∧ (∀ (g : Fin (N + 1)) (j : Fin n), P.map (X g j) = GwQ1.chi2 1) ∧
      iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P ∧
      ∀ (g : Fin (N + 1)) (j j' : Fin n), j ≠ j' → IndepFun (X g j) (X g j') P := by
  classical
  let Q : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => GwQ1.chi2 1)
  let P : Measure (Fin (N + 1) → Fin n → ℝ) := Measure.pi (fun _ : Fin (N + 1) => Q)
  let X : ℕ → Fin n → (Fin (N + 1) → Fin n → ℝ) → ℝ :=
    fun g j ω => if h : g < N + 1 then ω ⟨g, h⟩ j else 0
  have hX : ∀ (g : Fin (N + 1)) j ω, X g j ω = ω g j := by
    intro g j ω
    have h : (g : ℕ) < N + 1 := g.isLt
    simp only [X, h, dite_true]
  have hXe : ∀ (g : Fin (N + 1)) j, X g j = fun ω => ω g j := by
    intro g j; funext ω; exact hX g j ω
  refine ⟨_, inferInstance, P, inferInstance, X, ?_, ?_, ?_, ?_⟩
  · intro g j
    by_cases h : g < N + 1
    · have : X g j = fun ω => ω ⟨g, h⟩ j := by
        funext ω; simp only [X, h, dite_true]
      rw [this]
      exact (measurable_pi_apply j).comp (measurable_pi_apply (⟨g, h⟩ : Fin (N + 1)))
    · have : X g j = fun _ => 0 := by
        funext ω; simp only [X, h, dite_false]
      rw [this]; exact measurable_const
  · intro g j
    rw [hXe]
    have e1 : (fun ω : Fin (N + 1) → Fin n → ℝ => ω g j) =
        (fun ω' : Fin n → ℝ => ω' j) ∘ (fun ω => ω g) := rfl
    rw [e1, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply g),
      (measurePreserving_eval (fun _ : Fin (N + 1) => Q) g).map_eq,
      (measurePreserving_eval (fun _ : Fin n => GwQ1.chi2 1) j).map_eq]
  · have h := iIndepFun_pi (μ := fun _ : Fin (N + 1) => Q) (X := fun _ => id)
      (fun _ => aemeasurable_id)
    have e : (fun (g : Fin (N + 1)) (ω : Fin (N + 1) → Fin n → ℝ) (j : Fin n) => X g j ω) =
        fun g ω => id (ω g) := by
      funext g ω j
      exact hX g j ω
    rw [e]; exact h
  · intro g j j' hjj
    have hind : IndepFun (fun ω' : Fin n → ℝ => ω' j) (fun ω' : Fin n → ℝ => ω' j') Q :=
      (iIndepFun_pi (μ := fun _ : Fin n => GwQ1.chi2 1) (X := fun _ => id)
        (fun _ => aemeasurable_id)).indepFun hjj
    rw [hXe, hXe]
    have hmp : P.map (fun ω : Fin (N + 1) → Fin n → ℝ => ω g) = Q :=
      (measurePreserving_eval (fun _ : Fin (N + 1) => Q) g).map_eq
    have hme : Measurable (fun ω : Fin (N + 1) → Fin n → ℝ => ω g) := measurable_pi_apply g
    have hf : Measurable (fun ω' : Fin n → ℝ => ω' j) := measurable_pi_apply j
    have hf' : Measurable (fun ω' : Fin n → ℝ => ω' j') := measurable_pi_apply j'
    have key : ∀ {β : Type} [MeasurableSpace β] (f : (Fin n → ℝ) → β), Measurable f →
        P.map (f ∘ (fun ω : Fin (N + 1) → Fin n → ℝ => ω g)) = Q.map f := by
      intro β _ f hf0
      rw [← Measure.map_map hf0 hme, hmp]
    have := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hf'.aemeasurable).1 hind
    show IndepFun ((fun ω' : Fin n → ℝ => ω' j) ∘ (fun ω : Fin (N + 1) → Fin n → ℝ => ω g))
      ((fun ω' : Fin n → ℝ => ω' j') ∘ (fun ω : Fin (N + 1) → Fin n → ℝ => ω g)) P
    rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hme).aemeasurable
      (hf'.comp hme).aemeasurable]
    have e2 : P.map (fun ω : Fin (N + 1) → Fin n → ℝ =>
        (((fun ω' : Fin n → ℝ => ω' j) ∘ (fun ω : Fin (N + 1) → Fin n → ℝ => ω g)) ω,
         ((fun ω' : Fin n → ℝ => ω' j') ∘ (fun ω : Fin (N + 1) → Fin n → ℝ => ω g)) ω)) =
        Q.map (fun ω' : Fin n → ℝ => ((ω' j, ω' j') : ℝ × ℝ)) :=
      key (fun ω' : Fin n → ℝ => ((ω' j, ω' j') : ℝ × ℝ)) (hf.prodMk hf')
    rw [e2, key _ hf, key _ hf']
    exact this

theorem mx_signal_model_exists (M : ℕ) (ν : Fin M → ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Y : Fin M → Ω → ℝ),
      (∀ g, Measurable (Y g)) ∧ iIndepFun Y P ∧ ∀ g, P.map (Y g) = GwQ1.ncx2 (ν g) := by
  refine ⟨Fin M → ℝ, inferInstance, Measure.pi (fun g => GwQ1.ncx2 (ν g)), inferInstance,
    fun g ω => ω g, fun g => measurable_pi_apply g, ?_, fun g => ?_⟩
  · exact iIndepFun_pi (μ := fun g => GwQ1.ncx2 (ν g)) (X := fun _ => id) (fun _ => aemeasurable_id)
  · exact (measurePreserving_eval (fun g => GwQ1.ncx2 (ν g)) g).map_eq

end GwPaper.Mx

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs
import GwPaper.CjSymm

/-!
# CmQuarter: `∫_{cmFar} F ≤ 4 ∫_{cmFar ∩ cmQ} F` (package)

Plan. Two linear measure-preserving involutions of `Θ`: `σ₁ (a,b,c) = (-a, b, -c)` and `σ₂ (a,b,c) = (a, -b, c)`
(`LinearEquiv` from a diagonal matrix with entries `±1`, `|det| = 1`: `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`
or `LinearIsometryEquiv.measurePreserving` for the sup norm; `MeasurePreserving.setLIntegral_comp_preimage_emb`).
`‖cdG ∘ σ_k‖ = ‖cdG‖` (`cj_G_neg_ac`, `cj_G_neg_b`, after writing `y = ![y 0, y 1, y 2]`), `cdV ∘ σ_k = cdV`
(`cj_V_neg_ac`, `cj_V_neg_b`), so `cmFar` and `cmF n` are invariant. `Θ = Q ∪ σ₂ Q ∪ σ₁ Q ∪ σ₁σ₂ Q` up to nothing
(every `y` has `b ≥ 0` or `-b ≥ 0`, `c ≥ 0` or `-c ≥ 0`; `σ₁` flips the sign of `c`, `σ₂` of `b`), hence
`∫_{cmFar} F ≤ Σ_{4 pieces} ∫_{cmFar ∩ piece} F = 4 ∫_{cmFar ∩ cmQ} F` (`lintegral_union_le` three times).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Sign change `y ↦ (e i * y i)_i`. -/
private def cmqSg (e : Fin 3 → ℝ) (y : Θ) : Θ := fun i => e i * y i

private lemma cmq_mp (e : Fin 3 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    MeasurePreserving (cmqSg e) volume volume := by
  have h : ∀ i, MeasurePreserving (fun x : ℝ => e i * x) volume volume := by
    intro i
    rcases he i with h | h
    · simp only [h, one_mul]; exact MeasurePreserving.id _
    · simp only [h, neg_one_mul]; exact Measure.measurePreserving_neg _
  exact volume_preserving_pi h

private lemma cmq_emb (e : Fin 3 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    MeasurableEmbedding (cmqSg e) := by
  have hinv : Function.Involutive (cmqSg e) := by
    intro y; funext i
    simp only [cmqSg]
    rcases he i with h | h <;> simp [h]
  let H : Θ ≃ₜ Θ :=
    { toFun := cmqSg e
      invFun := cmqSg e
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := by unfold cmqSg; fun_prop
      continuous_invFun := by unfold cmqSg; fun_prop }
  exact H.measurableEmbedding

private lemma cmq_key (n : ℕ) (e : Fin 3 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1)
    (hG : ∀ y, ‖cdG (cmqSg e y)‖ = ‖cdG y‖) (hV : ∀ y, cdV (cmqSg e y) = cdV y) :
    ∫⁻ y in cmFar ∩ cmqSg e ⁻¹' cmQ, cmF n y = ∫⁻ y in cmFar ∩ cmQ, cmF n y := by
  have hset : cmFar ∩ cmqSg e ⁻¹' cmQ = cmqSg e ⁻¹' (cmFar ∩ cmQ) := by
    ext y; simp [cmFar, hV]
  have hF : ∀ y, cmF n (cmqSg e y) = cmF n y := by
    intro y
    have : ‖cdG (cmqSg e y)‖₊ = ‖cdG y‖₊ := by
      apply NNReal.coe_injective; simpa using hG y
    simp [cmF, this]
  rw [hset]
  calc ∫⁻ y in cmqSg e ⁻¹' (cmFar ∩ cmQ), cmF n y
      = ∫⁻ y in cmqSg e ⁻¹' (cmFar ∩ cmQ), cmF n (cmqSg e y) := by simp_rw [hF]
    _ = ∫⁻ y in cmFar ∩ cmQ, cmF n y :=
      (cmq_mp e he).setLIntegral_comp_preimage_emb (cmq_emb e he) _ _

private lemma cmq_vec (y : Θ) : y = ![y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

private lemma cmq_sg_eq (e0 e1 e2 : ℝ) (y : Θ) : cmqSg ![e0, e1, e2] y = ![e0 * y 0, e1 * y 1, e2 * y 2] := by
  funext i; fin_cases i <;> rfl

theorem cm_far_quarter (n : ℕ) : ∫⁻ y in cmFar, cmF n y ≤ 4 * ∫⁻ y in cmFar ∩ cmQ, cmF n y := by
  set e1 : Fin 3 → ℝ := ![1, 1, 1] with he1
  set e2 : Fin 3 → ℝ := ![-1, 1, -1] with he2
  set e3 : Fin 3 → ℝ := ![1, -1, 1] with he3
  set e4 : Fin 3 → ℝ := ![-1, -1, -1] with he4
  have hG2 : ∀ y, ‖cdG (cmqSg e2 y)‖ = ‖cdG y‖ := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he2, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_G_neg_ac]
  have hV2 : ∀ y, cdV (cmqSg e2 y) = cdV y := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he2, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_V_neg_ac]
  have hG3 : ∀ y, ‖cdG (cmqSg e3 y)‖ = ‖cdG y‖ := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he3, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_G_neg_b]
  have hV3 : ∀ y, cdV (cmqSg e3 y) = cdV y := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he3, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_V_neg_b]
  have hG4 : ∀ y, ‖cdG (cmqSg e4 y)‖ = ‖cdG y‖ := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he4, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_G_neg_ac a (-b) c, cj_G_neg_b]
  have hV4 : ∀ y, cdV (cmqSg e4 y) = cdV y := by
    intro y
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] := ⟨y 0, y 1, y 2, cmq_vec y⟩
    rw [he4, cmq_sg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul, one_mul]
    rw [cj_V_neg_ac a (-b) c, cj_V_neg_b]
  have h1 : ∀ y, cmqSg e1 y = y := by
    intro y; funext i; fin_cases i <;> simp [cmqSg, he1]
  have hG1 : ∀ y, ‖cdG (cmqSg e1 y)‖ = ‖cdG y‖ := by
    intro y; rw [h1]
  have hV1 : ∀ y, cdV (cmqSg e1 y) = cdV y := by
    intro y; rw [h1]
  have k1 := cmq_key n e1 (by intro i; fin_cases i <;> simp [he1]) hG1 hV1
  have k2 := cmq_key n e2 (by intro i; fin_cases i <;> simp [he2]) hG2 hV2
  have k3 := cmq_key n e3 (by intro i; fin_cases i <;> simp [he3]) hG3 hV3
  have k4 := cmq_key n e4 (by intro i; fin_cases i <;> simp [he4]) hG4 hV4
  have hcov : cmFar ⊆ (cmFar ∩ cmqSg e1 ⁻¹' cmQ) ∪ (cmFar ∩ cmqSg e2 ⁻¹' cmQ) ∪
      (cmFar ∩ cmqSg e3 ⁻¹' cmQ) ∪ (cmFar ∩ cmqSg e4 ⁻¹' cmQ) := by
    intro y hy
    rcases le_or_gt 0 (y 1) with hb | hb <;> rcases le_or_gt 0 (y 2) with hc | hc
    · left; left; left; exact ⟨hy, by simp only [mem_preimage, h1 y, cmQ, mem_ofPred_eq]; exact ⟨hb, hc⟩⟩
    · left; left; right
      refine ⟨hy, ?_⟩
      simp only [mem_preimage, cmQ, mem_ofPred_eq, cmqSg, he2]
      simp; exact ⟨hb, hc.le⟩
    · left; right
      refine ⟨hy, ?_⟩
      simp only [mem_preimage, cmQ, mem_ofPred_eq, cmqSg, he3]
      simp; exact ⟨hb.le, hc⟩
    · right
      refine ⟨hy, ?_⟩
      simp only [mem_preimage, cmQ, mem_ofPred_eq, cmqSg, he4]
      simp; exact ⟨hb.le, hc.le⟩
  calc ∫⁻ y in cmFar, cmF n y
      ≤ ∫⁻ y in (cmFar ∩ cmqSg e1 ⁻¹' cmQ) ∪ (cmFar ∩ cmqSg e2 ⁻¹' cmQ) ∪
      (cmFar ∩ cmqSg e3 ⁻¹' cmQ) ∪ (cmFar ∩ cmqSg e4 ⁻¹' cmQ), cmF n y := lintegral_mono_set hcov
    _ ≤ (∫⁻ y in cmFar ∩ cmqSg e1 ⁻¹' cmQ, cmF n y) + (∫⁻ y in cmFar ∩ cmqSg e2 ⁻¹' cmQ, cmF n y) +
      (∫⁻ y in cmFar ∩ cmqSg e3 ⁻¹' cmQ, cmF n y) + (∫⁻ y in cmFar ∩ cmqSg e4 ⁻¹' cmQ, cmF n y) := by
      refine (lintegral_union_le _ _ _).trans ?_
      gcongr
      refine (lintegral_union_le _ _ _).trans ?_
      gcongr
      exact lintegral_union_le _ _ _
    _ = 4 * ∫⁻ y in cmFar ∩ cmQ, cmF n y := by
      rw [k1, k2, k3, k4]; ring

end GwPaper.Cr

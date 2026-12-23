-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQKProd

/-!
# k-sample queries: expansion and orthogonality (package `SQKOrth`)

Source: SQ.md sect. 2.2, proof of Corollary 2.3: "E_{D_θ^k} φ - E_{D_0^k} φ = ∑_{S nonempty} <φ^{=S}, g^{⊗S}>".
Here without Efron-Stein: `∏_i (1 + g(w_i)) = ∑_S G_S(w)`, `G_S(w) = ∏_{i∈S} g(w_i)`, and the `G_S` are orthogonal
under `D₀^k` with `‖G_S‖² = x^{|S|}`, `x = E_{D₀} g²`.

Statements (`L` non-empty where needed).
* `kMean_sub_eq`: `kMean μ₀ k φ - eθ φ = ∑_{S ≠ ∅} eθ (φ · G_S)`.
* `eθ_G`: `S ≠ ∅ → eθ G_S = 0`.
* `eθ_G_mul_G`: `eθ (G_S G_T) = if S = T then x^{|S|} else 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L]

/-- `eθ` of a finite sum of functions is the sum of the `eθ`s (finite averages are linear). -/
private lemma eθ_finset_sum {Θ : Type*} [Fintype Θ] {ι : Type*} (s : Finset ι) (F : ι → Θ → ℝ) :
    eθ (fun θ => ∑ t ∈ s, F t θ) = ∑ t ∈ s, eθ (F t) := by
  unfold eθ
  simp only [Finset.sum_div]
  exact Finset.sum_comm

/-- The average of the constant function `1` over a non-empty finite type is `1`. -/
private lemma eθ_const_one {Θ : Type*} [Fintype Θ] [Nonempty Θ] : eθ (fun _ : Θ => (1 : ℝ)) = 1 := by
  unfold eθ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- A product over a finset of coordinates is a product over all coordinates with indicator factors. -/
private lemma eθ_prod_mem {Z : Type*} [Fintype Z] {k : ℕ} (S : Finset (Fin k)) (f : Z → ℝ) :
    eθ (fun w : Fin k → Z => ∏ i ∈ S, f (w i)) = ∏ i, eθ (fun z => if i ∈ S then f z else 1) := by
  have hfun : (fun w : Fin k → Z => ∏ i ∈ S, f (w i)) =
      fun w => ∏ i, (fun z => if i ∈ S then f z else 1) (w i) := by
    funext w
    simp [Finset.prod_ite_mem]
  rw [hfun]
  exact eθ_prod_coord (fun i z => if i ∈ S then f z else 1)

theorem kMean_sub_eq (μ0 : L × Fin 2 → ℝ) {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    kMean μ0 k φ - eθ φ =
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.Nonempty),
        eθ (fun w => φ w * ∏ i ∈ S, gDen μ0 (w i)) := by
  unfold kMean
  have h1 : ∀ w : Fin k → L × (Fin 2 → Bool),
      φ w * ∏ i, (1 + gDen μ0 (w i)) = ∑ t ∈ univ, φ w * ∏ i ∈ t, gDen μ0 (w i) := by
    intro w
    rw [prod_one_add, Finset.powerset_univ, Finset.mul_sum]
  simp only [h1]
  rw [eθ_finset_sum]
  have h4 : ∑ t ∈ univ.filter (fun S : Finset (Fin k) => ¬ S.Nonempty),
      eθ (fun w => φ w * ∏ i ∈ t, gDen μ0 (w i)) = eθ φ := by
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro t ht hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact absurd (Finset.not_nonempty_iff_eq_empty.mp ht) hne
    · intro h
      exfalso
      apply h
      simp
  have h5 := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin k)))
    (fun S : Finset (Fin k) => S.Nonempty)
    (fun t => eθ (fun w => φ w * ∏ i ∈ t, gDen μ0 (w i)))
  rw [h4] at h5
  linarith

theorem eθ_G (μ0 : L × Fin 2 → ℝ) {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) :
    eθ (fun w : Fin k → L × (Fin 2 → Bool) => ∏ i ∈ S, gDen μ0 (w i)) = 0 := by
  obtain ⟨i0, hi0⟩ := hS
  rw [eθ_prod_mem S (gDen μ0)]
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  simp [hi0, eθ_gDen]

theorem eθ_G_mul_G [Nonempty L] (μ0 : L × Fin 2 → ℝ) {k : ℕ} (S T : Finset (Fin k)) :
    eθ (fun w : Fin k → L × (Fin 2 → Bool) => (∏ i ∈ S, gDen μ0 (w i)) * ∏ i ∈ T, gDen μ0 (w i)) =
      if S = T then (eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) ^ S.card else 0 := by
  have : Nonempty (L × (Fin 2 → Bool)) := inferInstance
  have hfun : (fun w : Fin k → L × (Fin 2 → Bool) =>
      (∏ i ∈ S, gDen μ0 (w i)) * ∏ i ∈ T, gDen μ0 (w i)) =
      fun w => ∏ i, ((if i ∈ S then gDen μ0 (w i) else 1) * (if i ∈ T then gDen μ0 (w i) else 1)) := by
    funext w
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_mem]
  rw [hfun]
  refine Eq.trans (eθ_prod_coord (fun i z =>
    (if i ∈ S then gDen μ0 z else 1) * (if i ∈ T then gDen μ0 z else 1))) ?_
  by_cases hST : S = T
  · subst hST
    have hx : ∀ i : Fin k, eθ (fun z : L × (Fin 2 → Bool) =>
        (if i ∈ S then gDen μ0 z else 1) * (if i ∈ S then gDen μ0 z else 1)) =
        if i ∈ S then eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        congr 1
        funext z
        ring
      · simp only [hi, ↓reduceIte, mul_one]
        exact eθ_const_one
    rw [Finset.prod_congr rfl (fun i _ => hx i), if_pos rfl]
    simp [Finset.prod_ite_mem, Finset.prod_const]
  · rw [if_neg hST]
    have : ∃ i : Fin k, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra h
      push_neg at h
      exact hST (Finset.ext h)
    obtain ⟨i, hi⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [eθ_gDen]

end GwExponent.Algebra

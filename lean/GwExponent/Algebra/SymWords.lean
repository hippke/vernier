-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# Degree parts as symmetric word sums; frame bound for `F_j` (package `SymWords`)

`F_j(y) = ∑_{w : Fin j → ι} c_w ∏ₜ y_{w t}` with `c_w = f̂(image w)/j!` on injective `w` and `0` otherwise
("spread f̂(S) evenly over the j! orderings of S"), `‖c‖² = ‖f_j‖²/j!`. Hence a frame bound at length `j`
with constant `K` gives `E_θ |F_j(μ_θ)| ≤ √(K/j!) ‖f_j‖`.

Source: LOWER.md Lemma 1.4, last sentence ("Consequently ... E|F_j(mu)|² <= C_0 lambda_j ||f_j||²").

Proof plan.
1. Fibres of `w ↦ univ.image w` on injective `w : Fin j → ι` over `S` with `|S| = j` have `j!` elements:
   they are in bijection with `Fin j ≃ S` (`Fintype.card_equiv`, `Fintype.card_fin`, `Finset.card_image_of_injective`),
   or count embeddings: `Fintype.card_embedding_eq`.
2. `degPart_eq_symWords`: `Finset.sum_fiberwise_of_maps_to` with the map `w ↦ univ.image w` into
   `powersetCard j univ`; on a fibre `∏ₜ y (w t) = ∏_{i ∈ S} y i` (`Finset.prod_image`).
3. `symCoef_normSq`: same fibre decomposition, `j! · (f̂(S)/j!)² = f̂(S)²/j!`.
4. `eθ_abs_le_sqrt`: Cauchy-Schwarz (`Finset.inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`
   with the constant function `1`), `Real.le_sqrt`, `Real.sqrt_le_sqrt`.
5. `degPart_frame`: combine with `FrameBound` applied to `symCoef f j`; `Real.sqrt_le_sqrt`,
   `Real.sqrt_mul'` (`degNormSq_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Symmetric word coefficients of the degree-`j` part. -/
noncomputable def symCoef (f : (ι → Bool) → ℝ) (j : ℕ) (w : Fin j → ι) : ℝ :=
  if Function.Injective w then walsh f (univ.image w) / (j.factorial : ℝ) else 0

/-- The fibre of `w ↦ univ.image w` over an `S` with `|S| = j`, restricted to injective `w`, is in bijection
with the equivalences `Fin j ≃ S`: a word `w` with image `S` gives `t ↦ (w t : S)`. -/
private noncomputable def sw_fiberEquiv {j : ℕ} {S : Finset ι} (w : Fin j → ι) (hinj : Function.Injective w)
    (himg : (univ : Finset (Fin j)).image w = S) : Fin j ≃ S :=
  Equiv.ofBijective (fun t => (⟨w t, by rw [← himg]; exact Finset.mem_image_of_mem w (Finset.mem_univ t)⟩ : S))
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun s => by
      have hs : (s : ι) ∈ (univ : Finset (Fin j)).image w := by rw [himg]; exact s.2
      obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hs
      exact ⟨t, Subtype.ext ht⟩⟩

/-- Counting lemma: the number of injective words of length `j` with image `S` is `j!` when `|S| = j`. -/
private lemma sw_card_fiber {j : ℕ} (S : Finset ι) (hS : S.card = j) :
    (((univ : Finset (Fin j → ι)).filter (fun w => (univ : Finset (Fin j)).image w = S)).filter
      (fun w => Function.Injective w)).card = j.factorial := by
  have hcard : Fintype.card (Fin j ≃ S) = j.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hS])),
      Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij (fun w hw => sw_fiberEquiv w (Finset.mem_filter.1 hw).2
    (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2) (fun w hw => Finset.mem_univ _) ?_ ?_
  · intro w1 hw1 w2 hw2 heq
    funext t
    have := congrArg (fun e : Fin j ≃ S => ((e t : S) : ι)) heq
    exact this
  · intro e _
    have hinj : Function.Injective (fun t => (e t : ι)) := fun t1 t2 h =>
      e.injective (Subtype.ext h)
    have himg : (univ : Finset (Fin j)).image (fun t => (e t : ι)) = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
        exact (e t).2
      · intro hx
        exact Finset.mem_image.2 ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
    refine ⟨fun t => (e t : ι), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, himg⟩, hinj⟩, ?_⟩
    exact Equiv.ext fun t => Subtype.ext rfl

/-- Summation over injective words: `∑_w [w injective] h(im w) = j! ∑_{|S| = j} h S`. -/
private lemma sw_sum_inj (h : Finset ι → ℝ) (j : ℕ) :
    ∑ w : Fin j → ι, (if Function.Injective w then h (univ.image w) else 0)
      = (j.factorial : ℝ) * ∑ S ∈ (univ : Finset ι).powersetCard j, h S := by
  rw [← Finset.sum_fiberwise (univ : Finset (Fin j → ι)) (fun w => (univ : Finset (Fin j)).image w)]
  have hzero : ∀ S : Finset ι, S ∈ (univ : Finset (Finset ι)) → S ∉ (univ : Finset ι).powersetCard j →
      ∑ w ∈ (univ : Finset (Fin j → ι)).filter (fun w => (univ : Finset (Fin j)).image w = S),
        (if Function.Injective w then h ((univ : Finset (Fin j)).image w) else 0) = 0 := by
    intro S _ hS
    refine Finset.sum_eq_zero fun w hw => ?_
    have himg : (univ : Finset (Fin j)).image w = S := (Finset.mem_filter.1 hw).2
    split_ifs with hinj
    · exfalso
      apply hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S.card = j := (Finset.mem_powersetCard.1 hS).2
  have hcongr : ∀ w ∈ (univ : Finset (Fin j → ι)).filter (fun w => (univ : Finset (Fin j)).image w = S),
      (if Function.Injective w then h ((univ : Finset (Fin j)).image w) else 0)
        = if Function.Injective w then h S else 0 := fun w hw => by
    rw [(Finset.mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, sw_card_fiber S hS']

theorem degPart_eq_symWords (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    degPart f j y = ∑ w : Fin j → ι, symCoef f j w * ∏ t, y (w t) := by
  have hterm : ∀ w : Fin j → ι, symCoef f j w * ∏ t, y (w t)
      = if Function.Injective w then (walsh f (univ.image w) * ∏ i ∈ univ.image w, y i) / (j.factorial : ℝ)
        else 0 := by
    intro w
    by_cases hw : Function.Injective w
    · rw [if_pos hw, Finset.prod_image (fun a _ b _ hab => hw hab)]
      unfold symCoef
      rw [if_pos hw]
      ring
    · rw [if_neg hw]
      unfold symCoef
      rw [if_neg hw]
      ring
  rw [Finset.sum_congr rfl fun w _ => hterm w]
  refine Eq.trans ?_ (Eq.symm (sw_sum_inj (fun S => (walsh f S * ∏ i ∈ S, y i) / (j.factorial : ℝ)) j))
  unfold degPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  field_simp

theorem symCoef_normSq (f : (ι → Bool) → ℝ) (j : ℕ) :
    ∑ w : Fin j → ι, symCoef f j w ^ 2 = degNormSq f j / (j.factorial : ℝ) := by
  have hterm : ∀ w : Fin j → ι, symCoef f j w ^ 2
      = if Function.Injective w then (walsh f (univ.image w) / (j.factorial : ℝ)) ^ 2 else 0 := by
    intro w
    unfold symCoef
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun w _ => hterm w]
  refine Eq.trans (sw_sum_inj (fun S => (walsh f S / (j.factorial : ℝ)) ^ 2) j) ?_
  unfold degNormSq
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  simp only [div_pow]
  rw [← Finset.sum_div]
  field_simp

theorem eθ_abs_le_sqrt (φ : Θ → ℝ) : eθ (fun θ => |φ θ|) ≤ Real.sqrt (eθ (fun θ => φ θ ^ 2)) := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0]
  · have hn : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.2 hpos
    refine (Real.le_sqrt (div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg (φ θ)) hn.le)
      (div_nonneg (Finset.sum_nonneg fun θ _ => sq_nonneg (φ θ)) hn.le)).2 ?_
    have hA := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Θ)) (f := fun θ => |φ θ|)
    simp only [sq_abs, Finset.card_univ] at hA
    rw [div_pow, div_le_div_iff₀ (pow_pos hn 2) hn]
    nlinarith [mul_le_mul_of_nonneg_right hA hn.le]

theorem degPart_frame (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j : ℕ} {K : ℝ} (hK : FrameBound μ j K) :
    eθ (fun θ => |degPart f j (μ θ)|) ≤
      Real.sqrt (K / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) := by
  have hφ : ∀ θ, degPart f j (μ θ) = ∑ w : Fin j → ι, symCoef f j w * ∏ t, μ θ (w t) :=
    fun θ => degPart_eq_symWords f j (μ θ)
  have h1 : eθ (fun θ => |degPart f j (μ θ)|)
      ≤ Real.sqrt (eθ (fun θ => (∑ w : Fin j → ι, symCoef f j w * ∏ t, μ θ (w t)) ^ 2)) := by
    have := eθ_abs_le_sqrt (fun θ => degPart f j (μ θ))
    simpa only [hφ] using this
  have h2 := hK (symCoef f j)
  rw [symCoef_normSq] at h2
  calc eθ (fun θ => |degPart f j (μ θ)|)
      ≤ Real.sqrt (eθ (fun θ => (∑ w : Fin j → ι, symCoef f j w * ∏ t, μ θ (w t)) ^ 2)) := h1
    _ ≤ Real.sqrt (K * (degNormSq f j / (j.factorial : ℝ))) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (K / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) := by
        rw [show K * (degNormSq f j / (j.factorial : ℝ)) = K / (j.factorial : ℝ) * degNormSq f j by ring,
          Real.sqrt_mul' _ (degNormSq_nonneg f j)]

end GwExponent.Algebra

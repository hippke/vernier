-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutProdFactor
import GwExponent.Algebra.ProdDefs
import GwExponent.Algebra.Walsh

/-!
# Windows by zeroing the means outside a letter set (package `ProdZeroOut`)

* FACTORS Lemma 1.1 (a): a frame bound for `μ` (constant `K ≥ 0`) is a frame bound for `zeroOut A μ`
  ("extend `c` by zero").
* For `f` depending only on `A`: `E_y f` depends only on `y|_A`, so `shift`, `degPart`, `l1Adv` are the same
  for `μ` and `zeroOut A μ`. Hence a window frame bound for `zeroOut A μ` controls the factors on `A`.
* Transfer from an embedded letter type: if `e : κ → ι` is injective with image `A`, a frame bound for the
  family `θ ↦ μ_θ ∘ e` (words over `κ`) is a frame bound for `zeroOut A μ`.
Source: FACTORS.md sect. 1 (setting, Lemma 1.1 (a)).

Proof plan.
1. `frameBound_zeroOut`: for `c` on `Fin k → ι`, `∏_t zeroOut A μ θ (w t) = [∀ t, w t ∈ A] ∏_t μ θ (w t)`
   (`Finset.prod_ite`-style; `Finset.prod_eq_zero` if some letter is outside `A`). So the sum equals the one for
   `c' w = if ∀ t, w t ∈ A then c w else 0`, and `∑ c'² ≤ ∑ c²` (termwise); `K ≥ 0`.
2. `degPart_zeroOut`: `walsh_eq_zero_of_depOn` kills `S ⊄ A`; for `S ⊆ A` the products agree (`Finset.prod_congr`,
   `if_pos`). `mlExt_zeroOut`: `mlExt_eq_sum_degPart` (Walsh) and step 2 termwise.
3. `shift_zeroOut`: `mlExt_zeroOut` at `μ θ` and at `0` (note `zeroOut A μ θ` is `fun i => if i ∈ A then …`).
4. `l1Adv_zeroOut`: unfold `l1Adv`, step 3.
5. `frameBound_zeroOut_of_emb`: by step 1's reduction, only words with all letters in `A` contribute; these are
   `e ∘ w'` for a unique `w' : Fin k → κ` (`he`, `hA`; `Function.Injective.comp_left`); reindex the sum
   (`Finset.sum_bij`/`Fintype.sum_equiv` on the subtype of such words, or `Finset.sum_image` with
   `Function.Injective.comp_left he`), apply `hfr` to `c' w' = c (e ∘ w')`, and
   `∑_{w'} c(e ∘ w')² ≤ ∑_w c w²` (`Finset.sum_image`, `Finset.sum_le_sum_of_subset_of_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Termwise identity: the `zeroOut` product over a word is the plain product when all its letters lie in
`A`, and `0` otherwise (some letter is then zeroed). -/
private lemma zeroOut_term {k : ℕ} (A : Finset ι) (μ : Θ → ι → ℝ) (c : (Fin k → ι) → ℝ) (θ : Θ)
    (w : Fin k → ι) :
    c w * ∏ t, zeroOut A μ θ (w t) = if ∀ t, w t ∈ A then c w * ∏ t, μ θ (w t) else 0 := by
  by_cases h : ∀ t, w t ∈ A
  · rw [if_pos h]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [zeroOut, h t]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨t, ht⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [zeroOut, ht]), mul_zero]

/-- The words over `ι` with all letters in `A` are exactly the images of words over `κ` under `e`
(`hA` says that `A` is the image of `e`). -/
private lemma forall_mem_iff_mem_image {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} (e : κ → ι)
    (A : Finset ι) (hA : ∀ i, i ∈ A ↔ ∃ a, e a = i) (w : Fin k → ι) :
    (∀ t, w t ∈ A) ↔ w ∈ (univ : Finset (Fin k → κ)).image (fun a t => e (a t)) := by
  constructor
  · intro h
    choose a ha using fun t => (hA (w t)).1 (h t)
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, funext fun t => ha t⟩
  · intro h t
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h
    exact (hA _).2 ⟨a t, rfl⟩

/-- The word map `a ↦ (t ↦ e (a t))` is injective when `e` is. -/
private lemma wordMap_injective {κ : Type*} {k : ℕ} {e : κ → ι} (he : Function.Injective e) :
    Function.Injective (fun (a : Fin k → κ) (t : Fin k) => e (a t)) :=
  fun a b h => funext fun t => he (congrFun h t)

theorem frameBound_zeroOut (μ : Θ → ι → ℝ) (A : Finset ι) {k : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hfr : FrameBound μ k K) : FrameBound (zeroOut A μ) k K := by
  unfold FrameBound at hfr ⊢
  intro c
  have hsq : ∑ w, (if ∀ t, w t ∈ A then c w else 0) ^ 2 ≤ ∑ w, c w ^ 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : ∀ t, w t ∈ A
    · simp [h]
    · rw [if_neg h, zero_pow two_ne_zero]
      exact sq_nonneg _
  have key : ∀ θ, (∑ w, c w * ∏ t, zeroOut A μ θ (w t))
      = ∑ w, (if ∀ t, w t ∈ A then c w else 0) * ∏ t, μ θ (w t) := by
    intro θ
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [zeroOut_term]
    by_cases h : ∀ t, w t ∈ A
    · simp [h]
    · simp [h]
  calc eθ (fun θ => (∑ w, c w * ∏ t, zeroOut A μ θ (w t)) ^ 2)
      = eθ (fun θ => (∑ w, (if ∀ t, w t ∈ A then c w else 0) * ∏ t, μ θ (w t)) ^ 2) := by
        simp only [key]
    _ ≤ K * ∑ w, (if ∀ t, w t ∈ A then c w else 0) ^ 2 := hfr _
    _ ≤ K * ∑ w, c w ^ 2 := mul_le_mul_of_nonneg_left hsq hK

theorem degPart_zeroOut {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) (j : ℕ) (y : ι → ℝ) :
    degPart f j (fun i => if i ∈ A then y i else 0) = degPart f j y := by
  unfold degPart
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ A
  · congr 1
    exact Finset.prod_congr rfl fun i hi => if_pos (hS hi)
  · rw [walsh_eq_zero_of_depOn hf hS, zero_mul, zero_mul]

theorem mlExt_zeroOut {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) (y : ι → ℝ) :
    mlExt f (fun i => if i ∈ A then y i else 0) = mlExt f y := by
  rw [mlExt_eq_sum_degPart, mlExt_eq_sum_degPart]
  exact Finset.sum_congr rfl fun j _ => degPart_zeroOut hf j y

theorem shift_zeroOut (μ : Θ → ι → ℝ) {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) (θ : Θ) :
    shift (zeroOut A μ) f θ = shift μ f θ := by
  unfold shift
  show mlExt f (fun i => if i ∈ A then μ θ i else 0) - mlExt f 0 = mlExt f (μ θ) - mlExt f 0
  rw [mlExt_zeroOut hf (μ θ)]

theorem l1Adv_zeroOut (μ : Θ → ι → ℝ) {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) :
    l1Adv (zeroOut A μ) f = l1Adv μ f := by
  unfold l1Adv
  simp only [shift_zeroOut μ hf]

theorem frameBound_zeroOut_of_emb {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : Θ → ι → ℝ) (e : κ → ι)
    (he : Function.Injective e) (A : Finset ι) (hA : ∀ i, i ∈ A ↔ ∃ a, e a = i) {k : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hfr : FrameBound (fun θ a => μ θ (e a)) k K) : FrameBound (zeroOut A μ) k K := by
  unfold FrameBound at hfr ⊢
  intro c
  -- the embedding of words over `κ` into words over `ι`
  have hφ := wordMap_injective (k := k) he
  have hmem := forall_mem_iff_mem_image (k := k) e A hA
  have key : ∀ θ, (∑ w, c w * ∏ t, zeroOut A μ θ (w t))
      = ∑ a : Fin k → κ, c (fun t => e (a t)) * ∏ t, μ θ (e (a t)) := by
    intro θ
    rw [Finset.sum_congr rfl fun w _ => zeroOut_term A μ c θ w]
    simp only [hmem]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image hφ.injOn]
  have hsq : ∑ a : Fin k → κ, c (fun t => e (a t)) ^ 2 ≤ ∑ w, c w ^ 2 := by
    calc ∑ a : Fin k → κ, c (fun t => e (a t)) ^ 2
        = ∑ w ∈ (univ : Finset (Fin k → κ)).image (fun a t => e (a t)), c w ^ 2 :=
          (Finset.sum_image (f := fun w => c w ^ 2) hφ.injOn).symm
      _ ≤ ∑ w, c w ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc eθ (fun θ => (∑ w, c w * ∏ t, zeroOut A μ θ (w t)) ^ 2)
      = eθ (fun θ => (∑ a : Fin k → κ, c (fun t => e (a t)) * ∏ t, μ θ (e (a t))) ^ 2) := by
        simp only [key]
    _ ≤ K * ∑ a : Fin k → κ, c (fun t => e (a t)) ^ 2 := hfr (fun a => c (fun t => e (a t)))
    _ ≤ K * ∑ w, c w ^ 2 := mul_le_mul_of_nonneg_left hsq hK

end GwExponent.Algebra

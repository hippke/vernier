-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkFrob

/-!
# The real letters of the dilation form a contraction of size `2s` (package `SpkContract`)

With `RowColBound A s` (`∑ A Aᴴ ≤ s I`, `∑ Aᴴ A ≤ s I`):
* `∑_{(l,q)} |rlet A (l,q) v|² ≤ 2 s |v|²` for all `v` on `r ⊕ c`;
* `‖dil X‖_F² = 2 ‖X‖_F²` and `∑_{(l,q)} ‖rlet A (l,q)‖_F² = 4 hsSq A`.

Source: SPIKE.md Thm 1 step 2 (`∑_r R_rᴴ R_r = 2 diag(∑ A Aᴴ, ∑ Aᴴ A) ≤ 2σ² I`) and step 5
(`tr Φ(I) = ∑_l 4 ‖A_l‖_F² / (2σ²)`).

Proof plan.
1. `cnsq_sum_type`: `Fintype.sum_sum_type`.
2. `dil_mulVec_cnsq`: `(dil X *ᵥ v) (Sum.inl a) = (X *ᵥ v_r) a` and `(dil X *ᵥ v) (Sum.inr b) = (Xᴴ *ᵥ v_l) b`
   (`Matrix.fromBlocks_mulVec` or unfold `mulVec`, `dotProduct`, `Fintype.sum_sum_type`, `fromBlocks_apply₁₁` ...,
   `zero_apply`, `zero_mul`, `zero_add`); then step 1.
3. `norm_phq`: `fin_cases q`; `norm_one`, `Complex.norm_I`.
4. `rlet_contract`: `rlet A (l, q) = dil (phq q • A l)`, step 2, `Matrix.smul_mulVec_assoc`/`Matrix.smul_mulVec`,
   `Matrix.conjTranspose_smul`, `cnsq_smul`, `norm_star`, step 3: each term equals
   `cnsq (A l *ᵥ v_r) + cnsq ((A l)ᴴ *ᵥ v_l)`; `Fintype.sum_prod_type`, `Fin.sum_univ_two`: total
   `2 (∑_l cnsq (A l *ᵥ v_r) + ∑_l cnsq ((A l)ᴴ *ᵥ v_l)) ≤ 2 (s cnsq v_r + s cnsq v_l) = 2 s cnsq v` (`hA.1`, `hA.2`,
   step 1).
5. `cfrob_dil`: `Fintype.sum_sum_type` twice, `fromBlocks_apply..`, `norm_zero`, `cfrob_conjTranspose`.
6. `sum_cfrob_rlet`: step 5, `cfrob_smul`, step 3, `Fintype.sum_prod_type`, `Fin.sum_univ_two`, `hsSq`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c]

theorem cnsq_sum_type (v : r ⊕ c → ℂ) :
    cnsq v = cnsq (fun a => v (Sum.inl a)) + cnsq (fun b => v (Sum.inr b)) := by
  unfold cnsq
  exact Fintype.sum_sum_type _

theorem dil_mulVec_cnsq (X : Matrix r c ℂ) (v : r ⊕ c → ℂ) :
    cnsq (dil X *ᵥ v) =
      cnsq (X *ᵥ (fun b => v (Sum.inr b))) + cnsq (Xᴴ *ᵥ (fun a => v (Sum.inl a))) := by
  have h1 : ∀ a, (dil X *ᵥ v) (Sum.inl a) = (X *ᵥ (fun b => v (Sum.inr b))) a := by
    intro a
    simp [dil, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]
  have h2 : ∀ b, (dil X *ᵥ v) (Sum.inr b) = (Xᴴ *ᵥ (fun a => v (Sum.inl a))) b := by
    intro b
    simp [dil, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
  unfold cnsq
  rw [Fintype.sum_sum_type]
  simp only [h1, h2]

theorem norm_phq (q : Fin 2) : ‖phq q‖ = 1 := by
  unfold phq
  fin_cases q <;> simp

theorem rlet_contract (A : L → Matrix r c ℂ) {s : ℝ} (hA : RowColBound A s) (v : r ⊕ c → ℂ) :
    ∑ k : L × Fin 2, cnsq (rlet A k *ᵥ v) ≤ 2 * s * cnsq v := by
  -- one real letter: its quadratic form is the sum of the two blocks of `A l`
  have key : ∀ (l : L) (q : Fin 2), cnsq (rlet A (l, q) *ᵥ v) =
      cnsq (A l *ᵥ (fun b => v (Sum.inr b))) + cnsq ((A l)ᴴ *ᵥ (fun a => v (Sum.inl a))) := by
    intro l q
    show cnsq (dil (phq q • A l) *ᵥ v) = _
    rw [dil_mulVec_cnsq, Matrix.smul_mulVec, Matrix.conjTranspose_smul, Matrix.smul_mulVec]
    simp [cnsq_smul, norm_phq]
  have hsum : ∑ k : L × Fin 2, cnsq (rlet A k *ᵥ v) =
      2 * (∑ l, cnsq (A l *ᵥ (fun b => v (Sum.inr b))) +
        ∑ l, cnsq ((A l)ᴴ *ᵥ (fun a => v (Sum.inl a)))) := by
    rw [Fintype.sum_prod_type, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_two, key, key]
    ring
  rw [hsum, cnsq_sum_type v]
  have hc := hA.2 (fun b => v (Sum.inr b))
  have hr := hA.1 (fun a => v (Sum.inl a))
  nlinarith [hc, hr]

theorem cfrob_dil (X : Matrix r c ℂ) : cfrob (dil X) = 2 * cfrob X := by
  have hT : ∑ b, ∑ a, ‖X a b‖ ^ 2 = ∑ a, ∑ b, ‖X a b‖ ^ 2 := Finset.sum_comm
  have hTc : ∑ a, ∑ b, ‖Xᴴ a b‖ ^ 2 = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
    have h := cfrob_conjTranspose X
    unfold cfrob at h
    exact h
  unfold cfrob
  simp only [dil]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
    zero_pow two_ne_zero, Finset.sum_const_zero, zero_add, add_zero]
  linarith [hT, hTc]

theorem sum_cfrob_rlet (A : L → Matrix r c ℂ) : ∑ k : L × Fin 2, cfrob (rlet A k) = 4 * hsSq A := by
  calc ∑ k : L × Fin 2, cfrob (rlet A k) = ∑ l, ∑ q : Fin 2, 2 * cfrob (A l) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
        show cfrob (dil (phq q • A l)) = _
        rw [cfrob_dil, cfrob_smul, norm_phq]
        ring
    _ = 4 * hsSq A := by
        simp only [Fin.sum_univ_two]
        unfold hsSq
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

end GwExponent.Algebra

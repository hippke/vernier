-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrClass
import GwExponent.Algebra.StrDatum
import GwExponent.Algebra.StrTen

/-!
# Decomposition identity and norm bounds of Thm 1's split maps (package `StrIdent`)

SPLIT Lemma 2.0 in size form: for `x ∈ V_k` (symmetric, supported on injective words) the class restrictions add up to
`x` and are pairwise disjointly supported, so (with the class sums of `StrClass`)
`x(y^{⊗k}) = ∑_κ ω_κ (D_κ x)(y^{⊗k})` and `ω_κ ‖D_κ x‖² ≤ ‖x‖²` (`N_s ≤ 1`).

Proof plan.
- `strD_identity`: `tEval x y = ∑_w x w ∏ y(w a)`; insert `[inj w]` (`inSpan_inj`) and then `datum_unique` (`= 1`) for
  `M = univ.image w` (`|M| = k`: `Finset.card_image_of_injective`, `Finset.card_univ`, `Fintype.card_fin`); distribute
  (`Finset.mul_sum`, `Finset.sum_comm`); per class `class1_sum`/`class2_sum` with `Φ w = x w · ∏ y (w a)` (invariant:
  `inSpan_perm`, `Equiv.prod_comp`); recognise `tEval (strD1 … x) y` via `maskL_apply`.
- `strD1_norm`: `tNormSq (strD1 x) = ∑_w [mask] x w²` (`maskL_apply`, `ite_pow`); `class1_sum` with `Φ = x²` gives
  `w1 · tNormSq (strD1 x) = ∑_w [class] x w² ≤ ∑_w x w² = tNormSq x` (`Finset.sum_le_sum`, `ite_le`, `sq_nonneg`).
- `strD2_norm`: same with `class2_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A word of `Fin k → ι` with `k ≥ 2b + 16` has `b < k`. -/
private theorem lt_of_kLeaf {b k : ℕ} (hk : kLeaf b ≤ k) : b < k := by
  have hk' : 2 * b + 16 ≤ k := hk
  omega

/-- The tensor `x` is symmetric under row permutations, so the summand `x(w) ∏_a y(w a)` is too. -/
private theorem summand_perm {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {k : ℕ}
    {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) (y : ι → ℝ) (σ : Equiv.Perm (Fin k))
    (w : Fin k → ι) : x (w ∘ σ) * ∏ a, y ((w ∘ σ) a) = x w * ∏ a, y (w a) := by
  rw [inSpan_perm hS hx σ w]
  congr 1
  exact Equiv.prod_comp σ (fun a => y (w a))

open Classical in
/-- Class-restricted evaluation: `tEval` of the case-1 split map is the sum of the summands over the words of the
class (the injective words whose datum is case 1 with child on the rows `≥ f`). -/
private theorem tEval_strD1 {sp : Finset ι → Finset ι} {b k f : ℕ} {x : (Fin k → ι) → ℝ}
    (y : ι → ℝ) :
    tEval (strD1 sp b k f x) y = ∑ w : Fin k → ι,
      (if Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w)
        then x w * ∏ a, y (w a) else 0) := by
  classical
  unfold tEval strD1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [maskL_apply]
  split_ifs <;> simp

open Classical in
/-- Class-restricted evaluation of the case-2 split map. -/
private theorem tEval_strD2 {sp : Finset ι → Finset ι} {b k f k1 : ℕ} {x : (Fin k → ι) → ℝ} (y : ι → ℝ) :
    tEval (strD2 sp b k f k1 x) y = ∑ w : Fin k → ι,
      (if Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
          ((rowsGe k (f + k1)).image w) then x w * ∏ a, y (w a) else 0) := by
  classical
  unfold tEval strD2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [maskL_apply]
  split_ifs <;> simp

theorem strD_identity {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k : ℕ} (hb : 8 ≤ b)
    (hk : kLeaf b ≤ k) {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) (y : ι → ℝ) :
    tEval x y =
      ∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * tEval (strD1 sp b k f x) y +
      ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (w2 k f k1 : ℝ) * tEval (strD2 sp b k f k1 x) y := by
  classical
  have hbk : b < k := lt_of_kLeaf hk
  have hsp : IsSplitRule sp := hS.1
  -- Pointwise: a word contributes once to the datum sum (for injective words; others vanish).
  have hpt : ∀ w : Fin k → ι, x w * ∏ a, y (w a) =
      (∑ f ∈ Icc b (b + 6), if Function.Injective w ∧
          IsD1 sp (k - b) (univ.image w) (sel1 sp (k - b) (univ.image w)) ∧
            (sel1 sp (k - b) (univ.image w)).card = k - f then x w * ∏ a, y (w a) else 0) +
      (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), if Function.Injective w ∧
          IsD2 sp (k - b) (univ.image w) (sp (coreSet sp (k - b) (univ.image w)))
            (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))) ∧
          (sp (coreSet sp (k - b) (univ.image w))).card = k1 ∧
          (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card = k - f - k1
          then x w * ∏ a, y (w a) else 0) := by
    intro w
    by_cases hw : Function.Injective w
    · have hcard : (univ.image w).card = k := by
        rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
      have hd := datum_unique hsp hb hk (univ.image w) hcard
      have h := congrArg (fun t => (x w * ∏ a, y (w a)) * t) hd
      simp only [mul_one, mul_add, Finset.mul_sum] at h
      refine h.symm.trans ?_
      simp only [hw, true_and]
      congr 1
      · exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp_all
      · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k1 _ => by split_ifs <;> simp_all
    · have h0 : x w = 0 := inSpan_inj hS hx w hw
      simp [hw, h0]
  -- Sum over words, then exchange the order of summation to get one sum per class.
  have hsum : tEval x y =
      (∑ f ∈ Icc b (b + 6), ∑ w : Fin k → ι, if Function.Injective w ∧
          IsD1 sp (k - b) (univ.image w) (sel1 sp (k - b) (univ.image w)) ∧
            (sel1 sp (k - b) (univ.image w)).card = k - f then x w * ∏ a, y (w a) else 0) +
      (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), ∑ w : Fin k → ι, if Function.Injective w ∧
          IsD2 sp (k - b) (univ.image w) (sp (coreSet sp (k - b) (univ.image w)))
            (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))) ∧
          (sp (coreSet sp (k - b) (univ.image w))).card = k1 ∧
          (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card = k - f - k1
          then x w * ∏ a, y (w a) else 0) := by
    unfold tEval
    rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
  rw [hsum]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hf' : f ≤ k := by
      rw [Finset.mem_Icc] at hf
      have hk' : 2 * b + 16 ≤ k := hk
      omega
    have h := class1_sum hsp hbk hf' (fun w => x w * ∏ a, y (w a)) (summand_perm hS hx y)
    rw [tEval_strD1, ← h]
  · refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun k1 hk1 => ?_
    have hf2 : f + k1 ≤ k := by
      rw [Finset.mem_range] at hf
      rw [Finset.mem_Icc] at hk1
      omega
    have h := class2_sum hsp hbk hf2 (fun w => x w * ∏ a, y (w a)) (summand_perm hS hx y)
    rw [tEval_strD2, ← h]

theorem strD1_norm {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ} (hbk : b < k) (hf : f ≤ k)
    {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) :
    (w1 k f : ℝ) * tNormSq (strD1 sp b k f x) ≤ tNormSq x := by
  classical
  have hsp : IsSplitRule sp := hS.1
  have hΦ : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → ι), x (w ∘ σ) ^ 2 = x w ^ 2 := by
    intro σ w
    rw [inSpan_perm hS hx σ w]
  have h := class1_sum hsp hbk hf (fun w => x w ^ 2) hΦ
  -- Norm of the masked tensor: the squares of the words of the case-1 class with child on the rows `≥ f`.
  have ht : tNormSq (strD1 sp b k f x) = ∑ w : Fin k → ι,
      (if Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w) then x w ^ 2 else 0) := by
    unfold tNormSq strD1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [maskL_apply]
    split_ifs <;> simp
  rw [ht, ← h]
  unfold tNormSq
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs <;> first | exact le_refl _ | positivity

theorem strD2_norm {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f k1 : ℕ}
    (hbk : b < k) (hf : f + k1 ≤ k) {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) :
    (w2 k f k1 : ℝ) * tNormSq (strD2 sp b k f k1 x) ≤ tNormSq x := by
  classical
  have hsp : IsSplitRule sp := hS.1
  have hΦ : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → ι), x (w ∘ σ) ^ 2 = x w ^ 2 := by
    intro σ w
    rw [inSpan_perm hS hx σ w]
  have h := class2_sum hsp hbk hf (fun w => x w ^ 2) hΦ
  -- Norm of the masked tensor: the squares of the words of the case-2 class.
  have ht : tNormSq (strD2 sp b k f k1 x) = ∑ w : Fin k → ι,
      (if Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
          ((rowsGe k (f + k1)).image w) then x w ^ 2 else 0) := by
    unfold tNormSq strD2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [maskL_apply]
    split_ifs <;> simp
  rw [ht, ← h]
  unfold tNormSq
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs <;> first | exact le_refl _ | positivity

end GwExponent.Algebra

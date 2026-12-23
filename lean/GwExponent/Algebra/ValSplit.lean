-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValWalshOrth
import GwExponent.Algebra.Walsh

/-!
# Hoeffding split `T = T^small + T^large` (package `ValSplit`)

Statements.
* `shift μ f θ = ∑_{S ≠ ∅} f̂(S) ∏_{i∈S} μ_{θ,i}` and `nullVar f = 0 → shift μ f θ = 0`.
* For a restriction `restrictW P f`: Walsh coefficients `[P S] f̂(S)`, shift `∑_{S≠∅, P S} f̂(S) μ^S`,
  null variance `∑_{S≠∅, P S} f̂(S)²`.
* `shift f = shift T^small + shift T^large`, `Var₀ f = Var₀ T^small + Var₀ T^large` (orthogonal split,
  VALIANT.md proof of Theorem 5, first paragraph).
* `T^small` has Walsh degree `≤ 4` ("each time index carries two bits"): `|S| ≤ 2 |tset S|`.
* Complex statistics reduce to real ones: if `T = A + iB` detects `θ` in the complex sense
  (`|ΔA|² + |ΔB|² ≥ c² (Var A + Var B)`, `Var A + Var B > 0`), then `A` or `B` detects `θ` with the same `c`.

Source: VALIANT.md 3.2 (Hoeffding decomposition), 3.3 (proof of Theorem 5), 3.1 (complex coefficients).

Proof plan.
1. `walsh_restrictW`: unfold `restrictW`, `walsh_ofCoef`.
2. `shift_eq_sum_walsh`: `mlExt_eq_walsh` (Walsh.lean) at `μ θ` and at `0`; at `0` only `S = ∅` survives
   (`Finset.prod_eq_zero` for `S` nonempty, `Finset.prod_empty`; `Finset.sum_eq_single`); split
   `univ = {∅} ∪ filter Nonempty` (`Finset.sum_filter_add_sum_filter_not`, `Finset.not_nonempty_iff_eq_empty`).
3. `nullVar_restrictW`: `nullVar_eq_sum_walsh` + step 1, `Finset.sum_filter`, `ite_pow`, `zero_pow`.
   `shift_restrictW`: step 2 + step 1, `Finset.sum_filter`, `ite_mul`, `zero_mul`.
4. `shift_split`, `nullVar_split`: steps 2-3; the predicates `card ≤ 2` and `3 ≤ card` are complementary
   (`omega`); `Finset.sum_filter_add_sum_filter_not` on `filter Nonempty`.
5. `shift_eq_zero_of_nullVar_eq_zero`: `nullVar_eq_sum_walsh` and `Finset.sum_eq_zero_iff_of_nonneg`
   give `f̂(S) = 0` for all `S ≠ ∅`; then step 2.
6. `card_le_two_mul_card_tset`: `S ⊆ tset S ×ˢ univ` (`Finset.subset_product` or direct `mem_image`),
   `Finset.card_le_card`, `Finset.card_product`, `Finset.card_univ`, `Fintype.card_fin`.
   `smallPart_walsh_eq_zero`: step 1 and `omega`.
7. `detects_of_complex`: case split on `nullVar A = 0` / `nullVar B = 0` (`nullVar_nonneg`) using step 5;
   otherwise `by_contra` + `push_neg` on both; from `c √V ≤ |Δ|` ⇔ `c² V ≤ Δ²` (for `c ≥ 0`, `V ≥ 0`:
   `Real.sqrt_le_sqrt`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul_self`, `abs_le_abs`, `sq_le_sq'`,
   `Real.le_sqrt`, `mul_pow`, `Real.sq_sqrt`). `nlinarith`/`linarith` for the sum.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The nonempty subsets of `ι` written as `univ.erase ∅`. -/
private lemma valSplit_filter_nonempty :
    (univ : Finset (Finset ι)).filter (fun S => S.Nonempty) = univ.erase ∅ := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
  exact Finset.nonempty_iff_ne_empty

/-- Splitting a sum over nonempty sets according to a predicate `P` and its complement `Q`. -/
private lemma valSplit_sum_split {M : Type*} [AddCommMonoid M] (g : Finset ι → M)
    (P Q : Finset ι → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ S, Q S ↔ ¬ P S) :
    ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty ∧ P S), g S
      + ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty ∧ Q S), g S
      = ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty), g S := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.Nonempty <;> by_cases hP : P S <;> simp [h, hP, hPQ S]

/-- Real-valued version: `c √V ≤ |D|` follows from `c² V ≤ D²` (for `c, V ≥ 0`). -/
private lemma valSplit_le_of_sq {c V D : ℝ} (hc : 0 ≤ c) (hV : 0 ≤ V) (h : c ^ 2 * V ≤ D ^ 2) :
    c * Real.sqrt V ≤ |D| := by
  have hsq : (c * Real.sqrt V) ^ 2 ≤ |D| ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hV]
    exact h
  nlinarith [abs_nonneg D, mul_nonneg hc (Real.sqrt_nonneg V)]

theorem walsh_restrictW (P : Finset ι → Prop) [DecidablePred P] (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (restrictW P f) S = if P S then walsh f S else 0 := by
  unfold restrictW
  exact walsh_ofCoef _ S

theorem shift_eq_sum_walsh (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) :
    shift μ f θ = ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty),
      walsh f S * ∏ i ∈ S, μ θ i := by
  have h0 : mlExt f 0 = walsh f ∅ := by
    rw [mlExt_eq_walsh, Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro S _ hS
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
      rw [Finset.prod_eq_zero hi (by simp : (0 : ι → ℝ) i = 0), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsplit := Finset.add_sum_erase (univ : Finset (Finset ι))
    (fun S => walsh f S * ∏ i ∈ S, μ θ i) (Finset.mem_univ ∅)
  simp only [Finset.prod_empty, mul_one] at hsplit
  unfold shift
  rw [h0, mlExt_eq_walsh, valSplit_filter_nonempty]
  linarith

theorem nullVar_restrictW (P : Finset ι → Prop) [DecidablePred P] (f : (ι → Bool) → ℝ) :
    nullVar (restrictW P f) =
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty ∧ P S), walsh f S ^ 2 := by
  rw [nullVar_eq_sum_walsh]
  simp only [Finset.sum_filter, walsh_restrictW]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.Nonempty <;> by_cases hP : P S <;> simp [h, hP]

theorem shift_restrictW (μ : Θ → ι → ℝ) (P : Finset ι → Prop) [DecidablePred P]
    (f : (ι → Bool) → ℝ) (θ : Θ) :
    shift μ (restrictW P f) θ =
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty ∧ P S),
        walsh f S * ∏ i ∈ S, μ θ i := by
  rw [shift_eq_sum_walsh]
  simp only [Finset.sum_filter, walsh_restrictW]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.Nonempty <;> by_cases hP : P S <;> simp [h, hP]

theorem shift_eq_zero_of_nullVar_eq_zero (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ)
    (hf : nullVar f = 0) (θ : Θ) : shift μ f θ = 0 := by
  have hsum := hf
  rw [nullVar_eq_sum_walsh] at hsum
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg (walsh f S)).1 hsum
  rw [shift_eq_sum_walsh]
  refine Finset.sum_eq_zero fun S hS => ?_
  have h1 : walsh f S = 0 := by
    have h2 := hsq S hS
    simpa using h2
  rw [h1, zero_mul]

theorem detects_of_complex (μ : Θ → ι → ℝ) (A B : (ι → Bool) → ℝ) {c : ℝ} (hc : 0 ≤ c) (θ : Θ)
    (hV : 0 < nullVar A + nullVar B)
    (h : c ^ 2 * (nullVar A + nullVar B) ≤ shift μ A θ ^ 2 + shift μ B θ ^ 2) :
    Detects μ A c θ ∨ Detects μ B c θ := by
  unfold Detects
  have hA0 := nullVar_nonneg A
  have hB0 := nullVar_nonneg B
  rw [mul_add] at h
  by_cases hA : nullVar A = 0
  · -- `A` has no variance, hence no shift: `B` must detect
    have hDA : shift μ A θ = 0 := shift_eq_zero_of_nullVar_eq_zero μ A hA θ
    have hBpos : 0 < nullVar B := by linarith
    right
    refine ⟨hBpos, valSplit_le_of_sq hc hB0 ?_⟩
    rw [hA, hDA] at h
    nlinarith
  · by_cases hB : nullVar B = 0
    · -- `B` has no variance, hence no shift: `A` must detect
      have hDB : shift μ B θ = 0 := shift_eq_zero_of_nullVar_eq_zero μ B hB θ
      have hApos : 0 < nullVar A := by linarith
      left
      refine ⟨hApos, valSplit_le_of_sq hc hA0 ?_⟩
      rw [hB, hDB] at h
      nlinarith
    · have hApos : 0 < nullVar A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBpos : 0 < nullVar B := lt_of_le_of_ne hB0 (Ne.symm hB)
      by_contra hn
      rw [not_or] at hn
      obtain ⟨hA', hB'⟩ := hn
      have hA2 : |shift μ A θ| < c * Real.sqrt (nullVar A) :=
        not_le.1 (fun hle => hA' ⟨hApos, hle⟩)
      have hB2 : |shift μ B θ| < c * Real.sqrt (nullVar B) :=
        not_le.1 (fun hle => hB' ⟨hBpos, hle⟩)
      have hX : c ^ 2 * nullVar A = (c * Real.sqrt (nullVar A)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA0]
      have hY : c ^ 2 * nullVar B = (c * Real.sqrt (nullVar B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB0]
      have hDA : shift μ A θ ^ 2 < c ^ 2 * nullVar A := by
        rw [hX]
        nlinarith [hA2, abs_nonneg (shift μ A θ), sq_abs (shift μ A θ)]
      have hDB : shift μ B θ ^ 2 < c ^ 2 * nullVar B := by
        rw [hY]
        nlinarith [hB2, abs_nonneg (shift μ B θ), sq_abs (shift μ B θ)]
      linarith

end Generic

section Times

variable {L : Type*} [Fintype L] [DecidableEq L] {Θ : Type*} [Fintype Θ]

theorem shift_split (μ : Θ → L × Fin 2 → ℝ) (f : (L × Fin 2 → Bool) → ℝ) (θ : Θ) :
    shift μ f θ = shift μ (smallPart f) θ + shift μ (largePart f) θ := by
  have hPQ : ∀ S : Finset (L × Fin 2), 3 ≤ (tset S).card ↔ ¬ (tset S).card ≤ 2 :=
    fun S => by constructor <;> intro h <;> omega
  unfold smallPart largePart
  rw [shift_restrictW, shift_restrictW, shift_eq_sum_walsh]
  exact (valSplit_sum_split (fun S => walsh f S * ∏ i ∈ S, μ θ i)
    (fun S => (tset S).card ≤ 2) (fun S => 3 ≤ (tset S).card) hPQ).symm

theorem nullVar_split (f : (L × Fin 2 → Bool) → ℝ) :
    nullVar f = nullVar (smallPart f) + nullVar (largePart f) := by
  have hPQ : ∀ S : Finset (L × Fin 2), 3 ≤ (tset S).card ↔ ¬ (tset S).card ≤ 2 :=
    fun S => by constructor <;> intro h <;> omega
  unfold smallPart largePart
  rw [nullVar_restrictW, nullVar_restrictW, nullVar_eq_sum_walsh]
  exact (valSplit_sum_split (fun S => walsh f S ^ 2)
    (fun S => (tset S).card ≤ 2) (fun S => 3 ≤ (tset S).card) hPQ).symm

theorem card_le_two_mul_card_tset (S : Finset (L × Fin 2)) : S.card ≤ 2 * (tset S).card := by
  have hsub : S ⊆ tset S ×ˢ (univ : Finset (Fin 2)) := by
    intro x hx
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ _⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem smallPart_walsh_eq_zero (f : (L × Fin 2 → Bool) → ℝ) {S : Finset (L × Fin 2)}
    (hS : 4 < S.card) : walsh (smallPart f) S = 0 := by
  have h := card_le_two_mul_card_tset S
  have hn : ¬ (tset S).card ≤ 2 := by omega
  unfold smallPart
  rw [walsh_restrictW]
  exact if_neg hn

end Times

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircRows

/-!
# The span predicate `InSpan` and flattening rank (package `CircSpan`)

`InSpan U t A T`: `T = ∑_{h < t} U h A ⊗ Q_h` with `Q_h` depending only on the rows outside `A`.
Closure properties used by the rank induction (`CircTermRank`) and the step to `CutRankLE` (CutDefs).

Proof plan (each a few lines; `Q` is built explicitly).
1. `inSpan_zero`: `Q = 0`. `inSpan_add`: `Q h = Q₁ h + Q₂ h` (`Finset.sum_add_distrib`, `mul_add`;
   `RowsDep` of a sum is immediate). `inSpan_sum`: `Finset.induction_on` with steps `inSpan_zero`, `inSpan_add`
   (and `inSpan_congr` to rewrite `fun w => ∑ ...`).
2. `inSpan_congr`: same `Q`, rewrite pointwise.
3. `inSpan_mul_right`: `Q' h = fun w => Q h w * G w`; `RowsDep Aᶜ G` from `RowsDep B G`, `B ⊆ Aᶜ`
   (`Finset.subset_compl_iff_disjoint_left` / `disjoint_left`, `rowsDep_mono`), `rowsDep_mul`;
   `Finset.sum_mul`, `mul_assoc`. `inSpan_mul_left`: from `inSpan_mul_right` and `mul_comm` (`inSpan_congr`).
4. `inSpan_atom`: `Q h = if h = k then G else 0`; `Finset.sum_ite_eq'` with `k ∈ range t`.
5. `inSpan_mono`: same `Q` multiplied by the indicator of `h < t`
   (`Q' h = if h < t then Q h else 0`); `Finset.sum_subset` (`range_subset.2`), extra terms vanish.
6. `cutRankLE_of_inSpan`: `u r = U r A`, `v r = Q r` for `r : Fin t`; `Finset.sum_range` converts
   `∑_{h ∈ range t}` to `∑_{r : Fin t}`. `cutRankLE_mono`: pad with zero factors (`u r = 0` for `r ≥ R`,
   via `Fin.castLE`-inverse: `u' r = if h : (r : ℕ) < R then u ⟨r, h⟩ else 0`; `Fin.sum_univ_eq_sum_range`
   and `Finset.sum_subset`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}
  (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ)

/-- The zero function lies in every span. -/
theorem inSpan_zero (t : ℕ) (A : Finset (Fin j)) : InSpan U t A (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun w => ?_⟩
  simp

/-- Pointwise equal functions have the same span membership. -/
theorem inSpan_congr {t : ℕ} {A : Finset (Fin j)} {T T' : (Fin j → ι) → ℝ} (hT : InSpan U t A T)
    (h : ∀ w, T w = T' w) : InSpan U t A T' := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  exact ⟨Q, hQ, fun w => (h w).symm.trans (hTQ w)⟩

/-- The span is closed under addition. -/
theorem inSpan_add {t : ℕ} {A : Finset (Fin j)} {T T' : (Fin j → ι) → ℝ} (hT : InSpan U t A T)
    (hT' : InSpan U t A T') : InSpan U t A (fun w => T w + T' w) := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  obtain ⟨Q', hQ', hTQ'⟩ := hT'
  refine ⟨fun h w => Q h w + Q' h w, fun h w w' hw => ?_, fun w => ?_⟩
  · simp only [hQ h w w' hw, hQ' h w w' hw]
  · simp only [hTQ w, hTQ' w, mul_add, Finset.sum_add_distrib]

/-- The span is closed under finite sums. -/
theorem inSpan_sum {α : Type*} (s : Finset α) {t : ℕ} {A : Finset (Fin j)} (T : α → (Fin j → ι) → ℝ)
    (hT : ∀ a ∈ s, InSpan U t A (T a)) : InSpan U t A (fun w => ∑ a ∈ s, T a w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact inSpan_congr U (inSpan_zero U t A) (fun w => by simp)
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, InSpan U t A (T b) := fun b hb => hT b (mem_insert_of_mem hb)
    exact inSpan_congr U (inSpan_add U (hT a (mem_insert_self a s)) (ih hs))
      (fun w => by simp [Finset.sum_insert ha])

/-- Multiplying by a function that depends only on the rows outside `A` keeps the span. -/
theorem inSpan_mul_right {t : ℕ} {A B : Finset (Fin j)} {T G : (Fin j → ι) → ℝ} (hT : InSpan U t A T)
    (hG : RowsDep B G) (hAB : Disjoint A B) : InSpan U t A (fun w => T w * G w) := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  have hBA : B ⊆ Aᶜ := fun x hx => Finset.mem_compl.mpr (fun hxA => Finset.disjoint_left.mp hAB hxA hx)
  have hG' : RowsDep Aᶜ G := rowsDep_mono hBA hG
  refine ⟨fun h w => Q h w * G w, fun h => rowsDep_mul (hQ h) hG', fun w => ?_⟩
  show T w * G w = ∑ h ∈ range t, U h A w * (Q h w * G w)
  rw [hTQ w, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun h _ => by ring)

/-- Multiplying on the left by a function that depends only on the rows outside `A` keeps the span. -/
theorem inSpan_mul_left {t : ℕ} {A B : Finset (Fin j)} {T G : (Fin j → ι) → ℝ} (hT : InSpan U t A T)
    (hG : RowsDep B G) (hAB : Disjoint A B) : InSpan U t A (fun w => G w * T w) := by
  exact inSpan_congr U (inSpan_mul_right U hT hG hAB) (fun w => mul_comm _ _)

/-- The atoms `U k A ⊗ G` with `k < t` and `G` depending only on the rows outside `A` lie in the span. -/
theorem inSpan_atom {t k : ℕ} (hk : k < t) {A : Finset (Fin j)} {G : (Fin j → ι) → ℝ}
    (hG : RowsDep Aᶜ G) : InSpan U t A (fun w => U k A w * G w) := by
  refine ⟨fun h w => if h = k then G w else 0, fun h => ?_, fun w => ?_⟩
  · by_cases hh : h = k
    · simp only [if_pos hh]; exact hG
    · simp only [if_neg hh]; exact fun _ _ _ => rfl
  · simp [mul_ite, hk]

/-- Enlarging the number of terms keeps the span. -/
theorem inSpan_mono {t t' : ℕ} (htt : t ≤ t') {A : Finset (Fin j)} {T : (Fin j → ι) → ℝ}
    (hT : InSpan U t A T) : InSpan U t' A T := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  refine ⟨fun h w => if h < t then Q h w else 0, fun h => ?_, fun w => ?_⟩
  · by_cases hh : h < t
    · simp only [if_pos hh]; exact hQ h
    · simp only [if_neg hh]; exact fun _ _ _ => rfl
  · rw [hTQ w]
    refine (Finset.sum_congr rfl (fun h hh => ?_)).trans
      (Finset.sum_subset (Finset.range_mono htt) (fun h _ hn => ?_))
    · dsimp only
      rw [if_pos (mem_range.1 hh)]
    · dsimp only
      rw [if_neg (fun hlt => hn (mem_range.2 hlt)), mul_zero]

/-- A span representation with `t` terms gives a flattening decomposition of rank at most `t`. -/
theorem cutRankLE_of_inSpan {t : ℕ} {A : Finset (Fin j)} {T : (Fin j → ι) → ℝ}
    (hU : ∀ h, RowsDep A (U h A)) (hT : InSpan U t A T) : CutRankLE A t T := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  refine ⟨fun r => U (r : ℕ) A, fun r => Q (r : ℕ), fun r => hU r, fun r => hQ r, fun w => ?_⟩
  rw [hTQ w, Finset.sum_range (fun h => U h A w * Q h w)]

/-- Padding a flattening decomposition with zero factors enlarges its rank bound. -/
theorem cutRankLE_mono {R R' : ℕ} (hR : R ≤ R') {A : Finset (Fin j)} {T : (Fin j → ι) → ℝ}
    (hT : CutRankLE A R T) : CutRankLE A R' T := by
  obtain ⟨u, v, hu, hv, hTuv⟩ := hT
  refine ⟨fun r w => if h : (r : ℕ) < R then u ⟨r, h⟩ w else 0,
    fun r w => if h : (r : ℕ) < R then v ⟨r, h⟩ w else 0, fun r w w' hw => ?_,
    fun r w w' hw => ?_, fun w => ?_⟩
  · by_cases h : (r : ℕ) < R
    · simp only [dif_pos h]; exact hu ⟨r, h⟩ w w' hw
    · simp only [dif_neg h]
  · by_cases h : (r : ℕ) < R
    · simp only [dif_pos h]; exact hv ⟨r, h⟩ w w' hw
    · simp only [dif_neg h]
  · -- the padded summand, as a function of the index in `ℕ`
    have hpad : ∀ r : Fin R', (if h : (r : ℕ) < R then u ⟨r, h⟩ w else 0) *
        (if h : (r : ℕ) < R then v ⟨r, h⟩ w else 0) =
        (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) r := by
      intro r
      by_cases h : (r : ℕ) < R <;> simp [h]
    calc T w = ∑ r : Fin R, u r w * v r w := hTuv w
      _ = ∑ r : Fin R, (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) (r : ℕ) :=
          Finset.sum_congr rfl (fun r _ => by simp [r.isLt])
      _ = ∑ i ∈ range R, (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) i :=
          Fin.sum_univ_eq_sum_range (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) R
      _ = ∑ i ∈ range R', (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) i :=
          Finset.sum_subset (Finset.range_mono hR) (fun i _ hi => by
            have : ¬ i < R := fun hlt => hi (mem_range.2 hlt)
            simp [this])
      _ = ∑ r : Fin R', (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) (r : ℕ) :=
          (Fin.sum_univ_eq_sum_range (fun i : ℕ => if h : i < R then u ⟨i, h⟩ w * v ⟨i, h⟩ w else 0) R').symm
      _ = ∑ r : Fin R', (if h : (r : ℕ) < R then u ⟨r, h⟩ w else 0) *
            (if h : (r : ℕ) < R then v ⟨r, h⟩ w else 0) :=
          Finset.sum_congr rfl (fun r _ => (hpad r).symm)

end GwExponent.Algebra

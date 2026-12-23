-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs

/-!
# Expanding a product of colour-class sums into transversals (package `FrCpExpand`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "Every monomial M of P is a colour transversal".

Statement. For any `g : ι → ℝ` and colours `lo ≤ hi`:
`∏_{c ∈ [lo,hi)} ∑_{col i = c} g i = ∑_{S : IsTransv col lo hi S} ∏_{i ∈ S} g i`
(sum over `univ.filter (IsTransv col lo hi)`, classical decidability).

Proof plan. Induction on `hi` (`Nat.le_induction` from `hi = lo`).
* `hi = lo`: `Ico lo lo = ∅`, product `1`; the only transversal is `∅` (`card = 0`), so the sum is `∏_∅ = 1`
  (`Finset.sum_eq_single ∅`; any `S` with `S.card = 0` is `∅`: `Finset.card_eq_zero`).
* `hi → hi + 1`: `Finset.prod_Ico_succ_top`, IH, `Finset.sum_mul_sum`, then a bijection
  (`Finset.sum_nbij'` or `Finset.sum_bij'`) between pairs `(S, i)` with `S` a transversal of `[lo,hi)` and
  `col i = hi`, and transversals `S'` of `[lo, hi+1)`: `(S, i) ↦ insert i S` (`i ∉ S` because `col i = hi ∉ Ico lo hi`;
  `card_insert_of_not_mem`, `image_insert`, `Ico_insert_right`/`Nat.Ico_succ_right_eq_insert_Ico`), inverse
  `S' ↦ (S'.filter (col · < hi), the unique i ∈ S' with col i = hi)`. For the inverse use that `col` is injective on
  a transversal (`Finset.card_image_iff` with `card S' = card (S'.image col)`), so `S'.filter (col · = hi)` is a
  singleton (`Finset.card_eq_one`); `prod_insert` matches the terms (`∏_{insert i S} g = g i * ∏_S g`).
  If convenient, write the sum over pairs as a sum over `S` of a sum over `i ∈ univ.filter (col · = hi)` and
  use `Finset.sum_sigma'`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A colour-`hi` letter is not in a transversal of `[lo, hi)`: the colours of a transversal are `Ico lo hi`. -/
private lemma notMem_of_transv {col : ι → ℕ} {lo hi : ℕ} {S : Finset ι} {i : ι}
    (hS : IsTransv col lo hi S) (hi_col : col i = hi) : i ∉ S := by
  intro hiS
  have hmem : col i ∈ S.image col := Finset.mem_image_of_mem col hiS
  rw [hS.2, Finset.mem_Ico] at hmem
  omega

omit [Fintype ι] in
/-- Adding a letter of colour `hi` to a transversal of `[lo, hi)` gives a transversal of `[lo, hi + 1)`. -/
private lemma isTransv_insert {col : ι → ℕ} {lo hi : ℕ} (hle : lo ≤ hi) {S : Finset ι} {i : ι}
    (hS : IsTransv col lo hi S) (hi_col : col i = hi) : IsTransv col lo (hi + 1) (insert i S) := by
  have hnot := notMem_of_transv hS hi_col
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot, hS.1]
    omega
  · rw [Finset.image_insert, hi_col, hS.2]
    ext c
    simp only [Finset.mem_insert, Finset.mem_Ico]
    constructor <;> intro h <;> omega

omit [Fintype ι] in
/-- A transversal of `[lo, hi + 1)` contains a letter of colour `hi`; removing it leaves a transversal of `[lo, hi)`. -/
private lemma exists_transv_erase {col : ι → ℕ} {lo hi : ℕ} (hle : lo ≤ hi) {S' : Finset ι}
    (hS' : IsTransv col lo (hi + 1) S') :
    ∃ i ∈ S', col i = hi ∧ IsTransv col lo hi (S'.erase i) := by
  have hhi : hi ∈ S'.image col := by
    rw [hS'.2, Finset.mem_Ico]
    omega
  obtain ⟨i, hiS, hci⟩ := Finset.mem_image.mp hhi
  have hinj : Set.InjOn col S' := by
    rw [← Finset.card_image_iff, hS'.2, Nat.card_Ico, hS'.1]
  refine ⟨i, hiS, hci, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hiS, hS'.1]
    omega
  · ext c
    rw [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_erase] at hj
      have hcol : col j ∈ S'.image col := Finset.mem_image_of_mem col hj.2
      rw [hS'.2, Finset.mem_Ico] at hcol
      have hne : col j ≠ hi := fun h => hj.1 (hinj hj.2 hiS (h.trans hci.symm))
      omega
    · intro hc
      have hcol : c ∈ S'.image col := by
        rw [hS'.2, Finset.mem_Ico]
        omega
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hcol
      refine ⟨j, Finset.mem_erase.mpr ⟨fun hji => ?_, hj⟩, rfl⟩
      rw [hji, hci] at hc
      omega

theorem cp_prod_sum_eq (col : ι → ℕ) (g : ι → ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∏ c ∈ Ico lo hi, ∑ i ∈ univ.filter (fun i => col i = c), g i =
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => IsTransv col lo hi S), ∏ i ∈ S, g i := by
  classical
  induction hi, h using Nat.le_induction with
  | base =>
    have hT : (univ : Finset (Finset ι)).filter (fun S => IsTransv col lo lo S) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        rw [Nat.sub_self, Finset.card_eq_zero] at h1
        exact h1
      · rintro rfl
        simp [IsTransv]
    rw [hT, Finset.sum_singleton, Finset.Ico_self, Finset.prod_empty, Finset.prod_empty]
  | succ hi hle ih =>
    rw [Finset.prod_Ico_succ_top hle, ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isTransv_insert hle hp.1 hp.2
    · intro p hp q hq heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hn1 : p.2 ∉ p.1 := notMem_of_transv hp.1 hp.2
      have hn2 : q.2 ∉ q.1 := notMem_of_transv hq.1 hq.2
      have hmem : p.2 ∈ insert q.2 q.1 := heq ▸ Finset.mem_insert_self _ _
      have hpq : p.2 = q.2 := by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd h (notMem_of_transv hq.1 hp.2)
      have h3 : p.1 = q.1 := by
        have e1 : (insert p.2 p.1).erase p.2 = (insert q.2 q.1).erase p.2 := by rw [heq]
        rw [Finset.erase_insert hn1] at e1
        rw [e1, hpq, Finset.erase_insert hn2]
      exact Prod.ext h3 hpq
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      obtain ⟨i, hiS, hci, hT⟩ := exists_transv_erase hle hS'
      refine ⟨(S'.erase i, i), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hT, hci⟩
      · exact Finset.insert_erase hiS
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.prod_insert (notMem_of_transv hp.1 hp.2), mul_comm]

end GwExponent.Algebra

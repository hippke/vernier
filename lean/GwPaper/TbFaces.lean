-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbFaces`: the 14 face normals of `truncOct` and the covering of the complement

Statements:
* `tb_sqN_unit`: `sqn (tbSqN p) = 1`; `tb_hexN_unit`: `sqn (tbHexN σ) = 1`;
* `tb_sqN_inner`: `⟨tbSqN (i, s), x⟩ = ± x i` (`+` for `s = true`);
* `tb_face_cover`: a point outside the open truncated octahedron lies in one of the closed half-spaces
  `⟨tbSqN p, x⟩ ≥ 1` (square faces) or `⟨tbHexN σ, x⟩ ≥ √3/2` (hexagonal faces).

Proof plan.
1. `tb_sqN_unit`: `obtain ⟨i, s⟩ := p; fin_cases i <;> cases s <;> simp [sqn, tbSqN]`.
2. `tb_hexN_unit`: `simp [sqn, tbHexN, Fin.sum_univ_three, div_pow, Real.sq_sqrt]`; each term is `1/3`
   (`(if σ i then 1 else -1) ^ 2 = 1`: `split_ifs <;> norm_num`); `norm_num`.
3. `tb_sqN_inner`: `fin_cases i <;> cases s <;> simp [tbSqN]`.
4. `tb_face_cover`: unfold `truncOctOpen`, `push_neg` (`simp only [Set.mem_setOf_eq, not_and_or, not_forall,
   not_lt]`): either `1 ≤ |x i|` for some `i`, or `3/2 ≤ |x0 + x1 + x2|`, `|x0 + x1 - x2|`, `|x0 - x1 + x2|` or
   `|x0 - x1 - x2|`. With `le_abs'`/`le_abs` (`a ≤ |b| ↔ a ≤ b ∨ a ≤ -b`):
   * `1 ≤ x i` → `p = (i, true)`; `1 ≤ -x i` → `p = (i, false)` (use 3);
   * `3/2 ≤ s₀x₀ + s₁x₁ + s₂x₂` → `σ = (s₀, s₁, s₂)` with `true ↦ +1` (e.g. `σ = ![true, true, false]` for
     `x0 + x1 - x2`, and the negated pattern `![false, false, true]` for `3/2 ≤ -(x0 + x1 - x2)`); then
     `⟨tbHexN σ, x⟩ = (s·x)/√3 ≥ (3/2)/√3 = √3/2` (`Fin.sum_univ_three`, `Matrix.cons_val_*`, `← add_div`,
     `div_le_div_of_nonneg_right`, and `3/2/√3 = √3/2` from `Real.mul_self_sqrt (3 ≥ 0)`/`Real.sq_sqrt`,
     `field_simp`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_sqN_unit (p : Fin 3 × Bool) : sqn (tbSqN p) = 1 := by
  obtain ⟨i, s⟩ := p
  fin_cases i <;> cases s <;> simp [sqn, tbSqN]

theorem tb_hexN_unit (σ : Fin 3 → Bool) : sqn (tbHexN σ) = 1 := by
  have h : ∀ i, (tbHexN σ i) ^ 2 = 1 / 3 := by
    intro i
    unfold tbHexN
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    split_ifs <;> norm_num
  unfold sqn
  simp only [h, Fin.sum_univ_three]
  norm_num

theorem tb_sqN_inner (i : Fin 3) (s : Bool) (x : Fin 3 → ℝ) :
    ∑ j, tbSqN (i, s) j * x j = if s then x i else -x i := by
  fin_cases i <;> cases s <;> simp [tbSqN]

/-- Inner product of the hexagonal normal with `x`, written out. -/
private lemma tb_hex_inner (σ : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    ∑ j, tbHexN σ j * x j =
      ((if σ 0 then 1 else -1) * x 0 + (if σ 1 then 1 else -1) * x 1 +
        (if σ 2 then 1 else -1) * x 2) / Real.sqrt 3 := by
  simp only [tbHexN, Fin.sum_univ_three]
  ring

/-- `3/2 ≤ E` gives `√3/2 ≤ E/√3`. -/
private lemma tb_hex_bound (E : ℝ) (hE : 3 / 2 ≤ E) : Real.sqrt 3 / 2 ≤ E / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [le_div_iff₀ h3]
  nlinarith

theorem tb_face_cover (x : Fin 3 → ℝ) (hx : x ∉ truncOctOpen) :
    (∃ p : Fin 3 × Bool, x ∈ tbHalf (tbSqN p) 1) ∨
      ∃ σ : Fin 3 → Bool, x ∈ tbHalf (tbHexN σ) (Real.sqrt 3 / 2) := by
  have key : ∀ b0 b1 b2 : Bool,
      3 / 2 ≤ (if b0 then 1 else -1) * x 0 + (if b1 then 1 else -1) * x 1 +
        (if b2 then 1 else -1) * x 2 →
      ∃ σ : Fin 3 → Bool, x ∈ tbHalf (tbHexN σ) (Real.sqrt 3 / 2) := by
    intro b0 b1 b2 h
    refine ⟨![b0, b1, b2], ?_⟩
    show Real.sqrt 3 / 2 ≤ ∑ j, tbHexN _ j * x j
    rw [tb_hex_inner]
    exact tb_hex_bound _ h
  unfold truncOctOpen at hx
  simp only [Set.mem_setOf_eq, not_and_or, not_forall, not_lt] at hx
  rcases hx with ⟨i, hi⟩ | h | h | h | h
  · left
    rcases le_abs.mp hi with h' | h'
    · refine ⟨(i, true), ?_⟩
      show 1 ≤ ∑ j, tbSqN (i, true) j * x j
      rw [tb_sqN_inner]
      simpa using h'
    · refine ⟨(i, false), ?_⟩
      show 1 ≤ ∑ j, tbSqN (i, false) j * x j
      rw [tb_sqN_inner]
      simpa using h'
  · right
    rcases le_abs.mp h with h' | h'
    · exact key true true true (by norm_num; linarith)
    · exact key false false false (by norm_num; linarith)
  · right
    rcases le_abs.mp h with h' | h'
    · exact key true true false (by norm_num; linarith)
    · exact key false false true (by norm_num; linarith)
  · right
    rcases le_abs.mp h with h' | h'
    · exact key true false true (by norm_num; linarith)
    · exact key false true false (by norm_num; linarith)
  · right
    rcases le_abs.mp h with h' | h'
    · exact key true false false (by norm_num; linarith)
    · exact key false true true (by norm_num; linarith)

end GwPaper.Ct

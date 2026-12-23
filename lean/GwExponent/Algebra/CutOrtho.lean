-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Orthonormalisation of the factors of a finite-rank decomposition (package `CutOrtho`)

Every family `u : Fin R → α → ℝ` of vectors supported on `P` lies in the span of an orthonormal-or-zero
family `e : Fin R → α → ℝ` (pairwise orthogonal, each `e k` a unit vector or `0`) supported on `P`.
This replaces the SVD in LOWER.md Lemma 3.1 (only the orthonormal factors on one side are needed).

Proof plan (two routes; route (a) is elementary and recommended).
(a) Induction on `R` (explicit Gram-Schmidt). `R = 0`: take the empty family. Step `R → R + 1`: apply the
    induction hypothesis to `u ∘ Fin.castSucc`, get `e`. Put `r := u (Fin.last R) - ∑ k, ⟪e k, u_last⟫ • e k`
    (`⟪x, y⟫ := ∑ a, x a * y a`). Then `⟪e l, r⟫ = 0` for all `l` (if `e l = 0` trivial, else
    `⟪e l, e l⟫ = 1` and orthogonality). New vector `e_last := r / √⟪r, r⟫` if `⟪r, r⟫ ≠ 0`, else `0`.
    Assemble with `Fin.lastCases` / `Fin.snoc`. Support: `r` and `e_last` are linear combinations of vectors
    supported on `P`. Span: `u_last = ∑ k ⟪e k, u_last⟫ e k + √⟪r,r⟫ e_last`; for the old `u` reuse the old
    coefficients with `0` on the new vector. If `⟪r,r⟫ = 0` then `r = 0` (`Finset.sum_eq_zero_iff_of_nonneg`,
    `sq_nonneg`, `pow_eq_zero_iff`).
(b) Mathlib: transport to `EuclideanSpace ℝ α` (`WithLp.equiv`), use `gramSchmidtNormed ℝ u`,
    `gramSchmidt_orthogonal`, `gramSchmidtNormed_unit_length'` (unit length when nonzero), `span_gramSchmidt`
    and `gramSchmidt_mem_span`; supports via `Submodule.span_induction`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- One Gram-Schmidt step: the residual `r = w - ∑ₖ ⟪e k, w⟫ e k` is orthogonal to the orthonormal-or-zero
family `e`; its normalisation `f = (√⟪r, r⟫)⁻¹ • r` is again orthogonal to `e` (or `0`), supported on `P`,
and `w` is a combination of `e` and `f`. -/
private lemma exists_unit_residual {α : Type*} [Fintype α] (P : α → Prop) {R : ℕ}
    (e : Fin R → α → ℝ) (he : ∀ k l, k ≠ l → ∑ a, e k a * e l a = 0)
    (hn : ∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0) (hs : ∀ k a, ¬ P a → e k a = 0)
    (w : α → ℝ) (hw : ∀ a, ¬ P a → w a = 0) :
    ∃ f : α → ℝ, (∑ a, f a ^ 2 = 1 ∨ f = 0) ∧ (∀ l, ∑ a, e l a * f a = 0) ∧
      (∀ a, ¬ P a → f a = 0) ∧
      ∃ c : ℝ, ∀ a, w a = ∑ k, (∑ b, e k b * w b) * e k a + c * f a := by
  obtain ⟨r, hr⟩ : ∃ r : α → ℝ, ∀ a, r a = w a - ∑ k, (∑ b, e k b * w b) * e k a :=
    ⟨_, fun a => rfl⟩
  -- the residual is orthogonal to every `e l`
  have hres : ∀ l, ∑ a, e l a * r a = 0 := by
    intro l
    have expand : ∑ a, e l a * r a
        = ∑ a, e l a * w a - ∑ k, (∑ b, e k b * w b) * ∑ a, e k a * e l a := by
      simp only [hr, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    have hsum : ∑ k, (∑ b, e k b * w b) * ∑ a, e k a * e l a
        = (∑ b, e l b * w b) * ∑ a, e l a ^ 2 := by
      rw [Finset.sum_eq_single l]
      · simp only [pow_two]
      · intro k _ hk
        rw [he k l hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l) h
    rw [expand, hsum]
    rcases hn l with h | h
    · rw [h]; ring
    · have h0 : ∑ b, e l b * w b = 0 := by simp [h]
      rw [h0]; ring
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = ∑ a, r a ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn_def]; exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  -- if `n = 0` then the residual vanishes
  have hr0 : n = 0 → ∀ a, r a = 0 := by
    intro h0 a
    have hsum0 : ∑ b, r b ^ 2 = 0 := by rw [← hn_def, h0]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (r b)).mp hsum0 a
      (Finset.mem_univ a)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  obtain ⟨f, hf⟩ : ∃ f : α → ℝ, ∀ a, f a = (Real.sqrt n)⁻¹ * r a := ⟨_, fun a => rfl⟩
  have hr_eq : ∀ a, r a = Real.sqrt n * f a := by
    intro a
    rw [hf a]
    by_cases h0 : n = 0
    · rw [hr0 h0 a, h0, Real.sqrt_zero]; ring
    · have hne : Real.sqrt n ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hn0 (Ne.symm h0))
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  refine ⟨f, ?_, ?_, ?_, Real.sqrt n, ?_⟩
  · -- normalisation (or zero)
    by_cases h0 : n = 0
    · right
      funext a
      rw [hf a, hr0 h0 a, mul_zero]
      rfl
    · left
      have hsq2 : ∑ a, f a ^ 2 = (Real.sqrt n)⁻¹ ^ 2 * ∑ a, r a ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hf a]; ring
      rw [hsq2, ← hn_def, inv_pow, hsq, inv_mul_cancel₀ h0]
  · -- orthogonality to the old family
    intro l
    have : ∑ a, e l a * f a = (Real.sqrt n)⁻¹ * ∑ a, e l a * r a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hf a]; ring
    rw [this, hres l, mul_zero]
  · -- support
    intro a ha
    have hra : r a = 0 := by
      have he0 : ∀ k, e k a = 0 := fun k => hs k a ha
      rw [hr a, hw a ha]
      simp [he0]
    rw [hf a, hra, mul_zero]
  · -- span
    intro a
    linarith [hr a, hr_eq a]

theorem exists_orth_factor {α : Type*} [Fintype α] (P : α → Prop) {R : ℕ} (u : Fin R → α → ℝ)
    (hu : ∀ r a, ¬ P a → u r a = 0) :
    ∃ e : Fin R → α → ℝ,
      (∀ k l, k ≠ l → ∑ a, e k a * e l a = 0) ∧
      (∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0) ∧
      (∀ k a, ¬ P a → e k a = 0) ∧
      ∀ r, ∃ cf : Fin R → ℝ, ∀ a, u r a = ∑ k, cf k * e k a := by
  induction R with
  | zero =>
    exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0⟩
  | succ R ih =>
    obtain ⟨e, he, hn, hs, hspan⟩ := ih (fun k => u k.castSucc) (fun r a ha => hu r.castSucc a ha)
    obtain ⟨f, hfn, hfo, hfs, c, hc⟩ :=
      exists_unit_residual P e he hn hs (u (Fin.last R)) (hu (Fin.last R))
    refine ⟨Fin.snoc (α := fun _ => α → ℝ) e f, ?_, ?_, ?_, ?_⟩
    · -- orthogonality
      intro k l hkl
      induction k using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => exact (hkl rfl).elim
        | cast l =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← hfo l]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      | cast k =>
        induction l using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact hfo k
        | cast l =>
          simp only [Fin.snoc_castSucc]
          exact he k l fun h => hkl (congrArg Fin.castSucc h)
    · -- normalisation
      intro k
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hfn
      | cast k => simp only [Fin.snoc_castSucc]; exact hn k
    · -- support
      intro k a ha
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hfs a ha
      | cast k => simp only [Fin.snoc_castSucc]; exact hs k a ha
    · -- span
      intro r
      induction r using Fin.lastCases with
      | last =>
        refine ⟨Fin.snoc (α := fun _ => ℝ) (fun k => ∑ b, e k b * u (Fin.last R) b) c,
          fun a => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hc a
      | cast j =>
        obtain ⟨cf0, hcf0⟩ := hspan j
        refine ⟨Fin.snoc (α := fun _ => ℝ) cf0 0, fun a => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        exact hcf0 a

end GwExponent.Algebra

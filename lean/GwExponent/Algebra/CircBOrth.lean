-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CutOrtho
import GwExponent.Algebra.CutParseval

/-!
# Orthonormal splitting of a low-rank matrix with supports (package `CircBOrth`)

If `M S S' = ∑_{r < R} a_r(S) b_r(S')` with `a_r` supported on `P` and `b_r` on `Q`, then
`M S S' = ∑_{k < R} e_k(S) g_k(S')` with `e_k` orthonormal or zero (so `‖e_k‖ ≤ 1`), supported on `P`, `g_k` supported
on `Q`, and `∑_k ‖g_k‖² = ‖M‖_F²`. Hence `∑_k ‖e_k‖ ‖g_k‖ ≤ √R ‖M‖_F` (Cauchy-Schwarz, in CircBTransfer).
This replaces the SVD of CANCEL Thm B's proof ("`B_κ = ∑_i s_i φ_i ⊗ ψ_i` … `∑ s_i ≤ √R_D ‖B_κ‖_HS`"),
exactly as `CutOrtho` replaced it in Lemma 3.1.
Source: CANCEL.md sect. 3, Thm B proof, line 2.

Proof plan.
1. `exists_orth_factor P a ha` (CutOrtho): `e` orthogonal, `∑ e_k² = 1 ∨ e_k = 0`, supported on `P`,
   `a r = ∑_k cf_{r,k} e_k`.
2. `g k S' := ∑_S e k S * M S S'`. Columns of `M` lie in the span of `e`: `M S S' = ∑_k (∑_r cf_{r,k} b r S') e k S`
   (`hM`, `Finset.sum_comm`, `Finset.mul_sum`). `parseval_cols` (CutParseval) gives the reconstruction
   `M S S' = ∑_k e k S * g k S'` and `∑_k ∑_{S'} g k S'² = ∑_S ∑_{S'} M S S'²`.
3. `‖e_k‖² ≤ 1`: from `= 1 ∨ e_k = 0` (`simp`).
4. Support of `g k`: `g k S' = ∑_r (∑_S e k S a r S) b r S'` (`hM`, sum exchange) and `hb`.
-/

open Finset

namespace GwExponent.Algebra

theorem orth_split {β : Type*} [Fintype β] {R : ℕ} (P Q : β → Prop) (M : β → β → ℝ)
    (a b : Fin R → β → ℝ) (ha : ∀ r S, ¬ P S → a r S = 0) (hb : ∀ r S, ¬ Q S → b r S = 0)
    (hM : ∀ S S', M S S' = ∑ r, a r S * b r S') :
    ∃ e g : Fin R → β → ℝ,
      (∀ k, ∑ S, e k S ^ 2 ≤ 1) ∧ (∀ k S, ¬ P S → e k S = 0) ∧ (∀ k S, ¬ Q S → g k S = 0) ∧
        (∀ S S', M S S' = ∑ k, e k S * g k S') ∧ ∑ k, ∑ S, g k S ^ 2 = ∑ S, ∑ S', M S S' ^ 2 := by
  -- orthonormal-or-zero factors `e` spanning the left factors `a r`
  obtain ⟨e, horth, hnorm, hsupp, hspan⟩ := exists_orth_factor P a ha
  choose cf hcf using hspan
  -- every column of `M` lies in the span of `e`
  have hcol : ∀ S', ∃ c : Fin R → ℝ, ∀ S, M S S' = ∑ k, c k * e k S := by
    intro S'
    refine ⟨fun k => ∑ r, cf r k * b r S', fun S => ?_⟩
    rw [hM S S']
    calc ∑ r, a r S * b r S' = ∑ r, (∑ k, cf r k * e k S) * b r S' :=
          Finset.sum_congr rfl fun r _ => by rw [hcf r S]
      _ = ∑ k, (∑ r, cf r k * b r S') * e k S := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨hrec, hpars⟩ := parseval_cols e horth hnorm M hcol
  refine ⟨e, fun k S' => ∑ S, e k S * M S S', ?_, ?_, ?_, hrec, hpars⟩
  · -- norm bound from "unit or zero"
    intro k
    rcases hnorm k with h | h
    · exact h.le
    · simp [h]
  · -- support of `e`
    intro k S hS
    exact hsupp k S hS
  · -- support of `g`: `g k S' = ∑ r (∑ S e k S a r S) b r S'`
    intro k S' hS'
    calc ∑ S, e k S * M S S' = ∑ S, ∑ r, (e k S * a r S) * b r S' :=
          Finset.sum_congr rfl fun S _ => by
            rw [hM S S', Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r, (∑ S, e k S * a r S) * b r S' := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hb r S' hS', mul_zero]

end GwExponent.Algebra

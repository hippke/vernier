-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdSqSum

/-!
# Cjd: Lemma C2 (Schur test for matching-supported polynomials), general masked form

Statement (`cjd_schur`): for any choice `a σ ⊆ graph σ` of the "A-part" of every permutation graph (a fixed
letter cut `a σ = graph σ ∩ A`, or any rule-dependent mask), coefficients `|c σ| ≤ 1`, and `u, v`:
`(∑_{σ : |a σ| = k} c σ · u(a σ) · v(graph σ \ a σ))^2 ≤ k! (j-k)! · ‖u‖² · ‖v‖²`.
This is `σ_max² ≤ k!(j-k)!` for the flattening block of degree `(k, j-k)` (CONJD Lemma C2; `k!(j-k)! = j!/binom(j,k)`).

Proof plan (about 70 lines).
* `s := univ.filter (|a σ| = k)`. `|∑ c u v| ≤ ∑ |u(a σ)| |v(b σ)|` (`abs_sum_le_sum_abs`, `abs_mul`, `hc`).
* Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq s (|u ∘ a|) (|v ∘ b|)`: `(∑ |u||v|)^2 ≤ (∑ u(aσ)^2)(∑ v(bσ)^2)`
  (`sq_abs`). Square of the absolute bound: `sq_le_sq'` / `pow_le_pow_left`.
* `∑_s u(a σ)^2 ≤ (j-k)! ‖u‖²`: `cjd_sq_sum_le a ha k u`.
* `b σ := graph σ \ a σ ⊆ graph σ`; on `s`, `|b σ| = j - k` (`card_sdiff`, `dbarGraph_card`), so `s` equals
  `univ.filter (|b σ| = j - k)` when `k ≤ j` (if `k > j`, `s = ∅` since `|a σ| ≤ j`: both sides `0 ≤ …`).
  `cjd_sq_sum_le b _ (j - k) v` with `j - (j - k) = k` (`Nat.sub_sub_self`).
* Multiply (`mul_le_mul`, nonnegativity by `sum_nonneg`, `sq_nonneg`), `ring_nf`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_schur (a : Equiv.Perm (Fin j) → Finset (DLet j)) (ha : ∀ σ, a σ ⊆ dbarGraph σ)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| ≤ 1) (k : ℕ) (u v : Finset (DLet j) → ℝ) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
        c σ * u (a σ) * v (dbarGraph σ \ a σ)) ^ 2
      ≤ ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ)
          * (∑ α : Finset (DLet j), u α ^ 2) * (∑ β : Finset (DLet j), v β ^ 2) := by
  have hbsub : ∀ σ : Equiv.Perm (Fin j), dbarGraph σ \ a σ ⊆ dbarGraph σ := fun σ => sdiff_subset
  rcases le_or_gt k j with hkj | hkj
  · -- Main case `k ≤ j`: the B-parts have size `j - k`, so the B-side is a row sum of size `j - k`.
    have hcardb : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
        (dbarGraph σ \ a σ).card = j - k := by
      intro σ hσ
      rw [mem_filter] at hσ
      rw [card_sdiff_of_subset (ha σ), dbarGraph_card, hσ.2]
    have hsub : univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k) ⊆
        univ.filter (fun σ : Equiv.Perm (Fin j) => (dbarGraph σ \ a σ).card = j - k) := by
      intro σ hσ
      exact mem_filter.2 ⟨mem_univ _, hcardb σ hσ⟩
    -- B-side: row sum over the B-parts, bounded by `k! ‖v‖²`.
    have hV1 : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
        v (dbarGraph σ \ a σ) ^ 2 ≤
        ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (dbarGraph σ \ a σ).card = j - k),
          v (dbarGraph σ \ a σ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have hV2 := cjd_sq_sum_le (fun σ => dbarGraph σ \ a σ) hbsub (j - k) v
    simp only [Nat.sub_sub_self hkj] at hV2
    have hV := hV1.trans hV2
    -- A-side: row sum over the A-parts, bounded by `(j-k)! ‖u‖²`.
    have hU := cjd_sq_sum_le a ha k u
    -- Cauchy-Schwarz on the summands.
    have hSchur : (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
        c σ * u (a σ) * v (dbarGraph σ \ a σ)) ^ 2 ≤
        (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k), u (a σ) ^ 2) *
        (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
          v (dbarGraph σ \ a σ) ^ 2) := by
      have h1 : |∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
          c σ * u (a σ) * v (dbarGraph σ \ a σ)| ≤
          ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
            |u (a σ)| * |v (dbarGraph σ \ a σ)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hc σ)
      have h2 := sum_mul_sq_le_sq_mul_sq (univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k))
        (fun σ => |u (a σ)|) (fun σ => |v (dbarGraph σ \ a σ)|)
      simp only [sq_abs] at h2
      calc _ = |∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
            c σ * u (a σ) * v (dbarGraph σ \ a σ)| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
            |u (a σ)| * |v (dbarGraph σ \ a σ)|) ^ 2 := by gcongr
        _ ≤ _ := h2
    calc _ ≤ (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k), u (a σ) ^ 2) *
          (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
            v (dbarGraph σ \ a σ) ^ 2) := hSchur
      _ ≤ ((Nat.factorial (j - k) : ℝ) * ∑ α : Finset (DLet j), u α ^ 2) *
          ((Nat.factorial k : ℝ) * ∑ β : Finset (DLet j), v β ^ 2) :=
        mul_le_mul hU hV (sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by push_cast; ring
  · -- Degenerate case `j < k`: no permutation has `|a σ| = k`, so the left side is `0`.
    have hzero : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = k),
        c σ * u (a σ) * v (dbarGraph σ \ a σ) = 0 := by
      apply Finset.sum_eq_zero
      intro σ hσ
      rw [mem_filter] at hσ
      have hle := card_le_card (ha σ)
      rw [dbarGraph_card, hσ.2] at hle
      exact absurd hle (by omega)
    rw [hzero]
    calc (0 : ℝ) ^ 2 = 0 := by norm_num
      _ ≤ _ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
          (sum_nonneg fun _ _ => sq_nonneg _)

end GwExponent.Algebra

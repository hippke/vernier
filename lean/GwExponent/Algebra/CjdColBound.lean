-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdUnfold
import GwExponent.Algebra.CjdSchur

/-!
# Cjd: operator-norm bound for the extractions of a matching-supported polynomial (CONJD Lemma C2 for `X_k`)

Statement (`cjd_col_bound`): with `hsub`, `|c σ| ≤ 1`, `k ≤ j`, every `u` satisfies
`∑_{D : |D| = j-k} (u ⬝ᵥ cjdExt D P)^2 ≤ k! (j-k)! · (u ⬝ᵥ u)`, `P = cjdPoly c`.
(`‖X_k^T u‖² ≤ ‖X_k‖_op² ‖u‖²` with CONJD's `‖X_k‖_op² ≤ k!(j-k)!`.)

Proof plan (about 80 lines).
* `v D := if D.card = j - k then u ⬝ᵥ cjdExt D P else 0`; `S := ∑_{D filter} (u ⬝ᵥ cjdExt D P)^2 = ∑_D v D ^ 2`
  (`Finset.sum_filter`, `ite_pow`).
* `S = ∑_{D filter} v D · (u ⬝ᵥ cjdExt D P) = ∑_{D filter} ∑_α [cond] (u α · v D) · P(α ∪ D)`
  (unfold `dotProduct`, `cjdExt`, `Finset.mul_sum`, `mul_ite`; `v D = u ⬝ᵥ …` on the filter)
  `= ∑_{σ : |cr| = k} c σ · (u (cr) · v (graph σ \ cr))` (`cjd_unfold … (fun α D => u α * v D)`).
* `cjd_schur (fun σ => cjdCr nx κ (dbarGraph σ)) hsub c hc k u v` (reassociate `mul_assoc`):
  `S^2 ≤ K · (u ⬝ᵥ u) · S` with `K = k!(j-k)!` (`∑ v^2 = S`, `u ⬝ᵥ u = ∑ u α ^ 2` by `dotProduct`, `sq`).
* `S ≥ 0`; if `S = 0` done (`mul_nonneg`), else divide (`le_of_mul_le_mul_right`, `pow_two`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- Sum of squares over the sets of size `m` equals the sum of squares of the zero-extension of `f`. -/
private lemma cjd_sum_filter_sq (f : Finset (DLet j) → ℝ) (m : ℕ) :
    ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = m), f D ^ 2
      = ∑ D : Finset (DLet j), (if D.card = m then f D else 0) ^ 2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> simp

/-- Final Schur step: `S = Q` and `Q² ≤ K·T·S` with `S ≥ 0` give `S ≤ K·T`. -/
private lemma cjd_schur_final (S Q K T : ℝ) (hS0 : 0 ≤ S) (hK : 0 ≤ K) (hT0 : 0 ≤ T)
    (hSQ : S = Q) (h : Q ^ 2 ≤ K * T * S) : S ≤ K * T := by
  subst hSQ
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hK hT0
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [h]

theorem cjd_col_bound (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ)
    (hsub : ∀ σ : Equiv.Perm (Fin j), cjdCr nx κ (dbarGraph σ) ⊆ dbarGraph σ)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| ≤ 1) (k : ℕ) (hk : k ≤ j)
    (u : Finset (DLet j) → ℝ) :
    ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2
      ≤ ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) * (u ⬝ᵥ u) := by
  classical
  -- `v` is the zero-extension to the rests of size `j - k` of the pairings `u ⬝ᵥ cjdExt D P`
  obtain ⟨v, hv⟩ : ∃ v : Finset (DLet j) → ℝ, ∀ D, v D =
      if D.card = j - k then u ⬝ᵥ cjdExt nx κ D (cjdPoly c) else 0 := ⟨_, fun D => rfl⟩
  have hU := cjd_unfold nx κ hsub c k hk (fun α D => u α * v D)
  have hT := cjd_schur (fun σ => cjdCr nx κ (dbarGraph σ)) hsub c hc k u v
  -- (1) the squared sum equals the left side of `cjd_unfold`
  have hS1 : ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2
      = ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k), ∑ α : Finset (DLet j),
        (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
          then (u α * v D) * cjdPoly c (α ∪ D) else 0) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    have hvD : v D = u ⬝ᵥ cjdExt nx κ D (cjdPoly c) := by
      simp only [hv, (mem_filter.mp hD).2, ↓reduceIte]
    have hterm : ∀ α : Finset (DLet j),
        (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
          then (u α * v D) * cjdPoly c (α ∪ D) else 0)
        = v D * (u α * cjdExt nx κ D (cjdPoly c) α) := by
      intro α
      simp only [cjdExt]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun α _ => hterm α, ← Finset.mul_sum, hvD, sq]
    rfl
  -- (2) the right side of `cjd_unfold` is the Schur sum `Q` (with `c σ * u * v` regrouped)
  have hQ : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
        c σ * u (cjdCr nx κ (dbarGraph σ)) * v (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))
      = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
        c σ * (u (cjdCr nx κ (dbarGraph σ)) * v (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))) :=
    Finset.sum_congr rfl fun σ _ => mul_assoc _ _ _
  -- (3) the squared sum `S` equals `Q`
  have hSQ : ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2
      = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
        c σ * (u (cjdCr nx κ (dbarGraph σ)) * v (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))) := by
    rw [hS1, hU]
  -- (4) the sum of squares of `v` is `S`
  have hV : ∑ D : Finset (DLet j), v D ^ 2
      = ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [hv]
    split_ifs <;> simp
  have hTu : u ⬝ᵥ u = ∑ α : Finset (DLet j), u α ^ 2 := by
    simp only [dotProduct, sq]
  -- (5) Schur test, with `S = Q` and `∑ v² = S`
  have h : (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
        c σ * (u (cjdCr nx κ (dbarGraph σ)) * v (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)))) ^ 2
      ≤ ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) * (u ⬝ᵥ u)
          * ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
            (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2 := by
    rw [← hQ, ← hV, hTu]
    exact hT
  exact cjd_schur_final _ _ _ _ (sum_nonneg fun D _ => sq_nonneg _) (by positivity)
    (by rw [hTu]; exact sum_nonneg fun α _ => sq_nonneg _) hSQ h

end GwExponent.Algebra

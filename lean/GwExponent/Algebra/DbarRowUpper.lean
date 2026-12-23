-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarSupp
import GwExponent.Algebra.DbarSignFac
import GwExponent.Algebra.DbarRank1

/-!
# Dbar: upper bound for the row-aligned flattening (generalised Laplace expansion)

Statement (`dbar_rows_rank_le`): for the split "rows `R` against the other rows", the flattening rank of `det_j`
is at most the number of weights `|dbarBlocks (dbarRows R)|` (which is `binom(j, |R|)`, `DbarRowCount`).

Proof plan (about 150 lines).
* For `β ∈ dbarBlocks (rows R)` let `M β S T = if dbarBlock S = β then dbarFlat (rows R) S T else 0`.
  `dbarFlat (rows R) = ∑_{β ∈ dbarBlocks (rows R)} M β` (`Matrix.ext`, `Matrix.sum_apply`,
  `Finset.sum_ite_eq'`; if the entry is nonzero, `dbarFlat_ne_zero` gives `σ` with `S = graph σ ∩ rows R`,
  so `dbarBlock S ∈ dbarBlocks (rows R)`; if zero, both sides are zero).
* Each `M β` is an outer product: choose `σ0` with weight `β` (`mem_image`), `S0 = graph σ0 ∩ rows R`,
  `T0 = graph σ0 \ rows R`, `e = dbarFlat _ S0 T0 = sign σ0` (`dbarFlat_graph`, `e * e = 1`).
  Put `u S = if dbarBlock S = β then dbarFlat _ S T0 else 0`, `v T = e * dbarFlat _ S0 T`.
  Claim `M β = vecMulVec u v`, i.e. `M β S T = u S * e * dbarFlat _ S0 T`. Cases:
  (i) `M β S T ≠ 0`: `dbarFlat_ne_zero` gives `σ`; `dbar_rows_mix σ σ0` gives `ρ, ρ'` with
  `graph ρ ∩ rows = S`, `graph ρ \ rows = T0` and `graph ρ' ∩ rows = S0`, `graph ρ' \ rows = T`; so
  `u S = sign ρ`, `dbarFlat S0 T = sign ρ'` (`dbarFlat_graph`), and `sign σ = sign ρ · sign ρ' · sign σ0`
  from the sign identity.
  (ii) `M β S T = 0` but the right side `≠ 0`: then `S = graph ρ ∩ rows`, `T0 = graph ρ \ rows`, `S0 = graph ρ' ∩ rows`,
  `T = graph ρ' \ rows` with weights `β`; `dbar_rows_mix ρ ρ'` produces a permutation with graph `S ∪ T`,
  so the entry is `± 1 ≠ 0`, contradiction.
* `dbar_rank_sum_le`, `dbar_rank_vecMulVec_le`, `Finset.sum_le_card_nsmul` / `Finset.sum_le_sum` with `≤ 1`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- The sign of a permutation, as a rational number. -/
private abbrev psgn (σ : Equiv.Perm (Fin j)) : ℚ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- Squares of permutation signs are `1`. -/
private theorem psgn_mul_self (σ : Equiv.Perm (Fin j)) : psgn σ * psgn σ = 1 := by
  have h : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold psgn
  exact_mod_cast h

/-- Entries of `dbarFlat A` with `S ⊆ A` and `T ⊆ Aᶜ` are the coefficients of `S ∪ T`. -/
private theorem dbarFlat_eq_detCoef' (A S T : Finset (DLet j)) (hS : S ⊆ A) (hT : T ⊆ univ \ A) :
    dbarFlat A S T = ((detCoef (S ∪ T) : ℤ) : ℚ) := by
  unfold dbarFlat
  rw [if_pos ⟨hS, hT⟩]

/-- Pure algebra: if `x y = z w` and `y * y = 1`, then `x = z y w`. -/
private theorem sign_alg (x y z w : ℚ) (h1 : x * y = z * w) (h2 : y * y = 1) :
    x = z * y * w := by
  linear_combination (-x) * h2 + y * h1

/-- Off-diagonal entry identity: the entry at `(graph σ ∩ A, graph σ \ A)` equals the product of the
three entries through the reference permutation `σ0` of the same weight. The mixing lemma
`dbar_rows_mix` identifies each entry with the sign of a permutation. -/
private theorem dbar_entry_fwd (R : Finset (Fin j)) (σ σ0 : Equiv.Perm (Fin j))
    (hw : dbarBlock (dbarGraph σ ∩ dbarRows R) = dbarBlock (dbarGraph σ0 ∩ dbarRows R)) :
    dbarFlat (dbarRows R) (dbarGraph σ ∩ dbarRows R) (dbarGraph σ \ dbarRows R) =
      dbarFlat (dbarRows R) (dbarGraph σ ∩ dbarRows R) (dbarGraph σ0 \ dbarRows R) *
        dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) (dbarGraph σ0 \ dbarRows R) *
        dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) (dbarGraph σ \ dbarRows R) := by
  obtain ⟨ρ1, ρ2, h1, h2, hsign⟩ := dbar_rows_mix R σ σ0 hw
  have hq : psgn σ * psgn σ0 = psgn ρ1 * psgn ρ2 := by
    unfold psgn
    exact_mod_cast hsign
  have hA : dbarGraph σ ∩ dbarRows R ⊆ dbarRows R := inter_subset_right
  have hA0 : dbarGraph σ0 ∩ dbarRows R ⊆ dbarRows R := inter_subset_right
  have hB : dbarGraph σ0 \ dbarRows R ⊆ univ \ dbarRows R :=
    fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
  have hC : dbarGraph σ \ dbarRows R ⊆ univ \ dbarRows R :=
    fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
  rw [dbarFlat_graph, dbarFlat_graph, dbarFlat_eq_detCoef' _ _ _ hA hB,
    dbarFlat_eq_detCoef' _ _ _ hA0 hC, ← h1, ← h2, detCoef_graph, detCoef_graph]
  exact sign_alg _ _ _ _ hq (psgn_mul_self σ0)

/-- Entry formula for one weight block: if `S` has the weight of `graph σ0 ∩ A`, then
`(S, T)` is the product `(S, T0) · (S0, T0) · (S0, T)` where `S0 = graph σ0 ∩ A`, `T0 = graph σ0 \ A`. -/
private theorem dbar_entry_formula (R : Finset (Fin j)) (σ0 : Equiv.Perm (Fin j))
    (S T : Finset (DLet j)) (hS : dbarBlock S = dbarBlock (dbarGraph σ0 ∩ dbarRows R)) :
    dbarFlat (dbarRows R) S T =
      dbarFlat (dbarRows R) S (dbarGraph σ0 \ dbarRows R) *
        dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) (dbarGraph σ0 \ dbarRows R) *
        dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) T := by
  by_cases hT : dbarFlat (dbarRows R) S T = 0
  · rw [hT]
    symm
    by_contra hne
    have h1 : dbarFlat (dbarRows R) S (dbarGraph σ0 \ dbarRows R) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) T ≠ 0 :=
      right_ne_zero_of_mul hne
    obtain ⟨ρ1, hS1, -⟩ := dbarFlat_ne_zero _ _ _ h1
    obtain ⟨ρ2, hS2, hT2⟩ := dbarFlat_ne_zero _ _ _ h2
    have hw : dbarBlock (dbarGraph ρ1 ∩ dbarRows R) = dbarBlock (dbarGraph ρ2 ∩ dbarRows R) := by
      rw [← hS1, hS, hS2]
    obtain ⟨π, π', hπ, -, -⟩ := dbar_rows_mix R ρ1 ρ2 hw
    have hSA : dbarGraph ρ1 ∩ dbarRows R ⊆ dbarRows R := inter_subset_right
    have hTA : dbarGraph ρ2 \ dbarRows R ⊆ univ \ dbarRows R :=
      fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
    rw [hS1, hT2, dbarFlat_eq_detCoef' _ _ _ hSA hTA, ← hπ, detCoef_graph] at hT
    have h0 := psgn_mul_self π
    rw [show psgn π = 0 from hT] at h0
    norm_num at h0
  · obtain ⟨σ, hS1, hT1⟩ := dbarFlat_ne_zero _ _ _ hT
    subst hS1
    subst hT1
    exact dbar_entry_fwd R σ σ0 hS

/-- The block `β` part of the flattening: the entries whose row letter set has weight `β`. -/
private def dbarBlockPart (A : Finset (DLet j)) (β : Finset (Fin j) × Finset (Fin j)) :
    Matrix (Finset (DLet j)) (Finset (DLet j)) ℚ :=
  fun S T => if dbarBlock S = β then dbarFlat A S T else 0

/-- Each weight block is an outer product, so has rank at most one. -/
private theorem dbarBlockPart_rank_le (R : Finset (Fin j)) (σ0 : Equiv.Perm (Fin j)) :
    (dbarBlockPart (dbarRows R) (dbarBlock (dbarGraph σ0 ∩ dbarRows R))).rank ≤ 1 := by
  have heq : dbarBlockPart (dbarRows R) (dbarBlock (dbarGraph σ0 ∩ dbarRows R)) =
      Matrix.vecMulVec
        (fun S => if dbarBlock S = dbarBlock (dbarGraph σ0 ∩ dbarRows R)
          then dbarFlat (dbarRows R) S (dbarGraph σ0 \ dbarRows R) else 0)
        (fun T => dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) (dbarGraph σ0 \ dbarRows R) *
          dbarFlat (dbarRows R) (dbarGraph σ0 ∩ dbarRows R) T) := by
    ext S T
    rw [Matrix.vecMulVec_apply]
    by_cases hS : dbarBlock S = dbarBlock (dbarGraph σ0 ∩ dbarRows R)
    · simp only [dbarBlockPart, if_pos hS]
      rw [dbar_entry_formula R σ0 S T hS]
      ring
    · simp only [dbarBlockPart, if_neg hS, zero_mul]
  rw [heq]
  exact dbar_rank_vecMulVec_le _ _

/-- The flattening is the sum of its weight-block parts. -/
private theorem dbarFlat_eq_sum (R : Finset (Fin j)) :
    dbarFlat (dbarRows R) = ∑ β ∈ dbarBlocks (dbarRows R), dbarBlockPart (dbarRows R) β := by
  ext S T
  rw [Matrix.sum_apply]
  simp only [dbarBlockPart, Finset.sum_ite_eq]
  by_cases hB : dbarBlock S ∈ dbarBlocks (dbarRows R)
  · rw [if_pos hB]
  · rw [if_neg hB]
    by_contra hne
    obtain ⟨σ, hS, -⟩ := dbarFlat_ne_zero _ _ _ hne
    apply hB
    unfold dbarBlocks
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, by rw [hS]⟩

theorem dbar_rows_rank_le (R : Finset (Fin j)) :
    (dbarFlat (dbarRows R)).rank ≤ (dbarBlocks (dbarRows R)).card := by
  have hrank : ∀ β ∈ dbarBlocks (dbarRows R), (dbarBlockPart (dbarRows R) β).rank ≤ 1 := by
    intro β hβ
    unfold dbarBlocks at hβ
    obtain ⟨σ0, -, rfl⟩ := Finset.mem_image.1 hβ
    exact dbarBlockPart_rank_le R σ0
  rw [dbarFlat_eq_sum R]
  refine (dbar_rank_sum_le _ _).trans ((Finset.sum_le_sum hrank).trans ?_)
  simp

end GwExponent.Algebra

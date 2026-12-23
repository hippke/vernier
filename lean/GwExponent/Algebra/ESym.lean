-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# Pointwise bound for high degree parts (package `ESym`)

`∑_{|S|=j} ∏_{i∈S} yᵢ² ≤ (∑ yᵢ²)^j / j!` and hence `|F_j(y)| ≤ ‖f_j‖ √((∑ yᵢ²)^j / j!)`.

Source: LOWER.md Lemma 1.5, proof, last sentence ("|F_j(mu)| <= ||f_j|| (sum_{|S|=j} mu_S²)^(1/2) <= sigma h^j/sqrt(j!)").

Proof plan.
1. `esym_sq_le`: `(∑ aᵢ)^j = ∑_{w : Fin j → ι} ∏ₜ a_{w t}` (`Finset.prod_univ_sum` / `Finset.sum_pow'`-type
   identity `Fintype.sum_pow`), restrict to injective `w` (all terms `≥ 0` for `aᵢ = yᵢ² ≥ 0`), and each
   `j`-set is hit by exactly `j!` injective `w` (as in `SymWords`; `Fintype.card_equiv`).
2. `degPart_abs_le`: Cauchy-Schwarz over `S ∈ powersetCard j` (`Finset.sum_mul_sq_le_sq_mul_sq`),
   `(∏ yᵢ)² = ∏ yᵢ²` (`Finset.prod_pow`), `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`/`Real.sqrt_sq`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binomial lower bound `(p + a)^(n+1) ≥ p^(n+1) + (n+1) a p^n` for `p, a ≥ 0`. -/
private theorem add_pow_ge_linear (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (n : ℕ) :
    p ^ (n + 1) + ((n : ℝ) + 1) * a * p ^ n ≤ (p + a) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ p + a)
    have h2 : 0 ≤ ((n : ℝ) + 1) * a ^ 2 * p ^ n := by positivity
    have e1 : (p + a) * (p ^ (n + 1) + ((n : ℝ) + 1) * a * p ^ n)
        = p ^ (n + 1 + 1) + ((n : ℝ) + 2) * a * p ^ (n + 1) + ((n : ℝ) + 1) * a ^ 2 * p ^ n := by
      ring
    have e2 : (p + a) ^ (n + 1 + 1) = (p + a) * (p + a) ^ (n + 1) := by ring
    rw [e2]
    push_cast
    nlinarith [h1, h2, e1]

omit [Fintype ι] in
/-- Elementary symmetric bound over a finset `T` with nonnegative weights:
`j! · ∑_{S ⊆ T, |S| = j} ∏_{i∈S} aᵢ ≤ (∑_{i∈T} aᵢ)^j`. -/
private theorem esym_mul_factorial_le (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : Finset ι) (j : ℕ) :
    (∑ S ∈ T.powersetCard j, ∏ i ∈ S, a i) * (j.factorial : ℝ) ≤ (∑ i ∈ T, a i) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_eq_empty.2 (by simp)]
      simp
  | @insert x T hx ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hdisj : Disjoint (T.powersetCard (j + 1)) ((T.powersetCard j).image (insert x)) := by
        rw [Finset.disjoint_left]
        intro S hS hS'
        obtain ⟨R, _, rfl⟩ := Finset.mem_image.1 hS'
        exact hx ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self x R))
      have hinj : Set.InjOn (insert x) (T.powersetCard j : Set (Finset ι)) := by
        intro S hS R hR hSR
        have hS' := (Finset.mem_powersetCard.1 hS).1
        have hR' := (Finset.mem_powersetCard.1 hR).1
        have hxS : x ∉ S := fun h => hx (hS' h)
        have hxR : x ∉ R := fun h => hx (hR' h)
        calc S = (insert x S).erase x := (Finset.erase_insert hxS).symm
          _ = (insert x R).erase x := by rw [hSR]
          _ = R := Finset.erase_insert hxR
      have hprod : ∀ S ∈ T.powersetCard j, ∏ i ∈ insert x S, a i = a x * ∏ i ∈ S, a i :=
        fun S hS => Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.1 hS).1 h))
      rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_insert hx]
      have h1 := ih (j + 1)
      have h0 := ih j
      have hax := ha x
      have hp : 0 ≤ ∑ i ∈ T, a i := Finset.sum_nonneg (fun i _ => ha i)
      have hb := add_pow_ge_linear (∑ i ∈ T, a i) (a x) hp hax j
      have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, add_comm (a x) (∑ i ∈ T, a i)]
      calc (∑ S ∈ T.powersetCard (j + 1), ∏ i ∈ S, a i
              + a x * ∑ S ∈ T.powersetCard j, ∏ i ∈ S, a i) * (((j : ℝ) + 1) * (j.factorial : ℝ))
          = (∑ S ∈ T.powersetCard (j + 1), ∏ i ∈ S, a i) * (((j : ℝ) + 1) * (j.factorial : ℝ))
              + a x * (((j : ℝ) + 1) * ((∑ S ∈ T.powersetCard j, ∏ i ∈ S, a i) * (j.factorial : ℝ))) := by
            ring
        _ ≤ (∑ i ∈ T, a i) ^ (j + 1) + a x * (((j : ℝ) + 1) * (∑ i ∈ T, a i) ^ j) := by
            have h1' : (∑ S ∈ T.powersetCard (j + 1), ∏ i ∈ S, a i) * (((j : ℝ) + 1) * (j.factorial : ℝ))
                ≤ (∑ i ∈ T, a i) ^ (j + 1) := by
              rw [← hfac]; exact h1
            exact add_le_add h1' (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ (j : ℝ) + 1)) hax)
        _ = (∑ i ∈ T, a i) ^ (j + 1) + ((j : ℝ) + 1) * a x * (∑ i ∈ T, a i) ^ j := by ring
        _ ≤ (∑ i ∈ T, a i + a x) ^ (j + 1) := hb

theorem esym_sq_le (y : ι → ℝ) (j : ℕ) :
    ∑ S ∈ (univ : Finset ι).powersetCard j, (∏ i ∈ S, y i) ^ 2 ≤
      (∑ i, y i ^ 2) ^ j / (j.factorial : ℝ) := by
  have key := esym_mul_factorial_le (fun i => y i ^ 2) (fun i => sq_nonneg (y i)) univ j
  have hprod : ∀ S ∈ (univ : Finset ι).powersetCard j,
      (∏ i ∈ S, y i) ^ 2 = ∏ i ∈ S, y i ^ 2 :=
    fun S _ => (Finset.prod_pow S 2 y).symm
  rw [Finset.sum_congr rfl hprod, le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos j))]
  exact key

theorem degPart_abs_le (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    |degPart f j y| ≤ Real.sqrt (degNormSq f j) * Real.sqrt ((∑ i, y i ^ 2) ^ j / (j.factorial : ℝ)) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset ι).powersetCard j)
    (fun S => walsh f S) (fun S => ∏ i ∈ S, y i)
  have hB := esym_sq_le y j
  have hA0 : 0 ≤ degNormSq f j := Finset.sum_nonneg (fun S _ => sq_nonneg _)
  have hsq : degPart f j y ^ 2 ≤ degNormSq f j * ((∑ i, y i ^ 2) ^ j / (j.factorial : ℝ)) :=
    le_trans hCS (mul_le_mul_of_nonneg_left hB hA0)
  calc |degPart f j y| = Real.sqrt (degPart f j y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (degNormSq f j * ((∑ i, y i ^ 2) ^ j / (j.factorial : ℝ))) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (degNormSq f j) * Real.sqrt ((∑ i, y i ^ 2) ^ j / (j.factorial : ℝ)) :=
        Real.sqrt_mul hA0 _

end GwExponent.Algebra

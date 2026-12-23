-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValDefs

/-!
# Counting components of size `≥ 3` in a union of supports (package `ValChoose`)

Statements (`x ≥ 0`, `w x ≤ 1`):
* `∑_{j=3}^{w} C(w,j) x^j ≤ (w x)³ / 2`;
* for `|U| ≤ w` and `0 ≤ ρ_l ≤ x`: `∑_{V ⊆ U, |V| ≥ 3} ∏_{l∈V} ρ_l ≤ (w x)³ / 2`;
* for `D` supports `U_s` with `|U_s| ≤ w`: `∑_{V ∈ ⋃_s 𝒫(U_s), |V| ≥ 3} ∏_{l∈V} ρ_l ≤ D (w x)³ / 2`.
This is the step "T^large has at most D C(w,j) components of size j ... ≤ D (w r²)³ e^{w r²}/6 ≤ D (w r²)³/2"
of VALIANT.md Theorem 5 (here with the cruder `∑_{j≥3} 1/j! ≤ 2/9 ≤ 1/2` instead of `e^{wr²}/6`).

Source: VALIANT.md 3.3, proof of Theorem 5, paragraph "T^large".

Proof plan.
1. `sum_choose_pow_le`: `Nat.choose_le_pow_div` gives `C(w,j) ≤ w^j / j!` (cast to `ℝ`), so
   `C(w,j) x^j ≤ (w x)^j / j! ≤ (w x)³ / j!` for `j ≥ 3` (`mul_pow`, `pow_le_pow_of_le_one` with
   `0 ≤ w x ≤ 1`). Then `∑_{j ∈ Icc 3 w} 1/j! ≤ ∑_{j ∈ range (w+1), 3 ≤ j} 1/j! ≤ 4/(3!·3) = 2/9`
   (`Real.sum_div_factorial_le 3 (w+1)`; rewrite `Icc 3 w = (range (w+1)).filter (3 ≤ ·)` by `ext; simp; omega`).
   Finish with `Finset.mul_sum`, `Finset.sum_le_sum`, `nlinarith`/`linarith` (`(w x)³ ≥ 0`).
2. `sum_powerset_large_le`: `∏_{l∈V} ρ_l ≤ x^{|V|}` (`Finset.prod_le_pow_card` needs an ordered monoid;
   use `Finset.prod_le_prod` with `ρ ≥ 0` and `Finset.prod_const`). Group `V` by cardinality:
   `Finset.sum_fiberwise_of_maps_to` with `V ↦ V.card` into `Icc 3 |U|`, fibre `= U.powersetCard j`
   (`Finset.mem_powersetCard`), `Finset.card_powersetCard`: total `≤ ∑_{j=3}^{|U|} C(|U|,j) x^j`.
   Monotone in `|U| ≤ w`: `Nat.choose_le_choose` and `Icc 3 |U| ⊆ Icc 3 w` (terms `≥ 0`,
   `Finset.sum_le_sum_of_subset_of_nonneg`). Then step 1.
3. `sum_biUnion_large_le`: `Finset.filter_biUnion`, then `Finset.sum_biUnion_le`-type bound
   (prove: `∑_{x ∈ s.biUnion t} g x ≤ ∑_{i∈s} ∑_{x ∈ t i} g x` for `g ≥ 0` by induction on `s`,
   `Finset.biUnion_insert`, `Finset.sum_union_inter`, or use `Finset.sum_biUnion_le_sum_of_nonneg` if present),
   each inner sum by step 2, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`.
-/

open Finset

namespace GwExponent.Algebra

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The factorial tail `∑_{3 ≤ j ≤ w} 1/j! ≤ 1/2` (from `Complex.sum_div_factorial_le`, `n = 3`). -/
private lemma sum_inv_factorial_Icc_le (w : ℕ) :
    ∑ j ∈ Icc 3 w, (1 / (j.factorial : ℝ)) ≤ 1 / 2 := by
  have hset : Icc 3 w = (range (w + 1)).filter (fun m => 3 ≤ m) := by
    ext m
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [hset]
  have h := Complex.sum_div_factorial_le (α := ℝ) 3 (w + 1) (by norm_num)
  norm_num [Nat.factorial] at h
  simp only [one_div] at h ⊢
  linarith

/-- Monotonicity of `∑_{3 ≤ j ≤ m} C(m,j) x^j` in `m` (for `x ≥ 0`). -/
private lemma sum_choose_pow_mono {m w : ℕ} {x : ℝ} (hx : 0 ≤ x) (hmw : m ≤ w) :
    ∑ j ∈ Icc 3 m, (m.choose j : ℝ) * x ^ j ≤ ∑ j ∈ Icc 3 w, (w.choose j : ℝ) * x ^ j := by
  calc ∑ j ∈ Icc 3 m, (m.choose j : ℝ) * x ^ j
      ≤ ∑ j ∈ Icc 3 m, (w.choose j : ℝ) * x ^ j := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx j)
        exact_mod_cast Nat.choose_le_choose j hmw
    _ ≤ ∑ j ∈ Icc 3 w, (w.choose j : ℝ) * x ^ j := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [mem_Icc] at hj ⊢
          omega
        · intro j _ _
          exact mul_nonneg (by positivity) (pow_nonneg hx j)

theorem sum_choose_pow_le {w : ℕ} {x : ℝ} (hx : 0 ≤ x) (hwx : (w : ℝ) * x ≤ 1) :
    ∑ j ∈ Icc 3 w, (w.choose j : ℝ) * x ^ j ≤ ((w : ℝ) * x) ^ 3 / 2 := by
  have hwx0 : 0 ≤ (w : ℝ) * x := by positivity
  have hterm : ∀ j ∈ Icc 3 w,
      (w.choose j : ℝ) * x ^ j ≤ ((w : ℝ) * x) ^ 3 * (1 / (j.factorial : ℝ)) := by
    intro j hj
    rw [mem_Icc] at hj
    have hc : (w.choose j : ℝ) ≤ (w : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j w
    have hpow : ((w : ℝ) * x) ^ j ≤ ((w : ℝ) * x) ^ 3 := pow_le_pow_of_le_one hwx0 hwx hj.1
    calc (w.choose j : ℝ) * x ^ j
        ≤ ((w : ℝ) ^ j / (j.factorial : ℝ)) * x ^ j :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hx j)
      _ = ((w : ℝ) * x) ^ j * (1 / (j.factorial : ℝ)) := by
          rw [mul_pow]; ring
      _ ≤ ((w : ℝ) * x) ^ 3 * (1 / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∑ j ∈ Icc 3 w, (w.choose j : ℝ) * x ^ j
      ≤ ∑ j ∈ Icc 3 w, ((w : ℝ) * x) ^ 3 * (1 / (j.factorial : ℝ)) := sum_le_sum hterm
    _ = ((w : ℝ) * x) ^ 3 * ∑ j ∈ Icc 3 w, (1 / (j.factorial : ℝ)) := by rw [mul_sum]
    _ ≤ ((w : ℝ) * x) ^ 3 * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_factorial_Icc_le w) (by positivity)
    _ = ((w : ℝ) * x) ^ 3 / 2 := by ring

theorem sum_powerset_large_le {U : Finset L} {w : ℕ} (hU : U.card ≤ w) (ρ : L → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : ∀ l, ρ l ≤ x) (hwx : (w : ℝ) * x ≤ 1) :
    ∑ V ∈ U.powerset.filter (fun V => 3 ≤ V.card), ∏ l ∈ V, ρ l ≤ ((w : ℝ) * x) ^ 3 / 2 := by
  set F := U.powerset.filter (fun V => 3 ≤ V.card) with hF
  have hprod : ∀ V ∈ F, ∏ l ∈ V, ρ l ≤ x ^ V.card := by
    intro V _
    calc ∏ l ∈ V, ρ l ≤ ∏ _l ∈ V, x := prod_le_prod₀ (fun l _ => hρ0 l) (fun l _ => hρ l)
      _ = x ^ V.card := prod_const x
  have hmaps : ∀ V ∈ F, V.card ∈ Icc 3 U.card := by
    intro V hV
    rw [hF, mem_filter, mem_powerset] at hV
    rw [mem_Icc]
    exact ⟨hV.2, card_le_card hV.1⟩
  calc ∑ V ∈ F, ∏ l ∈ V, ρ l ≤ ∑ V ∈ F, x ^ V.card := sum_le_sum hprod
    _ = ∑ j ∈ Icc 3 U.card, ∑ V ∈ F with V.card = j, x ^ V.card :=
          (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ j ∈ Icc 3 U.card, (U.card.choose j : ℝ) * x ^ j := by
        apply sum_congr rfl
        intro j hj
        rw [mem_Icc] at hj
        have hset : F.filter (fun V => V.card = j) = U.powersetCard j := by
          ext V
          simp only [hF, mem_filter, mem_powerset, mem_powersetCard]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩
            exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨⟨h1, by omega⟩, h3⟩
        have hconst : ∀ V ∈ U.powersetCard j, x ^ V.card = x ^ j :=
          fun V hV => by rw [(mem_powersetCard.1 hV).2]
        rw [hset, sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Icc 3 w, (w.choose j : ℝ) * x ^ j := sum_choose_pow_mono hx hU
    _ ≤ ((w : ℝ) * x) ^ 3 / 2 := sum_choose_pow_le hx hwx

/-- Subadditivity of a sum over a union: `∑_{a ∈ ⋃_{i∈s} t i} g a ≤ ∑_{i∈s} ∑_{a∈t i} g a` for `g ≥ 0`. -/
private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hsplit := sum_union_inter (f := g) (s₁ := t i) (s₂ := s.biUnion t)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, g a := sum_nonneg (fun a _ => hg a)
    linarith

theorem sum_biUnion_large_le {D w : ℕ} (U : Fin D → Finset L) (hU : ∀ s, (U s).card ≤ w) (ρ : L → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : ∀ l, ρ l ≤ x) (hwx : (w : ℝ) * x ≤ 1) :
    ∑ V ∈ ((univ : Finset (Fin D)).biUnion (fun s => (U s).powerset)).filter (fun V => 3 ≤ V.card),
        ∏ l ∈ V, ρ l ≤ (D : ℝ) * (((w : ℝ) * x) ^ 3 / 2) := by
  rw [filter_biUnion]
  have hg : ∀ V : Finset L, 0 ≤ ∏ l ∈ V, ρ l := fun V => prod_nonneg (fun l _ => hρ0 l)
  have hsub := sum_biUnion_le_sum_of_nonneg (univ : Finset (Fin D))
    (fun s => (U s).powerset.filter (fun V => 3 ≤ V.card)) (fun V => ∏ l ∈ V, ρ l) hg
  refine hsub.trans ?_
  calc ∑ s ∈ (univ : Finset (Fin D)), ∑ V ∈ (U s).powerset.filter (fun V => 3 ≤ V.card), ∏ l ∈ V, ρ l
      ≤ ∑ _s ∈ (univ : Finset (Fin D)), ((w : ℝ) * x) ^ 3 / 2 :=
        sum_le_sum (fun s _ => sum_powerset_large_le (hU s) ρ hx hρ0 hρ hwx)
    _ = (D : ℝ) * (((w : ℝ) * x) ^ 3 / 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end GwExponent.Algebra

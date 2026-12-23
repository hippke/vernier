-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CircInterp

/-!
# Graded evaluation of the formal polynomial (package `CircBGradHom`)

`gradHom D y p I = |I|! · p_{|I|}(y)` (`p_d` = homogeneous component of degree `d`) turns products into subset
convolutions over row sets `I ⊆ Fin D`: `|I|! (pq)_{|I|} = ∑_{I₁ ⊆ I} |I₁|! p_{|I₁|} · |I \ I₁|! q_{|I \ I₁|}`,
because `(pq)_k = ∑_{i ≤ k} p_i q_{k-i}` and there are `C(k, i)` subsets of size `i`, with `C(k,i) i! (k-i)! = k!`.
Hence the graded semantics `gradI D y` of a circuit is `gradHom D y (toPoly C)`.
Source: CANCEL.md sect. 3, Thm B (`D! P_D` is the symmetric multilinear form of the formal component `p_D`).

Proof plan.
1. `homogeneousComponent_mul_eq`: write `p = ∑_i p_i`, `q = ∑_i q_i` (`MvPolynomial.sum_homogeneousComponent`,
   ranges up to the total degrees), expand the product, `MvPolynomial.homogeneousComponent` is linear
   (`map_sum`), `p_i q_{i'}` is homogeneous of degree `i + i'` (`IsHomogeneous.mul`,
   `homogeneousComponent_isHomogeneous`), and `homogeneousComponent k` of a degree-`d` homogeneous polynomial is
   itself if `d = k`, else `0` (`homogeneousComponent_of_mem` with the membership
   `mem_homogeneousSubmodule`). Reindex the pairs with `i + i' = k` (`Finset.sum_comm`, `Finset.sum_ite_eq`);
   components beyond the total degree vanish (`homogeneousComponent_eq_zero`).
2. `sum_powerset_card`: group `I.powerset` by `I₁.card` (`Finset.sum_fiberwise`/`Finset.powersetCard`,
   `Finset.card_powersetCard`, `Finset.card_sdiff`).
3. `gradHom_mul`: unfold; step 1, `map_sum` for `eval`, step 2, `Nat.choose_mul_factorial_mul_factorial`
   (`C(k,i) i! (k-i)! = k!` for `i ≤ k`), `push_cast`, `Finset.mul_sum`, `ring`.
4. `gradI_run`: `Interp.run_map polyI (gradI D y) (gradHom D y)`; `hadd` by `map_add`, `hmul` by step 3,
   `hvar`: `homogeneousComponent n (X l)` is `X l` if `n = 1` else `0` (`homogeneousComponent_of_mem`,
   `isHomogeneous_X`), `1! = 1`; `hconst`: `homogeneousComponent n (C c)` is `C c` if `n = 0` else `0`
   (`isHomogeneous_C`), `Finset.card_eq_zero`; `hzero`: `map_zero`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing the homogeneous components over `range N` recovers `p` when `N > totalDegree p`. -/
private lemma sum_range_hc (p : MvPolynomial ι ℝ) (N : ℕ) (hN : p.totalDegree < N) :
    ∑ i ∈ range N, MvPolynomial.homogeneousComponent i p = p := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    exact MvPolynomial.homogeneousComponent_eq_zero i p (by omega)

/-- The degree-`k` component of a product of homogeneous pieces of degrees `i`, `j`. -/
private lemma hc_mul_apply (p q : MvPolynomial ι ℝ) (i j k : ℕ) :
    MvPolynomial.homogeneousComponent k
        (MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q) =
      if i + j = k then MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q
      else 0 := by
  have hmem : MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q ∈
      MvPolynomial.homogeneousSubmodule ι ℝ (i + j) :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2
      ((MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j q))
  rw [MvPolynomial.homogeneousComponent_of_mem hmem]
  by_cases h : i + j = k
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- Sum over `j < N` of a term that is nonzero only at `j = k - i`. -/
private lemma sum_range_ite_add {M : Type*} [AddCommMonoid M] (N i k : ℕ) (hk : k < N) (f : ℕ → M) :
    ∑ j ∈ range N, (if i + j = k then f j else 0) = if i ≤ k then f (k - i) else 0 := by
  split_ifs with hik
  · rw [Finset.sum_eq_single (k - i)]
    · rw [if_pos (show i + (k - i) = k by omega)]
    · intro j _ hj
      rw [if_neg (show ¬ (i + j = k) by omega)]
    · intro h
      exact absurd (mem_range.2 (show k - i < N by omega)) h
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (show ¬ (i + j = k) by omega)]

theorem homogeneousComponent_mul_eq (p q : MvPolynomial ι ℝ) (k : ℕ) :
    MvPolynomial.homogeneousComponent k (p * q) =
      ∑ i ∈ range (k + 1), MvPolynomial.homogeneousComponent i p *
        MvPolynomial.homogeneousComponent (k - i) q := by
  set N := k + p.totalDegree + q.totalDegree + 1 with hN
  have hp : ∑ i ∈ range N, MvPolynomial.homogeneousComponent i p = p :=
    sum_range_hc p N (by omega)
  have hq : ∑ j ∈ range N, MvPolynomial.homogeneousComponent j q = q :=
    sum_range_hc q N (by omega)
  calc MvPolynomial.homogeneousComponent k (p * q)
      = MvPolynomial.homogeneousComponent k
          ((∑ i ∈ range N, MvPolynomial.homogeneousComponent i p) *
            ∑ j ∈ range N, MvPolynomial.homogeneousComponent j q) := by
        rw [hp, hq]
    _ = ∑ i ∈ range N, ∑ j ∈ range N,
          MvPolynomial.homogeneousComponent k
            (MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q) := by
        simp only [Finset.sum_mul_sum, map_sum]
    _ = ∑ i ∈ range N, ∑ j ∈ range N,
          (if i + j = k then MvPolynomial.homogeneousComponent i p *
            MvPolynomial.homogeneousComponent j q else 0) := by
        simp only [hc_mul_apply]
    _ = ∑ i ∈ range N, (if i ≤ k then MvPolynomial.homogeneousComponent i p *
          MvPolynomial.homogeneousComponent (k - i) q else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact sum_range_ite_add N i k (by omega)
          (fun j => MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q)
    _ = ∑ i ∈ range (k + 1), MvPolynomial.homogeneousComponent i p *
          MvPolynomial.homogeneousComponent (k - i) q := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i
        simp only [mem_filter, mem_range]
        omega

theorem sum_powerset_card {κ : Type*} [DecidableEq κ] (I : Finset κ) (g : ℕ → ℕ → ℝ) :
    ∑ I1 ∈ I.powerset, g I1.card (I \ I1).card =
      ∑ i ∈ range (I.card + 1), (I.card.choose i : ℝ) * g i (I.card - i) := by
  have h1 : ∀ I1 ∈ I.powerset, g I1.card (I \ I1).card = g I1.card (I.card - I1.card) := by
    intro I1 hI1
    rw [Finset.mem_powerset] at hI1
    rw [Finset.card_sdiff_of_subset hI1]
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_powerset_apply_card (fun m => g m (I.card - m))).trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

theorem gradHom_mul (D : ℕ) (y : ι → ℝ) (p q : MvPolynomial ι ℝ) (I : Finset (Fin D)) :
    gradHom D y (p * q) I = ∑ I1 ∈ I.powerset, gradHom D y p I1 * gradHom D y q (I \ I1) := by
  have key := sum_powerset_card I (fun a b =>
    ((a.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent a p)) *
      ((b.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent b q)))
  simp only [gradHom]
  rw [homogeneousComponent_mul_eq, key]
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ I.card := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hf : ((I.card.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((I.card - i).factorial : ℝ) =
      (I.card.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [← hf]
  ring

theorem gradI_run (D : ℕ) (y : ι → ℝ) (C : Circuit ι) : (gradI D y).run C = gradHom D y (toPoly C) := by
  unfold toPoly
  refine Interp.run_map polyI (gradI D y) (gradHom D y) ?_ ?_ ?_ ?_ ?_ C
  · intro a b
    funext I
    show gradHom D y (a + b) I = gradHom D y a I + gradHom D y b I
    simp only [gradHom, map_add, mul_add]
  · intro a b
    funext I
    exact gradHom_mul D y a b I
  · intro l
    funext I
    show gradHom D y (MvPolynomial.X l) I = if I.card = 1 then y l else 0
    have hX : ∀ n, MvPolynomial.homogeneousComponent n (MvPolynomial.X l : MvPolynomial ι ℝ) =
        if n = 1 then (MvPolynomial.X l : MvPolynomial ι ℝ) else 0 := fun n =>
      MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X ℝ l))
    simp only [gradHom, hX]
    split_ifs with h <;> simp [h]
  · intro c
    funext I
    show gradHom D y (MvPolynomial.C c) I = if I = ∅ then c else 0
    have hC : ∀ n, MvPolynomial.homogeneousComponent n (MvPolynomial.C c : MvPolynomial ι ℝ) =
        if n = 0 then (MvPolynomial.C c : MvPolynomial ι ℝ) else 0 := fun n =>
      MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C ι c))
    by_cases h : I = ∅
    · subst h
      simp [gradHom, hC]
    · have h0 : I.card ≠ 0 := fun h0 => h (Finset.card_eq_zero.mp h0)
      simp [gradHom, hC, h0, h]
  · funext I
    show gradHom D y 0 I = 0
    simp [gradHom]

end GwExponent.Algebra

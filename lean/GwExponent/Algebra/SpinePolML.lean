-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpinePolHom

/-!
# Polarisation of a multilinear polynomial (package `SpinePolML`, MLS Lemma 2.1 (b), entries)

For a multilinear `p` (`IsML p`, hypothesis H1) the polarised tensor on all rows is
`polMap j p univ w = [w injective] · coeff(∏_{i ∈ image w} x_i, p)`.

Proof plan.
1. `coeff_prod_polSub` (induction on `S`, `Finset.induction_on`): for `U ⊆ ι × Fin j`,
   `coeff (sqMono U) (∏_{i ∈ S} polSub j i) = [U.image Prod.fst = S ∧ Set.InjOn Prod.fst U]`.
   Step `insert a S`: `Finset.prod_insert`, `coeff_sqMono_mul` (subset convolution); the factor `polSub j a`
   has squarefree coefficients only on singletons `{(a, k)}`; so the sum runs over `u ∈ U` with `u.1 = a`, and the
   induction hypothesis on `U \ {u}` leaves exactly one such `u` when `a ∉ S` and the condition holds.
2. A multilinear `p` is `∑_{m ∈ support} coeff m p · ∏_{i ∈ m.support} X_i` with `m = sqMono m.support`
   (`MvPolynomial.as_sum`, `MvPolynomial.monomial_eq`, `IsML`: exponents `≤ 1`, `Finsupp.prod`, `sqMono_apply`).
3. Apply `aeval` (`map_sum`, `MvPolynomial.aeval_monomial`), `coeff_sum`, step 1 with `U = univ.image (w k, k)`:
   the condition holds iff `w` is injective and `m.support = univ.image w`; `sqMono_injective` picks the one term.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of the squarefree monomial `sqMono S` is `S`. -/
private theorem support_sqMono_self (S : Finset ι) : (sqMono S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff]
  simp only [sqMono_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- A monomial of a multilinear polynomial is the squarefree monomial on its own support. -/
private theorem sqMono_support_of_isML {p : MvPolynomial ι ℝ} (hp : IsML p) {m : ι →₀ ℕ}
    (hm : m ∈ p.support) : sqMono m.support = m := by
  ext i
  simp only [sqMono_apply, Finsupp.mem_support_iff]
  have h1 := hp m hm i
  split_ifs with h <;> omega

omit [Fintype ι] in
/-- Splitting off the point `p` of `U` in the first-coordinate image. -/
private theorem image_fst_eq_insert {j : ℕ} {U : Finset (ι × Fin j)} {p : ι × Fin j} (hp : p ∈ U) :
    U.image Prod.fst = insert p.1 ((U.erase p).image Prod.fst) := by
  rw [← Finset.image_insert Prod.fst p (U.erase p), Finset.insert_erase hp]

omit [Fintype ι] in
/-- Removing a point `p = (a, k)` of `U` with `a ∉ S` does not change the condition on `U`. -/
private theorem cond_erase_iff {j : ℕ} {S : Finset ι} {a : ι} (ha : a ∉ S) {U : Finset (ι × Fin j)}
    {p : ι × Fin j} (hp : p ∈ U) (hpa : p.1 = a) :
    ((U.erase p).image Prod.fst = S ∧
        Set.InjOn Prod.fst ((U.erase p : Finset (ι × Fin j)) : Set (ι × Fin j))) ↔
      (U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j))) := by
  constructor
  · rintro ⟨h1, h2⟩
    -- no other point of `U` has first coordinate `a`
    have hnot : ∀ y ∈ U.erase p, y.1 ≠ a := by
      intro y hy hya
      apply ha
      rw [← h1, ← hya]
      exact Finset.mem_image_of_mem Prod.fst hy
    refine ⟨?_, ?_⟩
    · rw [image_fst_eq_insert hp, h1, hpa]
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      by_cases hxp : x = p <;> by_cases hyp : y = p
      · rw [hxp, hyp]
      · exact (hnot y (Finset.mem_erase.2 ⟨hyp, hy⟩) (by rw [← hxy, hxp, hpa])).elim
      · exact (hnot x (Finset.mem_erase.2 ⟨hxp, hx⟩) (by rw [hxy, hyp, hpa])).elim
      · exact h2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxp, hx⟩))
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyp, hy⟩)) hxy
  · rintro ⟨h1, h2⟩
    -- `a` is not a first coordinate of `U \ {p}`
    have hna : a ∉ (U.erase p).image Prod.fst := by
      intro h
      obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 h
      have hyp : y = p := h2 (Finset.mem_coe.2 (Finset.mem_of_mem_erase hy))
        (Finset.mem_coe.2 hp) (by rw [hya, hpa])
      exact Finset.ne_of_mem_erase hy hyp
    have hEq : insert a S = insert a ((U.erase p).image Prod.fst) := by
      rw [← h1, image_fst_eq_insert hp, hpa]
    have hS : S = (U.erase p).image Prod.fst := by
      have h3 : (insert a S).erase a = (insert a ((U.erase p).image Prod.fst)).erase a := by
        rw [hEq]
      rw [Finset.erase_insert ha, Finset.erase_insert hna] at h3
      exact h3
    refine ⟨hS.symm, ?_⟩
    intro x hx y hy hxy
    exact h2 (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)))
      (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hy))) hxy

/-- Summing over the one-point removals `(a, k)` of `U` (with `a ∉ S`) gives the indicator of the condition. -/
private theorem sum_erase_step {j : ℕ} {S : Finset ι} {a : ι} (ha : a ∉ S) (U : Finset (ι × Fin j)) :
    (∑ k : Fin j, if (a, k) ∈ U then
        (if (U.erase (a, k)).image Prod.fst = S ∧
            Set.InjOn Prod.fst ((U.erase (a, k) : Finset (ι × Fin j)) : Set (ι × Fin j)) then (1 : ℝ) else 0)
      else 0) =
      if U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j)) then 1 else 0 := by
  have hterm : ∀ k : Fin j, (if (a, k) ∈ U then
        (if (U.erase (a, k)).image Prod.fst = S ∧
            Set.InjOn Prod.fst ((U.erase (a, k) : Finset (ι × Fin j)) : Set (ι × Fin j)) then (1 : ℝ) else 0)
      else 0) =
      if (a, k) ∈ U ∧ (U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j)))
      then 1 else 0 := by
    intro k
    by_cases hk : (a, k) ∈ U
    · have hc := cond_erase_iff ha hk rfl
      split_ifs <;> first | rfl | (exfalso; tauto)
    · split_ifs <;> first | rfl | (exfalso; tauto)
  simp only [hterm]
  by_cases hC : U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j))
  · -- exactly one `k` has `(a, k) ∈ U`
    have hamem : a ∈ U.image Prod.fst := by
      rw [hC.1]
      exact Finset.mem_insert_self a S
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 hamem
    have hyU : (a, y.2) ∈ U := by
      have hey : (a, y.2) = y := Prod.ext hya.symm rfl
      rw [hey]
      exact hy
    have h0 : ∀ k ∈ (Finset.univ : Finset (Fin j)), k ≠ y.2 →
        (if (a, k) ∈ U ∧ (U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j)))
          then (1 : ℝ) else 0) = 0 := by
      intro k _ hk
      apply if_neg
      rintro ⟨hkU, _⟩
      apply hk
      have heq := hC.2 (Finset.mem_coe.2 hkU) (Finset.mem_coe.2 hy) (by simp [hya])
      exact congrArg Prod.snd heq
    have h1 : y.2 ∉ (Finset.univ : Finset (Fin j)) → (if (a, y.2) ∈ U ∧
        (U.image Prod.fst = insert a S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j)))
          then (1 : ℝ) else 0) = 0 :=
      fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_eq_single y.2 h0 h1, if_pos (And.intro hyU hC), if_pos hC]
  · -- no `k` contributes
    rw [if_neg hC]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    exact fun h => hC h.2

/-- The squarefree coefficients of a product of linear substitutions `∏_{i ∈ S} polSub j i`. -/
theorem coeff_prod_polSub (j : ℕ) (S : Finset ι) (U : Finset (ι × Fin j)) :
    (∏ i ∈ S, polSub j i).coeff (sqMono U) =
      if U.image Prod.fst = S ∧ Set.InjOn Prod.fst (U : Set (ι × Fin j)) then 1 else 0 := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.prod_empty, ← MvPolynomial.C_1, coeff_sqMono_C]
    by_cases hU : U = ∅
    · subst hU
      simp
    · rw [if_neg hU]
      symm
      apply if_neg
      exact fun h => hU (Finset.image_eq_empty.1 h.1)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, coeff_sqMono_mul]
    -- the squarefree coefficients of the factor `polSub j a`
    have hpolSub : ∀ T : Finset (ι × Fin j), (polSub j a).coeff (sqMono T) =
        ∑ k : Fin j, if T = {(a, k)} then (1 : ℝ) else 0 := by
      intro T
      unfold polSub
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun k _ => coeff_sqMono_X _ _
    have hsum : ∀ k : Fin j,
        (∑ T ∈ U.powerset, (if T = {(a, k)} then (1 : ℝ) else 0) *
          (if (U \ T).image Prod.fst = S ∧
              Set.InjOn Prod.fst ((U \ T : Finset (ι × Fin j)) : Set (ι × Fin j)) then 1 else 0))
        = if (a, k) ∈ U then
            (if (U.erase (a, k)).image Prod.fst = S ∧
                Set.InjOn Prod.fst ((U.erase (a, k) : Finset (ι × Fin j)) : Set (ι × Fin j))
              then (1 : ℝ) else 0)
          else 0 := by
      intro k
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_powerset,
        Finset.singleton_subset_iff, Finset.sdiff_singleton_eq_erase]
    simp only [sconv, ih, hpolSub, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hsum]
    exact sum_erase_step ha U

/-- For multilinear `p` and injective `w`, the polarised component is the coefficient of `∏_{k} x_{w k}`. -/
theorem polMap_univ_of_ML {j : ℕ} {p : MvPolynomial ι ℝ} (hp : IsML p) (w : Fin j → ι) :
    polMap j p univ w = if Function.Injective w then p.coeff (sqMono (univ.image w)) else 0 := by
  -- expansion of `p` into its monomials, each a squarefree monomial
  have hexp : MvPolynomial.aeval (polSub j) p =
      ∑ v ∈ p.support, MvPolynomial.C (p.coeff v) * ∏ i ∈ v.support, polSub j i := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 := hp v hv i
    have h2 : v i ≠ 0 := Finsupp.mem_support_iff.1 hi
    simp only [show v i = 1 by omega, pow_one]
  -- the image of the graph of `w` under the first projection, and its injectivity
  have hU : (univ.image (fun k => (w k, k)) : Finset (ι × Fin j)).image Prod.fst = univ.image w := by
    rw [Finset.image_image]
    rfl
  have hinj : Set.InjOn Prod.fst
      ((univ.image (fun k => (w k, k)) : Finset (ι × Fin j)) : Set (ι × Fin j)) ↔
        Function.Injective w := by
    constructor
    · intro h k1 k2 hk
      exact congrArg Prod.snd
        (h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k1)))
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k2))) hk)
    · intro h x hx y hy hxy
      obtain ⟨k1, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨k2, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have hk : k1 = k2 := h (by simpa using hxy)
      rw [hk]
  unfold polMap
  rw [hexp, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, coeff_prod_polSub, hU, hinj]
  by_cases hw : Function.Injective w
  · rw [if_pos hw]
    simp only [hw, and_true]
    have h0 : ∀ v ∈ p.support, v ≠ sqMono (univ.image w) →
        p.coeff v * (if univ.image w = v.support then (1 : ℝ) else 0) = 0 := by
      intro v hv hne
      have hne' : ¬ (univ.image w = v.support) := fun h =>
        hne (by rw [← sqMono_support_of_isML hp hv, ← h])
      rw [if_neg hne', mul_zero]
    have h1 : sqMono (univ.image w) ∉ p.support →
        p.coeff (sqMono (univ.image w)) * (if univ.image w = (sqMono (univ.image w)).support
          then (1 : ℝ) else 0) = 0 := fun h => by
      rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]
    rw [Finset.sum_eq_single (sqMono (univ.image w)) h0 h1,
      if_pos (support_sqMono_self (univ.image w)).symm, mul_one]
  · simp [hw]

end GwExponent.Algebra

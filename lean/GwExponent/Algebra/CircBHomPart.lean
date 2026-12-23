-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDeg

/-!
# Homogeneous parts and the degree-pair split (package `CircBHomPart`)

`homPart f d` keeps the Walsh coefficients of size `d`. It is homogeneous (`Homog`, CutDefs) with the same
degree-`d` norm; a function of degree `≤ d` is the sum of its parts of degree `0..d`; the product of homogeneous
`a`, `b` of degrees `d_a`, `d_b` has no degree-`j` part unless `j + 2t = d_a + d_b` for some `t` (parity and top
degree); the degree norms add up to at most the Walsh norm.
Source: CANCEL.md sect. 3, Thm B proof ("For every pair of homogeneous parts (degrees `d_a`, `d_b`) …", and the use
of Lemma X, whose hypothesis `j ≡ d_a + d_b (mod 2)`, `j ≤ d_a + d_b` is automatic for nonzero contributions).

Proof plan.
1. `walsh_homPart`: `walsh_ofCoef` (ValWalshOrth). `homog_homPart`: from step 1 (`if` with value `≠ 0`).
2. `degNormSq_homPart`: unfold `degNormSq`; on `powersetCard d` the `if` is true (`Finset.mem_powersetCard`).
3. `eq_sum_homPart`: `walsh_inversion` for `f` and for each `homPart f e`; swap sums; for each `S` the sum over
   `e ≤ d` of `[|S| = e] f̂(S)` is `f̂(S)` (`Finset.sum_ite_eq`) if `|S| ≤ d`, and `f̂(S) = 0` otherwise (`hf`).
4. `degPart_mul_eq_zero`: `degPart_mul_walsh` (CutWalshMul); a nonzero summand has `|S| = d_a`, `|S'| = d_b`
   (`ha`, `hb`) and `|S Δ S'| = j`; but `|S Δ S'| + 2 |S ∩ S'| = |S| + |S'|` (reprove the private
   `cg_card_symmDiff` of CutGraded), so `t = |S ∩ S'|` contradicts `hj`.
5. `sum_degNormSq_le`: `∑_{e ≤ d} ∑_{|S| = e} f̂(S)² ≤ ∑_S f̂(S)²`: the sets `powersetCard e` are disjoint
   (`Finset.sum_biUnion` / `Finset.sum_fiberwise_of_maps_to` by `card`), terms `≥ 0`
   (`Finset.sum_le_sum_of_subset_of_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `|S Δ S'| + 2 |S ∩ S'| = |S| + |S'|` (inclusion-exclusion for the symmetric difference). -/
private lemma chp_card_symmDiff (S S' : Finset ι) :
    (symmDiff S S').card + 2 * (S ∩ S').card = S.card + S'.card := by
  have hU : symmDiff S S' ∪ (S ∩ S') = S ∪ S' := by
    ext i
    simp only [mem_union, mem_inter, mem_symmDiff]
    tauto
  have hI : symmDiff S S' ∩ (S ∩ S') = ∅ := by
    ext i
    simp only [mem_inter, mem_symmDiff, Finset.notMem_empty, iff_false]
    tauto
  have h1 := Finset.card_union_add_card_inter (symmDiff S S') (S ∩ S')
  have h2 := Finset.card_union_add_card_inter S S'
  rw [hU, hI, Finset.card_empty] at h1
  omega

/-- The Walsh coefficients of `homPart f d` are those of `f` on the sets of size `d`, zero elsewhere. -/
theorem walsh_homPart (f : (ι → Bool) → ℝ) (d : ℕ) (S : Finset ι) :
    walsh (homPart f d) S = if S.card = d then walsh f S else 0 := by
  unfold homPart
  exact walsh_ofCoef _ S

/-- The homogeneous part of degree `d` is homogeneous of degree `d`. -/
theorem homog_homPart (f : (ι → Bool) → ℝ) (d : ℕ) : Homog (homPart f d) d := by
  intro S hS
  rw [walsh_homPart] at hS
  by_contra h
  exact hS (by simp [h])

/-- The degree-`d` norm of `homPart f d` equals that of `f`. -/
theorem degNormSq_homPart (f : (ι → Bool) → ℝ) (d : ℕ) : degNormSq (homPart f d) d = degNormSq f d := by
  unfold degNormSq
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  rw [walsh_homPart, hS.2]
  simp

/-- A function of Walsh degree `≤ d` is the sum of its homogeneous parts of degrees `0..d`. -/
theorem eq_sum_homPart {f : (ι → Bool) → ℝ} {d : ℕ} (hf : DegLE f d) (x : ι → Bool) :
    f x = ∑ e ∈ range (d + 1), homPart f e x := by
  have hcoef : ∀ S : Finset ι,
      ∑ e ∈ range (d + 1), (if S.card = e then walsh f S else 0) = walsh f S := by
    intro S
    rw [Finset.sum_ite_eq]
    by_cases h : S.card ≤ d
    · simp [Nat.lt_succ_of_le h]
    · have hn : S.card ∉ range (d + 1) := fun hm => h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      simp only [hn, ite_false]
      exact (hf S (by omega)).symm
  calc f x = ∑ S : Finset ι, walsh f S * chi S x := walsh_inversion f x
    _ = ∑ S : Finset ι, ∑ e ∈ range (d + 1), (if S.card = e then walsh f S else 0) * chi S x := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_mul, hcoef S]
    _ = ∑ e ∈ range (d + 1), ∑ S : Finset ι, (if S.card = e then walsh f S else 0) * chi S x :=
        Finset.sum_comm
    _ = ∑ e ∈ range (d + 1), homPart f e x := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rfl

/-- The degree-`j` part of a product of homogeneous functions of degrees `da`, `db` vanishes unless
`j + 2t = da + db` for some `t` (the size of `S ∩ S'` is `t`). -/
theorem degPart_mul_eq_zero {a b : (ι → Bool) → ℝ} {da db j : ℕ} (ha : Homog a da) (hb : Homog b db)
    (hj : ¬ ∃ t, j + 2 * t = da + db) (y : ι → ℝ) : degPart (fun x => a x * b x) j y = 0 := by
  rw [degPart_mul_walsh]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun S' _ => ?_
  split_ifs with hc
  · by_cases hA : walsh a S = 0
    · simp [hA]
    by_cases hB : walsh b S' = 0
    · simp [hB]
    exfalso
    apply hj
    refine ⟨(S ∩ S').card, ?_⟩
    have h1 := ha S hA
    have h2 := hb S' hB
    have h3 := chp_card_symmDiff S S'
    omega
  · rfl

/-- The degree-`≤ d` norms add up to at most the Walsh norm: the level sets `|S| = e` are disjoint. -/
theorem sum_degNormSq_le (f : (ι → Bool) → ℝ) (d : ℕ) :
    ∑ e ∈ range (d + 1), degNormSq f e ≤ wNormSq f := by
  have hfib : ∀ e : ℕ, degNormSq f e = ∑ S : Finset ι, if S.card = e then walsh f S ^ 2 else 0 := by
    intro e
    unfold degNormSq
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  unfold wNormSq
  simp only [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_refl _
  · positivity

end GwExponent.Algebra

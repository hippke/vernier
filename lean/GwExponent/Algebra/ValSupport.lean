-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValWalshOrth

/-!
# Walsh support of local features and of block statistics (package `ValSupport`)

Statements.
* A feature that depends only on the bits at the times `U` has `f̂(S) = 0` unless `tset S ⊆ U`
  ("each feature f_s has components only on subsets of U_s", VALIANT.md proof of Theorem 5).
* For `S ≠ ∅`: `walsh (stat b) S = ∑_s Ξ_{b,s} f̂_s(S)` (the constant `κ_b` drops out).
* Hence for a scheme in `F(w)` every non-zero Walsh set `S ≠ ∅` of a statistic touches a subset of some
  feature support: `tset S ∈ ⋃_s 𝒫(U_s)`. For `F_mono`, `tset S` equals the component set of some feature.

Source: VALIANT.md 3.3, proof of Theorem 5 (paragraph "T^large").

Proof plan.
1. `walsh_eq_zero_of_dependsOn`: pick `i ∈ S` with `i.1 ∉ U` (`Finset.not_subset`, `mem_image`).
   Let `σ x = Function.update x i (!x i)` (an involution, `Function.update_idem`, `Bool.not_not`).
   `f (σ x) = f x` by `hf` (`Function.update_of_ne`: σ only changes the bit `i`, whose time is not in `U`);
   `chi S (σ x) = - chi S x` (`Finset.prod_erase_mul`/`Finset.mul_prod_erase` at `i`, `sgn (!b) = - sgn b`,
   other factors unchanged); `nullLaw (σ x) = nullLaw x` (`nullLaw_eq`). So the sum `W` defining
   `walsh f S` satisfies `W = -W` (`Equiv.sum_comp` with the involution as an `Equiv`, e.g.
   `Function.Involutive.toPerm`), hence `W = 0` (`linarith`).
2. `walsh_stat`: unfold `Scheme.stat`; `walsh_add`, `walsh_const` (the `if` is false for `S ≠ ∅`,
   `Finset.nonempty_iff_ne_empty`), `walsh_sum`, `walsh_smul`.
3. `stat_tset_mem_local`: by step 2 the sum is non-zero, so some term is non-zero
   (`Finset.exists_ne_zero_of_sum_ne_zero`); then `walsh (feat s) S ≠ 0` (`mul_ne_zero_iff`/`right_ne_zero_of_mul`),
   so by step 1 (contrapositive) `tset S ⊆ supp s`; `Finset.mem_biUnion`, `Finset.mem_powerset`.
4. `stat_tset_mem_mono`: as step 3; the `SingleComp` witness `U` gives `tset S = U`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Sign flip: negate the bit at the position `i` of a cube point (an involution). -/
private def flipAt (i : L × Fin 2) (x : L × Fin 2 → Bool) : L × Fin 2 → Bool :=
  Function.update x i (!x i)

omit [Fintype L] in
/-- `flipAt i` is an involution. -/
private lemma flipAt_involutive (i : L × Fin 2) : Function.Involutive (flipAt i) := by
  intro x
  simp [flipAt]

/-- The sign of a negated bit is the negated sign. -/
private lemma sgn_not_eq (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

/-- The fair product law is invariant under the flip (it is constant on the cube). -/
private lemma nullLaw_flipAt (i : L × Fin 2) (x : L × Fin 2 → Bool) :
    nullLaw (flipAt i x) = nullLaw x := by
  unfold nullLaw prodLaw
  simp

omit [Fintype L] in
/-- Flipping a bit `i ∈ S` negates the character `χ_S`. -/
private lemma chi_flipAt {S : Finset (L × Fin 2)} {i : L × Fin 2} (hi : i ∈ S)
    (x : L × Fin 2 → Bool) : chi S (flipAt i x) = - chi S x := by
  have h1 : ∏ j ∈ S.erase i, sgn (flipAt i x j) = ∏ j ∈ S.erase i, sgn (x j) :=
    Finset.prod_congr rfl (fun j hj => by
      rw [flipAt, Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  unfold chi
  rw [← Finset.mul_prod_erase S (fun j => sgn (flipAt i x j)) hi,
    ← Finset.mul_prod_erase S (fun j => sgn (x j)) hi, h1]
  simp only [flipAt, Function.update_self, sgn_not_eq]
  ring

omit [Fintype L] in
/-- A feature depending only on the times `U` is unchanged by flipping a bit whose time is not in `U`. -/
private lemma dependsOn_flipAt {f : (L × Fin 2 → Bool) → ℝ} {U : Finset L} (hf : DependsOnTimes f U)
    {i : L × Fin 2} (hiU : i.1 ∉ U) (x : L × Fin 2 → Bool) : f (flipAt i x) = f x := by
  apply hf
  intro j hj
  have hji : j ≠ i := fun h => hiU (h ▸ hj)
  exact Function.update_of_ne hji _ _

theorem walsh_eq_zero_of_dependsOn {f : (L × Fin 2 → Bool) → ℝ} {U : Finset L}
    (hf : DependsOnTimes f U) {S : Finset (L × Fin 2)} (hS : ¬ tset S ⊆ U) : walsh f S = 0 := by
  obtain ⟨i, hiS, hiU⟩ : ∃ i ∈ S, i.1 ∉ U := by
    by_contra h
    push Not at h
    apply hS
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact h i hi
  set g : (L × Fin 2 → Bool) → ℝ := fun x => nullLaw x * (f x * chi S x) with hg_def
  have hg : ∀ x, g (flipAt i x) = - g x := by
    intro x
    simp only [hg_def]
    rw [nullLaw_flipAt, dependsOn_flipAt hf hiU x, chi_flipAt hiS x]
    ring
  have hshift : ∑ x, g (flipAt i x) = ∑ x, g x :=
    Equiv.sum_comp (flipAt_involutive i).toPerm g
  have hW : walsh f S = ∑ x, g x := rfl
  have hneg : ∑ x, g (flipAt i x) = - ∑ x, g x := by
    simp only [hg, Finset.sum_neg_distrib]
  rw [hW]
  linarith

theorem walsh_stat {D N : ℕ} (Sc : Scheme L D N) (b : Fin N) {S : Finset (L × Fin 2)}
    (hS : S.Nonempty) : walsh (Sc.stat b) S = ∑ s, Sc.coef b s * walsh (Sc.feat s) S := by
  have hne : S ≠ ∅ := hS.ne_empty
  have hadd := walsh_add (fun _ => Sc.const b) (fun x => ∑ s, Sc.coef b s * Sc.feat s x) S
  have hsum := walsh_sum (univ : Finset (Fin D)) (fun s x => Sc.coef b s * Sc.feat s x) S
  simp only [walsh_const, hne, ite_false] at hadd
  unfold Scheme.stat
  rw [hadd, zero_add, hsum]
  simp only [walsh_smul]

theorem stat_tset_mem_local {D N w : ℕ} (Sc : Scheme L D N) (hloc : Sc.Local w) (b : Fin N)
    {S : Finset (L × Fin 2)} (hS : S.Nonempty) (hne : walsh (Sc.stat b) S ≠ 0) :
    tset S ∈ (univ : Finset (Fin D)).biUnion (fun s => (Sc.supp s).powerset) := by
  have hsum : ∑ s, Sc.coef b s * walsh (Sc.feat s) S ≠ 0 := by
    rw [← walsh_stat Sc b hS]
    exact hne
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hfeat : walsh (Sc.feat s) S ≠ 0 := right_ne_zero_of_mul hs
  have hsub : tset S ⊆ Sc.supp s := by
    by_contra h
    exact hfeat (walsh_eq_zero_of_dependsOn (hloc s).2 h)
  rw [mem_biUnion]
  exact ⟨s, mem_univ _, mem_powerset.mpr hsub⟩

theorem stat_tset_mem_mono {D N : ℕ} (Sc : Scheme L D N) (U : Fin D → Finset L)
    (hU : ∀ s S, walsh (Sc.feat s) S ≠ 0 → tset S = U s) (b : Fin N)
    {S : Finset (L × Fin 2)} (hS : S.Nonempty) (hne : walsh (Sc.stat b) S ≠ 0) :
    tset S ∈ (univ : Finset (Fin D)).image U := by
  have hsum : ∑ s, Sc.coef b s * walsh (Sc.feat s) S ≠ 0 := by
    rw [← walsh_stat Sc b hS]
    exact hne
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hfeat : walsh (Sc.feat s) S ≠ 0 := right_ne_zero_of_mul hs
  rw [mem_image]
  exact ⟨s, mem_univ _, (hU s S hfeat).symm⟩

end GwExponent.Algebra

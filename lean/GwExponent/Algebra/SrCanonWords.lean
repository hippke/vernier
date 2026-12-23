-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrCat
import GwExponent.Algebra.SpineCount

/-!
# Counting representative words: from words to triples of letter sets (package `SrCanonWords`)

Source: BLOCKSYS.md sect. 2, Lemma 1 (iii) and Thm 2 (B1), (B3) in size form: the class of a datum `π` has
`ω(π) = C(k, f) C(k - f, k1)` members and every member sees the same restriction of a symmetric tensor. In the set
form this is a count of words: a letter set `M` whose datum has part sizes `(f, k1, k2)` is the letter set of
exactly `f! k1! k2!` representative words (rows `[0,f)` onto `F`, `[f,f+k1)` onto `A`, `[f+k1,k)` onto `B`).

Statement (`h : f + (k1 + k2) = k`, any `G : Finset ι → ℝ`):
`∑_w [srMaskP δ k f k1 w] G(img w) = f! k1! k2! ∑_{|S1| = f} ∑_{|S2| = k1} ∑_{|S3| = k2}
   [S1 ⊥ S2 ∪ S3, S2 ⊥ S3, δ (S1 ∪ (S2 ∪ S3)) = ⟨S1, S2, S3⟩] G(S1 ∪ (S2 ∪ S3))`.

Proof plan. `sum_catW h` (TreeCat) then `sum_append` (SpineWords) on the inner sum: the word sum becomes
`∑_u ∑_v1 ∑_v2` of the summand at `catW h u (Fin.append v1 v2)`. Rewrite the summand with `srMaskP_cat2` and
`srCat_image` (outer and inner, the inner via `catW_rfl`) into
`if inj u then (if inj v1 then (if inj v2 then Φ (img u) (img v1) (img v2) else 0) else 0) else 0`, where `Φ` is the
summand on the right (`Finset.sum_congr`, `by_cases` on the three injectivities, `simp [*]`). Then apply
`sum_inj_words` (SpineCount: `∑_w (if inj w then F (img w) else 0) = j! ∑_{S ∈ powersetCard j} F S`) three times,
innermost first (`k2`, then `k1` with `F S2 = k2! ∑_{S3} Φ S1 S2 S3`, then `f`), pulling the factorials out with
`Finset.mul_sum` and `ite_mul`/`mul_ite`-type rewrites (`if inj w then c * F else 0 = c * (if inj w then F else 0)`);
finish with `ring`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of a concatenation `Fin.append v1 v2` is the union of the two images. -/
private theorem image_append_eq {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    univ.image (Fin.append v1 v2) = univ.image v1 ∪ univ.image v2 := by
  have := srCat_image (rfl : k1 + k2 = k1 + k2) v1 v2
  rwa [catW_rfl] at this

/-- Counting the injective word triples: a generic summand `Φ` on letter sets, summed over the three
injective word blocks (sizes `f`, `k1`, `k2`), is `f! k1! k2!` times the sum over the three letter sets. -/
private theorem sum_three_words (Φ : Finset ι → Finset ι → Finset ι → ℝ) (f k1 k2 : ℕ) :
    ∑ u : Fin f → ι, ∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι,
        (if Function.Injective u then (if Function.Injective v1 then (if Function.Injective v2 then
          Φ (univ.image u) (univ.image v1) (univ.image v2) else 0) else 0) else 0) =
      (f.factorial : ℝ) * ((k1.factorial : ℝ) * (k2.factorial : ℝ)) *
        ∑ S1 ∈ (univ : Finset ι).powersetCard f, ∑ S2 ∈ (univ : Finset ι).powersetCard k1,
          ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ S1 S2 S3 := by
  -- innermost: the second child block (size k2)
  have hA : ∀ (u : Fin f → ι) (v1 : Fin k1 → ι),
      (∑ v2 : Fin k2 → ι, (if Function.Injective u then (if Function.Injective v1 then
          (if Function.Injective v2 then Φ (univ.image u) (univ.image v1) (univ.image v2) else 0) else 0) else 0))
        = (if Function.Injective u then (if Function.Injective v1 then
          ((k2.factorial : ℝ) * ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ (univ.image u) (univ.image v1) S3)
          else 0) else 0) := by
    intro u v1
    by_cases hu : Function.Injective u <;> by_cases hv1 : Function.Injective v1
    · simp only [hu, hv1, ite_true]
      exact sum_inj_words k2 (fun S3 => Φ (univ.image u) (univ.image v1) S3)
    · simp [hu, hv1]
    · simp [hu]
    · simp [hu]
  -- middle: the first child block (size k1)
  have hB : ∀ (u : Fin f → ι),
      (∑ v1 : Fin k1 → ι, (if Function.Injective u then (if Function.Injective v1 then
          ((k2.factorial : ℝ) * ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ (univ.image u) (univ.image v1) S3)
          else 0) else 0))
        = (if Function.Injective u then ((k1.factorial : ℝ) * ∑ S2 ∈ (univ : Finset ι).powersetCard k1,
          ((k2.factorial : ℝ) * ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ (univ.image u) S2 S3)) else 0) := by
    intro u
    by_cases hu : Function.Injective u
    · simp only [hu, ite_true]
      exact sum_inj_words k1 (fun S2 => (k2.factorial : ℝ) *
        ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ (univ.image u) S2 S3)
    · simp [hu]
  -- outermost: the free block (size f)
  have hC : ∑ u : Fin f → ι, (if Function.Injective u then ((k1.factorial : ℝ) *
        ∑ S2 ∈ (univ : Finset ι).powersetCard k1, ((k2.factorial : ℝ) *
          ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ (univ.image u) S2 S3)) else 0)
      = (f.factorial : ℝ) * ∑ S1 ∈ (univ : Finset ι).powersetCard f, ((k1.factorial : ℝ) *
          ∑ S2 ∈ (univ : Finset ι).powersetCard k1, ((k2.factorial : ℝ) *
            ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ S1 S2 S3)) :=
    sum_inj_words f (fun S1 => (k1.factorial : ℝ) * ∑ S2 ∈ (univ : Finset ι).powersetCard k1,
      ((k2.factorial : ℝ) * ∑ S3 ∈ (univ : Finset ι).powersetCard k2, Φ S1 S2 S3))
  simp only [hA, hB]
  rw [hC]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => Finset.sum_congr rfl fun S3 _ => ?_
  ring

open Classical in
/-- Pointwise form of the summand: at a word `catW h u (Fin.append v1 v2)` the mask and the image reduce to the
three injectivity conditions on `u`, `v1`, `v2` times the summand of the right-hand side. -/
private theorem summand_eq (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    (G : Finset ι → ℝ) (u : Fin f → ι) (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    (if srMaskP δ k f k1 (catW h u (Fin.append v1 v2)) then G (univ.image (catW h u (Fin.append v1 v2))) else 0) =
      (if Function.Injective u then
        (if Function.Injective v1 then
          (if Function.Injective v2 then
            (if Disjoint (univ.image u) (univ.image v1 ∪ univ.image v2) ∧ Disjoint (univ.image v1) (univ.image v2) ∧
                δ (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) = ⟨univ.image u, univ.image v1, univ.image v2⟩
              then G (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) else 0)
          else 0)
        else 0)
      else 0) := by
  rw [srCat_image h u (Fin.append v1 v2), image_append_eq v1 v2]
  simp only [srMaskP_cat2]
  by_cases hu : Function.Injective u <;> by_cases hv1 : Function.Injective v1 <;>
    by_cases hv2 : Function.Injective v2 <;> simp [hu, hv1, hv2]

open Classical in
theorem srCanon_words (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (G : Finset ι → ℝ) :
    ∑ w : Fin k → ι, (if srMaskP δ k f k1 w then G (univ.image w) else 0) =
      (f.factorial : ℝ) * ((k1.factorial : ℝ) * (k2.factorial : ℝ)) *
        ∑ S1 ∈ (univ : Finset ι).powersetCard f, ∑ S2 ∈ (univ : Finset ι).powersetCard k1,
          ∑ S3 ∈ (univ : Finset ι).powersetCard k2,
            (if Disjoint S1 (S2 ∪ S3) ∧ Disjoint S2 S3 ∧ δ (S1 ∪ (S2 ∪ S3)) = ⟨S1, S2, S3⟩
              then G (S1 ∪ (S2 ∪ S3)) else 0) := by
  rw [sum_catW h]
  simp only [sum_append, summand_eq δ h G]
  exact sum_three_words
    (fun S1 S2 S3 => if Disjoint S1 (S2 ∪ S3) ∧ Disjoint S2 S3 ∧ δ (S1 ∪ (S2 ∪ S3)) = ⟨S1, S2, S3⟩
      then G (S1 ∪ (S2 ∪ S3)) else 0) f k1 k2

end GwExponent.Algebra

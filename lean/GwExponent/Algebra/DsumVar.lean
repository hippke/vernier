-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumLin
import GwExponent.Algebra.CutProdFactor
import GwExponent.Algebra.ProdCentredProd

/-!
# Null variances add over disjoint segments (package `DsumVar`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC). Direct-sum lemma part (a).

Statements (null = uniform measure on the sign cube):
* `dsum_cross`: if `f` depends only on `A`, `g` only on `B`, and `A`, `B` are disjoint, then
  `E₀[(f - E₀ f)(g - E₀ g)] = 0`.
* `dsum_sq_expand`: `centre (∑_q f_q) x ^ 2 = ∑_q ∑_q' centre f_q x * centre f_q' x`.
* `dsum_nullVar`: pairwise disjoint `A q`, `f q` depending only on `A q`: `Var₀ (∑_q f_q) = ∑_q Var₀ f_q`.

Proof plan.
1. `dsum_cross`: `rw [mlExt_mul_of_depOn hAB (depOn_centre hf) (depOn_centre hg) 0, mlExt_centre, sub_self, zero_mul]`.
2. `dsum_sq_expand`: `rw [dsum_centre, sq, Finset.sum_mul_sum]`.
3. `dsum_nullVar`:
   * `rw [← mlExt_centre_sq (dsumF f)]` (ProdCentredProd: `mlExt (fun x => centre q x ^ 2) 0 = nullVar q`), then
     `simp_rw [dsum_sq_expand]` (or `have : (fun x => centre (dsumF f) x ^ 2) = dsumF (fun q x => ∑ q', centre (f q) x * centre (f q') x)`
     by `funext x; exact dsum_sq_expand f x`).
   * Apply `dsum_mlExt` twice (outer family `fun q x => ∑ q', ...`, then for each `q` the family `fun q' x => centre (f q) x * centre (f q') x`;
     `dsumF` unfolds definitionally, use `show` or `change`).
   * `Finset.sum_congr rfl fun q _ => ?_`; inner sum: `Finset.sum_eq_single q`: off-diagonal terms vanish by
     `dsum_cross (hA q q' (Ne.symm hq')) (hf q) (hf q')`; diagonal term `mlExt (fun x => centre (f q) x * centre (f q) x) 0`
     equals `nullVar (f q)` by `simp only [← sq]` (or `mul_self_eq` / `pow_two`) and `mlExt_centre_sq`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

/-- Centred statistics of disjoint letter sets are null-orthogonal. -/
theorem dsum_cross {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ} (hf : DepOn A f) (hg : DepOn B g) :
    mlExt (fun x => centre f x * centre g x) 0 = 0 := by
  rw [mlExt_mul_of_depOn hAB (depOn_centre hf) (depOn_centre hg) 0]
  simp only [mlExt_centre, sub_self, zero_mul]

/-- Square of the centred stacked statistic as a double sum. -/
theorem dsum_sq_expand (f : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    centre (dsumF f) x ^ 2 = ∑ q, ∑ q', centre (f q) x * centre (f q') x := by
  rw [dsum_centre, sq, Finset.sum_mul_sum]

/-- Direct-sum lemma (a): null variances add over pairwise disjoint segments. -/
theorem dsum_nullVar [DecidableEq κ] {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) : nullVar (dsumF f) = ∑ q, nullVar (f q) := by
  have h1 : (fun x => centre (dsumF f) x ^ 2)
      = dsumF (fun q x => ∑ q', centre (f q) x * centre (f q') x) := by
    funext x
    exact dsum_sq_expand f x
  rw [← mlExt_centre_sq (dsumF f), h1, dsum_mlExt]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : (fun x => ∑ q', centre (f q) x * centre (f q') x)
      = dsumF (fun q' x => centre (f q) x * centre (f q') x) := rfl
  rw [h2, dsum_mlExt, Finset.sum_eq_single q]
  · simpa only [pow_two] using mlExt_centre_sq (f q)
  · intro q' _ hq'
    exact dsum_cross (hA q q' (Ne.symm hq')) (hf q) (hf q')
  · intro hq
    exact absurd (Finset.mem_univ q) hq

end GwExponent.Algebra

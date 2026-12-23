-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs
import GwExponent.Algebra.StabPathBound

/-!
# Polarised components on a row set are `Pol(f)` read through an enumeration (package `EulPolRestrict`)

Source: CONJS.md sect. 1 (the polarised component of `f` on any row set of size `k` is the tensor `Pol f`, placed there);
MLS Lemma 3.2 (row permutations).

Statements.
* `eul_polMap_image_sub`: for an injective `e : Fin k → Fin j` and `J ⊆ Fin k`,
  `polMap j f (J.image e) w = polMap k f J (w ∘ e)` (no homogeneity needed; the form that the induction needs).
* `eul_polMap_image`: the case `J = univ`: `polMap j f (univ.image e) w = polK k f (w ∘ e)`.
* `eul_polK_perm`: `polK k f (x ∘ σ) = polK k f x` (row symmetry of `Pol f`).

Proof plan.
* `eul_polMap_image_sub`: unfold `polMap polK`. Let `R : ι × Fin j → MvPolynomial (ι × Fin k) ℝ` send `X (i, e r)` to `X (i, r)`
  and every other row variable to `0`. Then `aeval R (aeval (polSub j) f) = aeval (polSub k) f`
  (`MvPolynomial.aeval_unique`/`algHom_ext` on `X i`: `∑_c R (i, c) = ∑_r X (i, r)` by `Finset.sum_image`-type
  reindexing over the injective `e` plus zeros, `Finset.sum_filter`). The monomial `m = sqMono (image (e r ↦ (w (e r), e r)))`
  only involves variables in the image of `(i, r) ↦ (i, e r)`, and the coefficient of such a monomial is unchanged by
  the substitution: write `p = aeval (polSub j) f` as `p₁ + p₀` where `p₁` uses only image-row variables (`MvPolynomial.rename`
  of the injective map, `MvPolynomial.coeff_rename_embDomain`-style lemma `coeff_rename_mapDomain`) and every monomial of `p₀`
  contains a non-image row variable (killed by `R`, and its coefficient on `m` is 0). Alternative route: induction on `f`
  (`MvPolynomial.induction_on`, generalising over `J`): constants (`polConst`-style both sides `[k = 0]`… careful: use `polMap_C`, `polMap_X`,
  `polMap_add`, `polMap_mul` of SpinePolHom on both sides, and for `mul` the row convolution over subsets of
  `univ.image e` corresponds to the convolution over subsets of `univ : Finset (Fin k)` via `Finset.image e`
  (`Finset.powerset_image`-type bijection, `Finset.image_sdiff` with `e` injective)). The induction route is recommended.
* `eul_polK_perm`: `eul_polMap_image` with `j = k`, `e = σ` and `univ.image σ = univ` (`Finset.image_univ_equiv`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eul_polMap_image_sub {j k : ℕ} (f : MvPolynomial ι ℝ) {e : Fin k → Fin j} (he : Function.Injective e)
    (J : Finset (Fin k)) (w : Fin j → ι) : polMap j f (J.image e) w = polMap k f J (w ∘ e) := by
  have h := SPB.polMap_map_emb f e he J w
  rw [Finset.map_eq_image] at h
  exact h

theorem eul_polMap_image {j k : ℕ} (f : MvPolynomial ι ℝ) {e : Fin k → Fin j} (he : Function.Injective e)
    (w : Fin j → ι) : polMap j f (univ.image e) w = polK k f (w ∘ e) := by
  exact eul_polMap_image_sub f he univ w

theorem eul_polK_perm (k : ℕ) (f : MvPolynomial ι ℝ) (σ : Equiv.Perm (Fin k)) (x : Fin k → ι) :
    polK k f (x ∘ σ) = polK k f x := by
  have h := eul_polMap_image f σ.injective x
  rw [Finset.image_univ_equiv] at h
  exact h.symm

end GwExponent.Algebra

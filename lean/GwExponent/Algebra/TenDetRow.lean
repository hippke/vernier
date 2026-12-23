-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenOrthRow
import GwExponent.Algebra.LevGS
import GwExponent.Algebra.ValWalshOrth

/-!
# An orthonormal centred basis for a determinant row (package `TenDetRow`)

For `M` functions `a i` of `x_C` of degree `≤ k0` (constant term allowed) there are `R ≤ M` and an orthonormal,
null-centred family `v : Fin R → _` of functions of `x_C` of degree `≤ k0` (`OrthRow C k0 v`) with every `a i` in
`rowSpace v = span(1, v)`. So a determinant row with entries `F r 1, …, F r j` has row dimension `d ≤ j`
(DETQ: "det M, M_rc = any functions of x_(C_r) of degree ≤ k_0: d = j").
Source: DETQ.md sect. 1, Instances, first item; Lemma F8 ("take an orthonormal basis of W^c").

Proof plan. Put `a' i = fun x => a i x - mlExt (a i) 0` (centred parts). `lev_exists_orthonormal` (LevGS) gives
`R ≤ M`, `v` null-orthonormal with `span (range v) = span (range a')`.
* `a i ∈ rowSpace v`: `a i = (mlExt (a i) 0) • 1 + a' i` (`funext`, `ring`), `Submodule.add_mem`,
  `Submodule.smul_mem` of `one_mem_rowSpace`, and `a' i ∈ span (range a') = span (range v) ≤ rowSpace v`
  (`Submodule.span_mono (Set.subset_insert _ _)`).
* For each `r`, `v r ∈ span (range a')` (`Submodule.subset_span`, rewrite with the span equation). The three properties
  are closed under linear combinations, so prove them by `Submodule.span_induction` (or `lev_mem_span_iff`:
  `v r = ∑ cᵢ a'ᵢ`):
  - `DepOn C`: `span_depOn` (TenOrthRow); `a' i` depends only on `C` (`hdep i`, the constant is harmless).
  - centred: `mlExt` at `0` is linear (`lev_mlExt_lin`), `mlExt (a' i) 0 = 0` (`ten_mlExt_add`, `ten_mlExt_smul`,
    `ten_mlExt_const`, `ring`).
  - `DegLe k0`: `walsh` is linear in `f` (unfold `walsh`, `expect`; `Finset.sum_add_distrib`, `Finset.mul_sum`);
    `walsh (a' i) S = walsh (a i) S - mlExt (a i) 0 · walsh 1 S`; for `S.card > k0` we have `S ≠ ∅`, so
    `walsh 1 S = E₀ χ_S = 0` (product of independent centred signs: `mlExt_prod_of_depOn` with singleton blocks,
    or the Walsh orthogonality in `Walsh.lean`/`ValWalshOrth.lean`), and `walsh (a i) S = 0` by `hdeg i`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function of degree `≤ k0` has vanishing Walsh coefficients on all sets of size `> k0`. -/
private lemma tdr_walsh_zero_of_degLe {k0 : ℕ} {f : (ι → Bool) → ℝ} (h : DegLe k0 f) {S : Finset ι}
    (hS : k0 < S.card) : walsh f S = 0 := by
  unfold DegLe at h
  by_contra hne
  exact absurd (h S hne) (not_le.2 hS)

/-- Converse: vanishing Walsh coefficients above `k0` give degree `≤ k0`. -/
private lemma tdr_degLe_of_walsh {k0 : ℕ} {f : (ι → Bool) → ℝ}
    (h : ∀ S : Finset ι, k0 < S.card → walsh f S = 0) : DegLe k0 f := by
  unfold DegLe
  intro S hne
  by_contra hc
  exact hne (h S (not_le.1 hc))

theorem ten_det_row {C : Finset ι} {k0 M : ℕ} (a : Fin M → (ι → Bool) → ℝ) (hdep : ∀ i, DepOn C (a i))
    (hdeg : ∀ i, DegLe k0 (a i)) :
    ∃ (R : ℕ) (v : Fin R → (ι → Bool) → ℝ), R ≤ M ∧ OrthRow C k0 v ∧ ∀ i, a i ∈ rowSpace v := by
  -- constants c i = E₀ (a i); the centred parts a' i = a i - c i
  obtain ⟨c, hc⟩ : ∃ c : Fin M → ℝ, ∀ i, c i = mlExt (a i) 0 := ⟨fun i => mlExt (a i) 0, fun i => rfl⟩
  -- the centred parts have the three properties
  have hgen : ∀ i, DepOn C (fun x => a i x - c i) ∧ mlExt (fun x => a i x - c i) 0 = 0 ∧
      ∀ S : Finset ι, k0 < S.card → walsh (fun x => a i x - c i) S = 0 := by
    intro i
    have e : (fun x => a i x - c i) = fun x => a i x + (-c i) := by
      funext x
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro x x' h
      show a i x - c i = a i x' - c i
      rw [hdep i x x' h]
    · rw [e, ten_mlExt_add, ten_mlExt_const, hc i]
      ring
    · intro S hS
      have hSne : S ≠ ∅ := by
        rintro rfl
        simp at hS
      rw [e, walsh_add, walsh_const, if_neg hSne, tdr_walsh_zero_of_degLe (hdeg i) hS, add_zero]
  -- the three properties pass to the span (closure under sums and scalar multiples)
  have hspanprop : ∀ f ∈ Submodule.span ℝ (Set.range (fun i x => a i x - c i)),
      DepOn C f ∧ mlExt f 0 = 0 ∧ ∀ S : Finset ι, k0 < S.card → walsh f S = 0 := by
    intro f hf
    refine Submodule.span_induction
      (p := fun x _ => DepOn C x ∧ mlExt x 0 = 0 ∧ ∀ S : Finset ι, k0 < S.card → walsh x S = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      exact hgen i
    · refine ⟨fun x x' _ => rfl, ?_, fun S _ => ?_⟩
      · show mlExt (fun _ : ι → Bool => (0 : ℝ)) 0 = 0
        exact ten_mlExt_const 0 0
      · show walsh (fun _ : ι → Bool => (0 : ℝ)) S = 0
        rw [walsh_const]
        simp
    · rintro x y _ _ ⟨hxd, hxc, hxw⟩ ⟨hyd, hyc, hyw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p p' h
        show x p + y p = x p' + y p'
        rw [hxd p p' h, hyd p p' h]
      · show mlExt (fun z => x z + y z) 0 = 0
        rw [ten_mlExt_add, hxc, hyc, add_zero]
      · intro S hS
        show walsh (fun z => x z + y z) S = 0
        rw [walsh_add, hxw S hS, hyw S hS, add_zero]
    · rintro r x _ ⟨hxd, hxc, hxw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p p' h
        show r * x p = r * x p'
        rw [hxd p p' h]
      · show mlExt (fun z => r * x z) 0 = 0
        rw [ten_mlExt_smul, hxc, mul_zero]
      · intro S hS
        show walsh (fun z => r * x z) S = 0
        rw [walsh_smul, hxw S hS, mul_zero]
  -- orthonormal basis of the span of the centred parts (Gram-Schmidt)
  obtain ⟨R, v, hRM, hv, hspan⟩ := lev_exists_orthonormal (fun i x => a i x - c i)
  have hvspan : ∀ r, v r ∈ Submodule.span ℝ (Set.range (fun i x => a i x - c i)) := by
    intro r
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self r)
  refine ⟨R, v, hRM, ⟨hv, fun r => ⟨(hspanprop _ (hvspan r)).1, (hspanprop _ (hvspan r)).2.1,
    tdr_degLe_of_walsh (hspanprop _ (hvspan r)).2.2⟩⟩, fun i => ?_⟩
  -- a i = c i • 1 + a' i, and both summands lie in rowSpace v
  have hsub : (fun x => a i x - c i) ∈ rowSpace v := by
    have h1 : (fun x => a i x - c i) ∈ Submodule.span ℝ (Set.range v) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    unfold rowSpace
    exact Submodule.span_mono (Set.subset_insert _ _) h1
  have hfun : a i = c i • (fun _ : ι → Bool => (1 : ℝ)) + (fun x => a i x - c i) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  rw [hfun]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_rowSpace v)) hsub

end GwExponent.Algebra

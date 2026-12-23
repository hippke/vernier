-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: Bessel's inequality for multilinear forms, slot by slot

Statement `yg_mbessel`: for an orthonormal family `v : ι → ℝ^d` (finite `ι`) and every real `l`-linear form `Tm`,
`∑_{r : Fin l → ι} Tm(v_{r 1}, …, v_{r l})² ≤ mfrob2 Tm = ∑_{a : Fin l → Fin d} Tm(e_{a 1}, …, e_{a l})²`.
Source:, plan item 4 ("Bessel slot by slot", the `l`-linear version of `frob_bound` in
`Footprint/Discrete.lean`). Difficulty: medium (induction with `curryLeft`).

Proof plan.
* `yg_bessel_functional`: for a linear functional `φ : ℝ^d →ₗ[ℝ] ℝ`, `∑ₚ φ(vₚ)² ≤ ∑ₐ φ(eₐ)²`. Put
  `g := WithLp.toLp 2 (fun a => φ (EuclideanSpace.single a 1)) : Sp d`. Then `φ y = ⟪g, y⟫` for all `y`: expand
  `y = ∑ₐ y a • EuclideanSpace.single a 1` (`(EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y`, or `EuclideanSpace.sum_single`/
  `PiLp.ext`), `map_sum`, `map_smul`, `PiLp.inner_apply`. Bessel: `hv.sum_inner_products_le (x := g) (s := Finset.univ)`
  gives `∑ₚ ‖⟪vₚ, g⟫‖² ≤ ‖g‖²`; `real_inner_comm`, `Real.norm_eq_abs`, `sq_abs`, `EuclideanSpace.norm_sq_eq`
  (as `frob_bound`, Footprint/Discrete.lean lines 66-115).
* `yg_mbessel`: induction on `l` (generalising `Tm`).
  `l = 0`: both sides are the single term `Tm (Fin.elim0)²` (`Fintype.sum_unique`/`Finset.univ_unique`, the argument
  functions agree by `Subsingleton.elim`/`funext (Fin.elim0 ·)`); `le_of_eq`.
  `l + 1`: split `r = Fin.cons p r'` (`(Fin.consEquiv fun _ => ι).sum_comp` with `Fintype.sum_prod_type`; same for `a`):
  LHS `= ∑ₚ ∑_{r'} (Tm.curryLeft (v p)) (v ∘ r')²` (`ContinuousMultilinearMap.curryLeft_apply`, `Fin.cons_zero`,
  `Fin.cons_succ`, `funext` with `Fin.cases`). IH for `Tm.curryLeft (v p)` (a form on `Fin l`; the slot type
  `(fun _ => Sp d) i.succ` is definitionally `Sp d`):
  `≤ ∑ₚ ∑_{a'} Tm(cons (v p) (e ∘ a'))²`; exchange (`Finset.sum_comm`) and apply `yg_bessel_functional` to the linear
  functional `y ↦ Tm (Fin.cons y (e ∘ a'))` (`Tm.toMultilinearMap.toLinearMap (Fin.cons 0 (e ∘ a')) 0` with
  `Fin.update_cons_zero`, or build it by hand with `Tm.map_update_add`/`map_update_smul`):
  `≤ ∑_{a'} ∑_{a₀} Tm(cons e_{a₀} (e ∘ a'))² = mfrob2 Tm` (reverse the `consEquiv` reindexing).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- A linear functional on `ℝ^d` is the inner product with the vector of its values on the basis. -/
private lemma functional_eq_inner {d : ℕ} (φ : Sp d →ₗ[ℝ] ℝ) (y : Sp d) :
    φ y = inner ℝ (WithLp.toLp 2 (fun a : Fin d => φ (EuclideanSpace.single a (1 : ℝ))) : Sp d) y := by
  have hy : y = ∑ a : Fin d, y a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, map_smul, PiLp.inner_apply]

/-- Bessel for a linear functional and an orthonormal family. -/
theorem yg_bessel_functional {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → Sp d) (hv : Orthonormal ℝ v)
    (φ : Sp d →ₗ[ℝ] ℝ) :
    ∑ p, φ (v p) ^ 2 ≤ ∑ a : Fin d, φ (EuclideanSpace.single a (1 : ℝ)) ^ 2 := by
  set g : Sp d := WithLp.toLp 2 (fun a : Fin d => φ (EuclideanSpace.single a (1 : ℝ))) with hg
  have h1 := hv.sum_inner_products_le (x := g) (s := Finset.univ)
  have h3 : ‖g‖ ^ 2 = ∑ a : Fin d, φ (EuclideanSpace.single a (1 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hg, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ p, φ (v p) = inner ℝ (v p) g := fun p => by
    rw [functional_eq_inner φ (v p), real_inner_comm]
  simp only [Real.norm_eq_abs, sq_abs, ← h2] at h1
  rw [h3] at h1
  exact h1

/-- Bessel for `l`-linear forms: the Frobenius sum over an orthonormal family is at most `mfrob2`. -/
theorem yg_mbessel {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → Sp d) (hv : Orthonormal ℝ v) :
    ∀ (l : ℕ) (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ),
      ∑ r : Fin l → ι, (Tm (fun i => v (r i))) ^ 2 ≤ mfrob2 Tm := by
  intro l
  induction l with
  | zero =>
    intro Tm
    unfold mfrob2
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine le_of_eq ?_
    congr 2; exact funext (fun i => Fin.elim0 i)
  | succ l ih =>
    intro Tm
    unfold mfrob2
    -- reindex both sums by `Fin.cons`
    have hL : ∑ r : Fin (l + 1) → ι, (Tm (fun i => v (r i))) ^ 2
        = ∑ p : ι, ∑ r' : Fin l → ι,
            ((Tm.curryLeft (v p)) (fun i => v (r' i))) ^ 2 := by
      rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => ι)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r' _ => ?_
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]
    have hR : ∑ i : Fin (l + 1) → Fin d,
          (Tm (fun k => EuclideanSpace.single (i k) (1 : ℝ))) ^ 2
        = ∑ a' : Fin l → Fin d, ∑ a₀ : Fin d,
            (Tm (Fin.cons (EuclideanSpace.single a₀ (1 : ℝ))
              (fun k => EuclideanSpace.single (a' k) (1 : ℝ)))) ^ 2 := by
      rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => Fin d)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a₀ _ => ?_
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]
    rw [hL, hR]
    calc ∑ p : ι, ∑ r' : Fin l → ι, ((Tm.curryLeft (v p)) (fun i => v (r' i))) ^ 2
        ≤ ∑ p : ι, ∑ a' : Fin l → Fin d,
            (Tm (Fin.cons (v p) (fun k => EuclideanSpace.single (a' k) (1 : ℝ)))) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine (ih (Tm.curryLeft (v p))).trans (le_of_eq ?_)
          unfold mfrob2
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [ContinuousMultilinearMap.curryLeft_apply]
      _ = ∑ a' : Fin l → Fin d, ∑ p : ι,
            (Tm (Fin.cons (v p) (fun k => EuclideanSpace.single (a' k) (1 : ℝ)))) ^ 2 :=
          Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun a' _ => ?_
          let m : (i : Fin (l + 1)) → Sp d :=
            Fin.cons (0 : Sp d) (fun k => EuclideanSpace.single (a' k) (1 : ℝ))
          have key := yg_bessel_functional v hv
            (Tm.toMultilinearMap.toLinearMap m 0)
          simpa [m, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero] using key

end GwExponent.Algebra

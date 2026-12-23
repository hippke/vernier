-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeProj
import GwExponent.Algebra.TreeContr
import GwExponent.Algebra.SpineWords
import GwExponent.Algebra.TreeHS

/-!
# Node charges of a fixed tree (package `TreeNodeMass`, TREE Lemma 2.1 (i))

For a node with `f` free rows and ONZ basis `ψ t`, `nodeHS ψ y t = ∑_a ‖ι* ψ_a‖²` (contraction of the free rows,
words `Fin.append u v`):
* `nodeHS_frame_one/two`: `E_θ nodeHS ≤ K s` from `FrameBound μ f K`: the charge is the dimension, never a Tucker span.
* `nodeHS_bound_one/two`: `‖ι* x‖² ≤ nodeHS · ‖x‖²` for `x ∈ span ψ t` (operator norm `≤` HS norm, the isometric gauge).
* `nodeHS_nonneg`.

Proof plan. As `hs_frame`/`hs_bound` (TreeHS) with `Fin.append` in place of `catW` (or rewrite with `catW_rfl`):
`eθ` of sums, `FrameBound` per slice `fun u => ψ_a (Fin.append u v)`, `tNormSq_append`, `tNormSq_le_one_of_onz`;
`onz_expand`, Cauchy-Schwarz per `v`, `onz_coef_sq_le`. The `.one`/`.two` cases differ only in the child word type.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A squared norm of a coefficient tensor is nonnegative. -/
private lemma tNormSq_nonneg_aux {α : Type*} [Fintype α] [DecidableEq α] (S : (α → ι) → ℝ) :
    0 ≤ tNormSq S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- At the identity size, `contr` is the direct sum over the free rows (`catW rfl = Fin.append`). -/
private lemma contr_rfl_apply {f k1 : ℕ} (y : ι → ℝ) (T : (Fin (f + k1) → ι) → ℝ) :
    contr (rfl : f + k1 = f + k1) y T = fun v => ∑ u : Fin f → ι, T (Fin.append u v) * ∏ i, y (u i) := by
  funext v
  simp only [contr, catW_rfl]

/-- The node charge of a case-1 node is the HS charge of `id` on the free-row contraction (`splitHS`). -/
private lemma one_nodeHS_eq {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ)
    (tag f : ℕ) (c : TShape) :
    nodeHS ψ y (.one tag f c) =
      splitHS (rfl : f + c.rows = f + c.rows) y LinearMap.id (ψ (.one tag f c)) := by
  unfold nodeHS splitHS
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [contr_rfl_apply]
  rfl

/-- The node charge of a case-2 node is the HS charge of `id` on the free-row contraction (`splitHS`). -/
private lemma two_nodeHS_eq {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ)
    (tag f : ℕ) (c1 c2 : TShape) :
    nodeHS ψ y (.two tag f c1 c2) =
      splitHS (rfl : f + (c1.rows + c2.rows) = f + (c1.rows + c2.rows)) y LinearMap.id
        (ψ (.two tag f c1 c2)) := by
  unfold nodeHS splitHS
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [contr_rfl_apply]
  rfl

theorem nodeHS_nonneg {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) (t : TShape) : 0 ≤ nodeHS ψ y t := by
  cases t with
  | leaf tag k => simp only [nodeHS, le_refl]
  | one tag f c =>
    simp only [nodeHS]
    exact Finset.sum_nonneg fun a _ => tNormSq_nonneg_aux _
  | two tag f c1 c2 =>
    simp only [nodeHS]
    exact Finset.sum_nonneg fun a _ => tNormSq_nonneg_aux _

theorem nodeHS_frame_one {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (tag f : ℕ) (c : TShape) (hF : FrameBound μ f K)
    (hψ : IsONZ (ψ (.one tag f c))) :
    eθ (fun θ => nodeHS ψ (μ θ) (.one tag f c)) ≤ K * s := by
  have h1 := hs_frame μ (rfl : f + c.rows = f + c.rows) hF LinearMap.id (ψ (.one tag f c))
  have h2 : eθ (fun θ => nodeHS ψ (μ θ) (.one tag f c)) =
      eθ (fun θ => splitHS (rfl : f + c.rows = f + c.rows) (μ θ) LinearMap.id (ψ (.one tag f c))) := by
    simp only [one_nodeHS_eq]
  have hs : ∑ a, tNormSq (id (ψ (.one tag f c) a)) ≤ s := by
    calc ∑ a, tNormSq (id (ψ (.one tag f c) a))
        ≤ ∑ _a : Fin s, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => tNormSq_le_one_of_onz hψ a
      _ = s := by simp
  rw [h2]
  exact h1.trans (mul_le_mul_of_nonneg_left hs hK)

theorem nodeHS_frame_two {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (tag f : ℕ) (c1 c2 : TShape) (hF : FrameBound μ f K)
    (hψ : IsONZ (ψ (.two tag f c1 c2))) :
    eθ (fun θ => nodeHS ψ (μ θ) (.two tag f c1 c2)) ≤ K * s := by
  have h1 := hs_frame μ (rfl : f + (c1.rows + c2.rows) = f + (c1.rows + c2.rows)) hF LinearMap.id
    (ψ (.two tag f c1 c2))
  have h2 : eθ (fun θ => nodeHS ψ (μ θ) (.two tag f c1 c2)) =
      eθ (fun θ => splitHS (rfl : f + (c1.rows + c2.rows) = f + (c1.rows + c2.rows)) (μ θ) LinearMap.id
        (ψ (.two tag f c1 c2))) := by
    simp only [two_nodeHS_eq]
  have hs : ∑ a, tNormSq (id (ψ (.two tag f c1 c2) a)) ≤ s := by
    calc ∑ a, tNormSq (id (ψ (.two tag f c1 c2) a))
        ≤ ∑ _a : Fin s, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => tNormSq_le_one_of_onz hψ a
      _ = s := by simp
  rw [h2]
  exact h1.trans (mul_le_mul_of_nonneg_left hs hK)

theorem nodeHS_bound_one {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (tag f : ℕ) (c : TShape)
    (hψ : IsONZ (ψ (.one tag f c))) (y : ι → ℝ) {x : (Fin (f + c.rows) → ι) → ℝ}
    (hx : InSpanG (ψ (.one tag f c)) x) :
    tNormSq (fun v : Fin c.rows → ι => ∑ u : Fin f → ι, x (Fin.append u v) * ∏ i, y (u i)) ≤
      nodeHS ψ y (.one tag f c) * tNormSq x := by
  have key := hs_bound (f := f) (k1 := c.rows) (k := f + c.rows) rfl y LinearMap.id hψ hx
  rw [contr_rfl_apply] at key
  rw [one_nodeHS_eq]
  exact key

theorem nodeHS_bound_two {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (tag f : ℕ) (c1 c2 : TShape)
    (hψ : IsONZ (ψ (.two tag f c1 c2))) (y : ι → ℝ) {x : (Fin (f + (c1.rows + c2.rows)) → ι) → ℝ}
    (hx : InSpanG (ψ (.two tag f c1 c2)) x) :
    tNormSq (fun v : Fin (c1.rows + c2.rows) → ι => ∑ u : Fin f → ι, x (Fin.append u v) * ∏ i, y (u i)) ≤
      nodeHS ψ y (.two tag f c1 c2) * tNormSq x := by
  have key := hs_bound (f := f) (k1 := c1.rows + c2.rows) (k := f + (c1.rows + c2.rows)) rfl y LinearMap.id
    hψ hx
  rw [contr_rfl_apply] at key
  rw [two_nodeHS_eq]
  exact key

end GwExponent.Algebra

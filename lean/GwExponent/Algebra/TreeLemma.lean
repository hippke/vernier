-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeNodeMass
import GwExponent.Algebra.TreeProd2

/-!
# The tree lemma, pointwise (package `TreeLemma`, TREE Lemma 2.1 (ii) for binary trees)

For a binary tree shape `t` with nested node spaces (`TNested V t`) and ONZ bases (`TBasis V ψ t`), every `x` in the
root space satisfies `|⟨x, y^{⊗rows}⟩| ≤ ‖x‖ · tGain ψ y hh t` (`∑ y² ≤ hh²`): the product over the nodes of
`min (√HS, hh^f)` and over the leaves of `min (‖P_V y^{⊗k}‖, hh^k)`. Internal contractions cost nothing; the spans of
the relative pieces (contexts) never enter.

Proof plan. Induction on `t`, statement generalised over `x`. Leaf: `resp_le_beta` and `tEval_sq_le` (SpineWords)
give both arms of the `min` (`le_min`, `abs_le_of_sq_le`…). `.one`: `x ∈ span ψ t`; `tEval_append`: `tEval x y =
tEval (ι* x) y` with `ι* x (v) = ∑_u x(u ++ v) ∏ y(u)`; nesting: `ι* x ∈ span V c` (substitute `x = ∑ c_a ψ_a`, each
`ψ_a ∈ span V t ⊆ H_f ⊗ span V c`); IH for `c`; `nodeHS_bound_one` and `tNormSq_contr_le`-type bound (`hh^f`)
for `‖ι* x‖ ≤ min (√HS, hh^f) ‖x‖`. `.two`: `ι* x ∈ InSpan2 (V c1) (V c2)`; `resp_prod2` with bases `ψ c1`, `ψ c2`
and `√betaSq (ψ c_i) ≤ tGain c_i` from the IH via `beta_le_of_resp`; then as `.one`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `contr` at the identity size is the direct sum over the free rows. -/
private lemma contr_rfl_eq {f k1 : ℕ} (y : ι → ℝ) (x : (Fin (f + k1) → ι) → ℝ) :
    contr (rfl : f + k1 = f + k1) y x = fun v => ∑ u : Fin f → ι, x (Fin.append u v) * ∏ i, y (u i) := by
  funext v
  simp only [contr, catW_rfl]

/-- `|⟨z, y^{⊗n}⟩| ≤ ‖z‖ hh^n` when `∑ y² ≤ hh²`. -/
private lemma abs_tEval_le_sqrt_mul {n : ℕ} (z : (Fin n → ι) → ℝ) {y : ι → ℝ} {hh : ℝ} (hhh : 0 ≤ hh)
    (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) : |tEval z y| ≤ Real.sqrt (tNormSq z) * hh ^ n := by
  have hz : 0 ≤ tNormSq z := Finset.sum_nonneg fun w _ => sq_nonneg _
  calc |tEval z y| = Real.sqrt (tEval z y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (tNormSq z * (hh ^ 2) ^ n) := Real.sqrt_le_sqrt (tEval_sq_le z hy)
    _ = Real.sqrt (tNormSq z) * Real.sqrt ((hh ^ n) ^ 2) := by
        rw [Real.sqrt_mul hz, pow_right_comm hh 2 n]
    _ = Real.sqrt (tNormSq z) * hh ^ n := by rw [Real.sqrt_sq (pow_nonneg hhh n)]

/-- Node factor: the free-row contraction of `x` has norm at most `min (√HS, hh^f) ‖x‖`
when its squared norm is at most `HS ‖x‖²`. -/
private lemma sqrt_tNormSq_contr_le {f k1 : ℕ} {y : ι → ℝ} {hh : ℝ} (hhh : 0 ≤ hh)
    (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) (x : (Fin (f + k1) → ι) → ℝ) {HS : ℝ} (hHS0 : 0 ≤ HS)
    (hHS : tNormSq (contr (rfl : f + k1 = f + k1) y x) ≤ HS * tNormSq x) :
    Real.sqrt (tNormSq (contr (rfl : f + k1 = f + k1) y x)) ≤
      min (Real.sqrt HS) (hh ^ f) * Real.sqrt (tNormSq x) := by
  have hC := tNormSq_contr_le (rfl : f + k1 = f + k1) hy x
  have hpow : (hh ^ f) ^ 2 = (hh ^ 2) ^ f := pow_right_comm hh f 2
  rcases le_total (Real.sqrt HS) (hh ^ f) with h | h
  · rw [min_eq_left h]
    calc Real.sqrt (tNormSq (contr (rfl : f + k1 = f + k1) y x))
        ≤ Real.sqrt (HS * tNormSq x) := Real.sqrt_le_sqrt hHS
      _ = Real.sqrt HS * Real.sqrt (tNormSq x) := Real.sqrt_mul hHS0 _
  · rw [min_eq_right h]
    calc Real.sqrt (tNormSq (contr (rfl : f + k1 = f + k1) y x))
        ≤ Real.sqrt ((hh ^ 2) ^ f * tNormSq x) := Real.sqrt_le_sqrt hC
      _ = Real.sqrt ((hh ^ f) ^ 2 * tNormSq x) := by rw [hpow]
      _ = Real.sqrt ((hh ^ f) ^ 2) * Real.sqrt (tNormSq x) := Real.sqrt_mul (sq_nonneg _) _
      _ = hh ^ f * Real.sqrt (tNormSq x) := by rw [Real.sqrt_sq (pow_nonneg hhh f)]

/-- Nonnegativity of the tree gain (for `hh ≥ 0`). -/
private lemma tGain_nonneg' {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) {hh : ℝ}
    (hhh : 0 ≤ hh) (t : TShape) : 0 ≤ tGain ψ y hh t := by
  induction t with
  | leaf tag k => exact le_min (Real.sqrt_nonneg _) (pow_nonneg hhh _)
  | one tag f c ih =>
    exact mul_nonneg (le_min (Real.sqrt_nonneg _) (pow_nonneg hhh _)) ih
  | two tag f c1 c2 ih1 ih2 =>
    exact mul_nonneg (le_min (Real.sqrt_nonneg _) (pow_nonneg hhh _)) (mul_nonneg ih1 ih2)

/-- The components of `TBasis` at the root of any shape. -/
private lemma tBasis_parts {s : ℕ} {V ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ} (t : TShape)
    (hB : TBasis V ψ t) :
    IsONZ (ψ t) ∧ (∀ a, InSpanG (V t) (ψ t a)) ∧ ∀ g, InSpanG (ψ t) (V t g) := by
  cases t with
  | leaf tag k => exact hB
  | one tag f c => exact hB.1
  | two tag f c1 c2 => exact hB.1

/-- A one-child node: `x ∈ H_f ⊗ span G` in the explicit form used by `contr_inSpan1`. -/
private lemma split1_of_span {s f k1 : ℕ} {W : Fin s → (Fin (f + k1) → ι) → ℝ}
    {G : Fin s → (Fin k1 → ι) → ℝ}
    (hW : ∀ g, ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v, W g (Fin.append u v) = ∑ g', Q g' u * G g' v)
    {x : (Fin (f + k1) → ι) → ℝ} (hx : InSpanG W x) :
    ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v, x (Fin.append u v) = ∑ g, Q g u * G g v := by
  obtain ⟨c, hc⟩ := hx
  choose Qw hQw using hW
  refine ⟨fun g u => ∑ a, c a * Qw a g u, fun u v => ?_⟩
  rw [hc]
  simp only [hQw, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- A two-child node: `x ∈ H_f ⊗ span G1 ⊗ span G2` in the explicit form used by `contr_inSpan2`. -/
private lemma split2_of_span {s f k1 k2 : ℕ} {W : Fin s → (Fin (f + (k1 + k2)) → ι) → ℝ}
    {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ}
    (hW : ∀ g, ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
      W g (Fin.append u (Fin.append v1 v2)) = ∑ g1, ∑ g2, Q g1 g2 u * G1 g1 v1 * G2 g2 v2)
    {x : (Fin (f + (k1 + k2)) → ι) → ℝ} (hx : InSpanG W x) :
    ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
      x (Fin.append u (Fin.append v1 v2)) = ∑ g1, ∑ g2, Q g1 g2 u * G1 g1 v1 * G2 g2 v2 := by
  obtain ⟨c, hc⟩ := hx
  choose Qw hQw using hW
  refine ⟨fun g1 g2 u => ∑ a, c a * Qw a g1 g2 u, fun u v1 v2 => ?_⟩
  rw [hc]
  simp only [hQw, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g2 _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- One-child node step: the free-row contraction of `x` lies in `span G`, the child bound `Tc`
applies to it, and the node factor `min (√HS, hh^f)` bounds its norm. -/
private lemma one_node_step {s f k1 : ℕ} {W : Fin s → (Fin (f + k1) → ι) → ℝ}
    {Gc : Fin s → (Fin k1 → ι) → ℝ} {ψt : Fin s → (Fin (f + k1) → ι) → ℝ} {y : ι → ℝ} {hh : ℝ}
    (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2)
    (hNV : ∀ g, ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v, W g (Fin.append u v) = ∑ g', Q g' u * Gc g' v)
    (hBt : ∀ g, InSpanG ψt (W g)) {Tc HS : ℝ} (hTc : 0 ≤ Tc) (hHS0 : 0 ≤ HS)
    (hHSb : ∀ {x : (Fin (f + k1) → ι) → ℝ}, InSpanG ψt x →
      tNormSq (fun v : Fin k1 → ι => ∑ u : Fin f → ι, x (Fin.append u v) * ∏ i, y (u i)) ≤ HS * tNormSq x)
    (hIH : ∀ z : (Fin k1 → ι) → ℝ, InSpanG Gc z → |tEval z y| ≤ Real.sqrt (tNormSq z) * Tc)
    {x : (Fin (f + k1) → ι) → ℝ} (hx : InSpanG W x) :
    |tEval x y| ≤ Real.sqrt (tNormSq x) * (min (Real.sqrt HS) (hh ^ f) * Tc) := by
  have hspan : InSpanG Gc (contr (rfl : f + k1 = f + k1) y x) := by
    obtain ⟨Q, hQ⟩ := split1_of_span hNV hx
    exact contr_inSpan1 rfl y ⟨Q, hQ⟩
  have h1 := hIH _ hspan
  rw [tEval_contr (rfl : f + k1 = f + k1) y x] at h1
  have hnode := sqrt_tNormSq_contr_le hhh hy x (HS := HS) hHS0
    (by rw [contr_rfl_eq]; exact hHSb (inSpanG_trans hBt hx))
  calc |tEval x y| ≤ Real.sqrt (tNormSq (contr (rfl : f + k1 = f + k1) y x)) * Tc := h1
    _ ≤ (min (Real.sqrt HS) (hh ^ f) * Real.sqrt (tNormSq x)) * Tc := mul_le_mul_of_nonneg_right hnode hTc
    _ = Real.sqrt (tNormSq x) * (min (Real.sqrt HS) (hh ^ f) * Tc) := by ring

/-- Two-child node step: `resp_prod2` on the free-row contraction, with the child responses
`√betaSq ≤ T_i`, and the node factor `min (√HS, hh^f)`. -/
private lemma two_node_step {s f k1 k2 : ℕ} {W : Fin s → (Fin (f + (k1 + k2)) → ι) → ℝ}
    {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ}
    {ψt : Fin s → (Fin (f + (k1 + k2)) → ι) → ℝ}
    {ψ1 : Fin s → (Fin k1 → ι) → ℝ} {ψ2 : Fin s → (Fin k2 → ι) → ℝ} {y : ι → ℝ} {hh : ℝ}
    (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) (hON1 : IsONZ ψ1) (hON2 : IsONZ ψ2)
    (hBk1 : ∀ g, InSpanG ψ1 (G1 g)) (hBk2 : ∀ g, InSpanG ψ2 (G2 g))
    (hNV : ∀ g, ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
      W g (Fin.append u (Fin.append v1 v2)) = ∑ g1, ∑ g2, Q g1 g2 u * G1 g1 v1 * G2 g2 v2)
    (hBt : ∀ g, InSpanG ψt (W g)) {T1 T2 HS : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hHS0 : 0 ≤ HS)
    (hβ1 : Real.sqrt (betaSq ψ1 y) ≤ T1) (hβ2 : Real.sqrt (betaSq ψ2 y) ≤ T2)
    (hHSb : ∀ {x : (Fin (f + (k1 + k2)) → ι) → ℝ}, InSpanG ψt x →
      tNormSq (fun v : Fin (k1 + k2) → ι => ∑ u : Fin f → ι, x (Fin.append u v) * ∏ i, y (u i)) ≤
        HS * tNormSq x)
    {x : (Fin (f + (k1 + k2)) → ι) → ℝ} (hx : InSpanG W x) :
    |tEval x y| ≤ Real.sqrt (tNormSq x) * (min (Real.sqrt HS) (hh ^ f) * (T1 * T2)) := by
  have hspan : InSpan2 G1 G2 (contr (rfl : f + (k1 + k2) = f + (k1 + k2)) y x) := by
    obtain ⟨Q, hQ⟩ := split2_of_span hNV hx
    exact contr_inSpan2 rfl y ⟨Q, hQ⟩
  have hres := resp_prod2 hON1 hON2 hBk1 hBk2 hspan y
  rw [tEval_contr (rfl : f + (k1 + k2) = f + (k1 + k2)) y x] at hres
  have hnode := sqrt_tNormSq_contr_le hhh hy x (HS := HS) hHS0
    (by rw [contr_rfl_eq]; exact hHSb (inSpanG_trans hBt hx))
  calc |tEval x y|
      ≤ Real.sqrt (tNormSq (contr (rfl : f + (k1 + k2) = f + (k1 + k2)) y x)) *
        Real.sqrt (betaSq ψ1 y) * Real.sqrt (betaSq ψ2 y) := hres
    _ ≤ Real.sqrt (tNormSq (contr (rfl : f + (k1 + k2) = f + (k1 + k2)) y x)) * T1 * T2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hβ1 (Real.sqrt_nonneg _)) hβ2 (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) hT1)
    _ ≤ (min (Real.sqrt HS) (hh ^ f) * Real.sqrt (tNormSq x)) * T1 * T2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnode hT1) hT2
    _ = Real.sqrt (tNormSq x) * (min (Real.sqrt HS) (hh ^ f) * (T1 * T2)) := by ring

/-- Pointwise tree lemma, induction on the shape (statement generalised over the vector `x`). -/
private theorem tree_lemma_aux {s : ℕ} (V ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ)
    {hh : ℝ} (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) (t : TShape) :
    TNested V t → TBasis V ψ t → ∀ {x : (Fin t.rows → ι) → ℝ}, InSpanG (V t) x →
      |tEval x y| ≤ Real.sqrt (tNormSq x) * tGain ψ y hh t := by
  induction t with
  | leaf tag k =>
    intro _ hB x hx
    obtain ⟨hON, _, hBk⟩ := tBasis_parts (.leaf tag k) hB
    show |tEval x y| ≤ Real.sqrt (tNormSq x) *
      min (Real.sqrt (betaSq (ψ (.leaf tag k)) y)) (hh ^ k)
    rcases le_total (Real.sqrt (betaSq (ψ (.leaf tag k)) y)) (hh ^ k) with h | h
    · rw [min_eq_left h]
      exact resp_le_beta hON (inSpanG_trans hBk hx) y
    · rw [min_eq_right h]
      exact abs_tEval_le_sqrt_mul x hhh hy
  | one tag f c ih =>
    rintro ⟨hNV, hNc⟩ ⟨⟨hON, _, hBt⟩, hBc⟩ x hx
    exact one_node_step (f := f) (k1 := c.rows) (W := V (.one tag f c)) (Gc := V c)
      (ψt := ψ (.one tag f c)) (y := y) (hh := hh) hhh hy hNV hBt
      (Tc := tGain ψ y hh c) (HS := nodeHS ψ y (.one tag f c)) (tGain_nonneg' ψ y hhh c)
      (nodeHS_nonneg ψ y _) (fun hx' => nodeHS_bound_one ψ tag f c hON y hx')
      (fun z hz => ih hNc hBc hz) hx
  | two tag f c1 c2 ih1 ih2 =>
    rintro ⟨hNV, hN1, hN2⟩ ⟨⟨hON, _, hBt⟩, hB1, hB2⟩ x hx
    obtain ⟨hON1, hSp1, hBk1⟩ := tBasis_parts c1 hB1
    obtain ⟨hON2, hSp2, hBk2⟩ := tBasis_parts c2 hB2
    have hβ1 : Real.sqrt (betaSq (ψ c1) y) ≤ tGain ψ y hh c1 := by
      apply beta_le_of_resp hON1 (tGain_nonneg' ψ y hhh c1)
      intro w hw
      exact (ih1 hN1 hB1 (inSpanG_trans hSp1 hw)).trans_eq (mul_comm _ _)
    have hβ2 : Real.sqrt (betaSq (ψ c2) y) ≤ tGain ψ y hh c2 := by
      apply beta_le_of_resp hON2 (tGain_nonneg' ψ y hhh c2)
      intro w hw
      exact (ih2 hN2 hB2 (inSpanG_trans hSp2 hw)).trans_eq (mul_comm _ _)
    exact two_node_step (f := f) (k1 := c1.rows) (k2 := c2.rows) (W := V (.two tag f c1 c2))
      (G1 := V c1) (G2 := V c2) (ψt := ψ (.two tag f c1 c2)) (ψ1 := ψ c1) (ψ2 := ψ c2)
      (y := y) (hh := hh) hhh hy hON1 hON2 hBk1 hBk2 hNV hBt
      (T1 := tGain ψ y hh c1) (T2 := tGain ψ y hh c2) (HS := nodeHS ψ y (.two tag f c1 c2))
      (tGain_nonneg' ψ y hhh c1) (tGain_nonneg' ψ y hhh c2) (nodeHS_nonneg ψ y _) hβ1 hβ2
      (fun hx' => nodeHS_bound_two ψ tag f c1 c2 hON y hx') hx

theorem tree_lemma_pointwise {s : ℕ} (V ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (t : TShape) (hN : TNested V t)
    (hB : TBasis V ψ t) {y : ι → ℝ} {hh : ℝ} (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2)
    {x : (Fin t.rows → ι) → ℝ} (hx : InSpanG (V t) x) :
    |tEval x y| ≤ Real.sqrt (tNormSq x) * tGain ψ y hh t := by
  exact tree_lemma_aux V ψ y hhh hy t hN hB hx

end GwExponent.Algebra

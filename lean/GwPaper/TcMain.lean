-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TbMain
import PruneTree.Random
import GwPaper.TcWindow
import GwPaper.TcLineage
import GwPaper.TcElem
import GwPaper.TcOctAbs
import GwPaper.TcOctSupp
import GwPaper.TcEllSum
import GwPaper.TcEllMem
import GwPaper.TcEllCover
import GwPaper.TcIntCount
import GwPaper.TcWinCount
import GwPaper.TcFiber
import GwPaper.TcRectCount
import GwPaper.TcDefs
import GwPaper.TcCellImage
import GwPaper.TcCellBox
import GwPaper.TcParityCount
import GwPaper.TcRuleT
import GwPaper.TcPad
import GwPaper.TcLineageBcc
import GwPaper.TcSuppImage
import GwPaper.TcEllCount

/-!
# Tc: lineage through child maps and bank counts (interface of sub-part Tc, group Ct)

Paper ("enclosing every source's nearest-template lineage inside each child map") and (union bound
over every final-bank template reachable by the executor: the bank counts `NB_k`).
Sources: `src/bank/children.c` (header: `minkowski_ellipsoid`, `rect_window`, `exact_cell`),
`planner_shapes._stage_box_count` (rectangular and parity-lattice counts), `twins_bank.py`, R8 §5.2 window rule.

Statements:
* `tc_window`: rule templates `σ_k = u_k + L_k(cellIdx(θ - u_k))` of two stages differ by an element of `F_k - F_{k+1}`,
  so any window containing `F_k - F_{k+1}` contains `σ_{k+1} - σ_k`, for every shift and every source;
* `tc_lineage` (headline 1): banks containing the rule templates and child maps containing the window around each
  parent make the rule chain an `IsRChain` for every outcome (the `hc` hypothesis of `GwReach.design_guarantee`);
* `tc_slab`: support-function (separating-axis) slabs enclose `P - C` (`exact_cell`);
* `tc_truncOct_support`: `toSupp` is the support function bound of `truncOct`;
* `tc_ellipsoid_sum`: Minkowski sum of two ellipsoids (support form) lies in the outer ellipsoid with parameter
  `t > 0` (`minkowski_ellipsoid`);
* `tc_rect_window`, `tc_window_count`: 1-d grids, the window `|f' - f| ≤ (δ₀ + δ₁)/2` and its child count
  `⌊(δ₀ + δ₁)/δ₁⌋ + 1` (R8's `512 = 4·4·32`);
* `tc_rect_count` (headline 2): shifted upper-triangular lattice points in a box, for every shift;
* `tc_parity_count` (headline 3): shifted A3* lattice points in a box (Voronoi packing bound), for every shift.
Proof plans: the design notes of part Tc; packages (2026-12-23): each statement is the package theorem `<name>_aux`
(`TcWindow`, `TcLineage`, `TcElem`, `TcOctSupp`, `TcEllSum`, `TcEllMem`, `TcWinCount`, `TcRectCount`, `TcParityCount`), so
every proof here is `exact <name>_aux ...`. Extra Tc theorems for `TfMain` (not restated here):
`tc_ruleT_eq`, `tc_lineage_bcc`, `tc_pad_contains`, `tc_toSupp_le_sqrt`, `tc_minkowski_window`, `tc_truncOct_ellip`,
`tc_ellipsoid_count` .
-/

open MeasureTheory Real Finset PruneTree
open scoped ENNReal

namespace GwPaper.Ct

section Window

variable {ι G : Type*} [AddCommGroup ι] [AddCommGroup G]

/-- The rule templates of one source on two shifted lattices differ by an element of any window that contains the
difference set of the two rule cells. -/
theorem tc_window (L0 L1 : ι →+ G) (F0 F1 : Set G) (hF0 : GwReach.IsFundCell L0 F0)
    (hF1 : GwReach.IsFundCell L1 F1) (W : Set G) (hW : ∀ a ∈ F0, ∀ b ∈ F1, a - b ∈ W) (θ u0 u1 : G) :
    (u1 + L1 (GwReach.cellIdx hF1 (θ - u1))) - (u0 + L0 (GwReach.cellIdx hF0 (θ - u0))) ∈ W := by
  exact tc_window_aux L0 L1 F0 F1 hF0 hF1 W hW θ u0 u1

/-- **Headline 1 (Tc): lineage.** Stage lattices `L k`, rule cells `F k`, shift components `sh k : U → G`; the rule
template of source `θ` at stage `k` is `sh k u + L k (cellIdx (θ - sh k u))`. If every bank contains the rule templates
(for the sources considered) and every child map of a bank template `p` contains the bank templates `q` with
`q - p ∈ W k`, where `W k ⊇ F k - F (k+1)`, then the rule chain is a child chain in every outcome. -/
theorem tc_lineage {U N : Type*} (P : RSearch (U × N) G) (K : ℕ) (L : ℕ → ι →+ G) (F : ℕ → Set G)
    (hF : ∀ k, GwReach.IsFundCell (L k) (F k)) (sh : ℕ → U → G) (W : ℕ → Set G)
    (hW : ∀ k < K, ∀ a ∈ F k, ∀ b ∈ F (k + 1), a - b ∈ W k) (θ : G)
    (hbank : ∀ k ≤ K, ∀ u n, sh k u + L k (GwReach.cellIdx (hF k) (θ - sh k u)) ∈ P.bank k (u, n))
    (hch : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), ∀ q ∈ P.bank (k + 1) (u, n), q - p ∈ W k →
      q ∈ P.ch k (u, n) p) :
    ∀ u n, IsRChain P (fun k ω => sh k ω.1 + L k (GwReach.cellIdx (hF k) (θ - sh k ω.1))) K (u, n) := by
  exact tc_lineage_aux P K L F hF sh W hW θ hbank hch

end Window

/-- Separating-axis slabs: support bounds of `P` and `C` in direction `a` bound `P - C`. -/
theorem tc_slab (P C : Set (Fin 3 → ℝ)) (a : Fin 3 → ℝ) (hP hC : ℝ)
    (hPa : ∀ x ∈ P, |∑ i, a i * x i| ≤ hP) (hCa : ∀ y ∈ C, |∑ i, a i * y i| ≤ hC) :
    ∀ x ∈ P, ∀ y ∈ C, |∑ i, a i * (x i - y i)| ≤ hP + hC := by
  exact tc_slab_aux P C a hP hC hPa hCa

theorem tc_truncOct_support (g x : Fin 3 → ℝ) (hx : x ∈ truncOct) : |∑ i, g i * x i| ≤ toSupp g := by
  exact tc_truncOct_support_aux g x hx

/-- Outer ellipsoid of a Minkowski sum, support form: `z ∈ E(Q)` iff `⟨a, z⟩² ≤ aᵀ Q a` for all `a`. -/
theorem tc_ellipsoid_sum (Q1 Q2 : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ)
    (hx : ∀ a : Fin 3 → ℝ, (∑ i, a i * x i) ^ 2 ≤ qform Q1 a)
    (hy : ∀ a : Fin 3 → ℝ, (∑ i, a i * y i) ^ 2 ≤ qform Q2 a) (t : ℝ) (ht : 0 < t) :
    ∀ a : Fin 3 → ℝ, (∑ i, a i * (x i + y i)) ^ 2 ≤ qform ((1 + 1 / t) • Q1 + (1 + t) • Q2) a := by
  exact tc_ellipsoid_sum_aux Q1 Q2 x y hx hy t ht

/-- Support form and inverse form of ellipsoid membership agree for positive definite `Q`. -/
theorem tc_ellipsoid_mem (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosDef) (z : Fin 3 → ℝ) :
    (∀ a : Fin 3 → ℝ, (∑ i, a i * z i) ^ 2 ≤ qform Q a) ↔ qform Q⁻¹ z ≤ 1 := by
  exact tc_ellipsoid_mem_aux Q hQ z

/-- 1-d rectangular window (R8 §5.2, `rect_window`): rule offsets in `[-δ₀/2, δ₀/2)` and `[-δ₁/2, δ₁/2)` differ by
at most `(δ₀ + δ₁)/2`. -/
theorem tc_rect_window (δ0 δ1 a b : ℝ) (ha : a ∈ Set.Ico (-(δ0 / 2)) (δ0 / 2))
    (hb : b ∈ Set.Ico (-(δ1 / 2)) (δ1 / 2)) : |a - b| ≤ (δ0 + δ1) / 2 := by
  exact tc_rect_window_aux δ0 δ1 a b ha hb

/-- Child count of a 1-d window of half-width `(δ₀ + δ₁)/2` on a grid of spacing `δ₁` (any shift `s`): at most
`⌊(δ₀ + δ₁)/δ₁⌋ + 1` grid points. -/
theorem tc_window_count (δ0 δ1 x s : ℝ) (h0 : 0 < δ0) (h1 : 0 < δ1) (S : Finset ℤ)
    (hS : ∀ j ∈ S, |s + j * δ1 - x| ≤ (δ0 + δ1) / 2) : S.card ≤ ⌊(δ0 + δ1) / δ1⌋₊ + 1 := by
  exact tc_window_count_aux δ0 δ1 x s h0 h1 S hS

/-- **Headline 2 (Tc): rectangular banks.** Points `O + A (c + s)`, `c ∈ ℤ³`, of an upper-triangular generator `A`
inside the box `[blo, bhi]`: at most `Π_d (⌊(bhi_d - blo_d)/|A_dd|⌋ + 1)`, for every shift `s`. -/
theorem tc_rect_count (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i j, j < i → A i j = 0) (hAd : ∀ i, A i i ≠ 0)
    (O s blo bhi : Fin 3 → ℝ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ c ∈ S, ∀ d, O d + (A.mulVec (fun e => (c e : ℝ) + s e)) d ∈ Set.Icc (blo d) (bhi d)) :
    S.card ≤ ∏ d, (⌊(bhi d - blo d) / |A d d|⌋₊ + 1) := by
  exact tc_rect_count_aux A hA hAd O s blo bhi S hS

/-- **Headline 3 (Tc): A3* banks.** Points `O + A (bccHom k + s)` inside the box `[blo, bhi]`: their number times the
cell volume `4 |det A|` is at most the volume of the box enlarged by the support of `A · truncOct`, for every shift. -/
theorem tc_parity_count (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O s blo bhi : Fin 3 → ℝ)
    (hbox : ∀ d, blo d ≤ bhi d) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ k ∈ S, ∀ d, O d + (A.mulVec (bccHom k + s)) d ∈ Set.Icc (blo d) (bhi d)) :
    (S.card : ℝ) * (4 * |A.det|) ≤ ∏ d, (bhi d - blo d + 2 * toSupp (fun e => A d e)) := by
  exact tc_parity_count_aux A hA O s blo bhi hbox S hS

end GwPaper.Ct

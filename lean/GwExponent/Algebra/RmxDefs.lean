-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.StrDefs

/-!
# Recursive mixed split systems: shared definitions (part `Rmx`)

Source: `RECMIX.md` sect. 3 (Thm 2T, Thm U, Prop L) and sect. 5 items 6, 7, 10.
Definitions only, no theorems.

## Thm 2T in the mode model (general factors)
Cells `c : ι` (the cells of the common refinement of two partitions, `r_c = card ι`), each with a finite mode
type `V c`. A tensor is a function `T : (∀ c, V c) → ℝ`; `rmxN2 T = ∑ x, T x ^ 2` is its squared Frobenius norm,
`rmxIn` the inner product.
* `rmxProdAlong A φ` (`A : ι → α`): the product along the partition `{A⁻¹ p}` of the cells,
  `x ↦ ∏_p φ p (x|_{A⁻¹ p})`, with ARBITRARY factor tensors `φ p` (the notes' products of linear forms are the
  special case `V c = (R^2)^{⊗ letters of c}`; the general-factor version is what the notes call "sketch" in their
  step (ii), but steps (i) and (iii), which are all the mode model needs, hold verbatim).
* `rmxMode c a T` : the mode-`c` operator `a aᵀ ⊗ id`, i.e. `x ↦ a (x c) · ∑_v a v · T (x[c := v])`
  (an orthogonal projection when `∑ a² = 1`).
* `rmxProjList a l T`: apply `rmxMode c (a c)` for the cells of the list `l` (last cell first).
* `rmxTele a l T`: the telescoping pieces with `∑ (rmxTele a l T) = T - rmxProjList a l T` (`RmxTele`).
* `rmxRankOneProj a T = ⟨⊗ a, T⟩ · ⊗ a`; `rmxIsRankOne T`: `T = s · ⊗_c ψ c` (product along the refinement).

## Prop L (laminar supports)
* `rmxMulSupp C`: the syntactic supports of both operands of every product gate and their union.
* `RmxLaminar F`: any two members are nested or disjoint.
* `RmxOriented C`: two product gates with nonempty operand supports and the same union have the same LEFT operand
  support (needed because `Structured` is oriented: `sp (T1 ∪ T2) = T1`; see the report, gap L1).
* `rmxLamSplit C M`: the split rule built from the laminar family (`M ∩ S1` for a product gate whose operand supports
  `S1, S2` both meet `M` and cover it; otherwise a fixed proper part).
-/

open Finset

namespace GwExponent.Algebra

section Mode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]

/-- Squared Frobenius norm of a tensor. -/
def rmxN2 (T : (∀ c, V c) → ℝ) : ℝ := ∑ x, T x ^ 2

/-- Inner product of two tensors. -/
def rmxIn (T S : (∀ c, V c) → ℝ) : ℝ := ∑ x, T x * S x

/-- A unit vector of a finite coordinate space. -/
def RmxUnit {W : Type*} [Fintype W] (a : W → ℝ) : Prop := ∑ v, a v ^ 2 = 1

/-- Mode-`c` operator `a aᵀ` (identity on the other modes). -/
def rmxMode (c : ι) (a : V c → ℝ) (T : (∀ j, V j) → ℝ) : (∀ j, V j) → ℝ :=
  fun x => a (x c) * ∑ v, a v * T (Function.update x c v)

/-- Apply the mode operators of the cells of `l` (the head is applied last). -/
def rmxProjList (a : ∀ c, V c → ℝ) : List ι → ((∀ j, V j) → ℝ) → ((∀ j, V j) → ℝ)
  | [], T => T
  | c :: l, T => rmxMode c (a c) (rmxProjList a l T)

/-- Telescoping pieces: `T - P_c (P_l T) = (T - P_c T) + P_c (T - P_l T)`. -/
def rmxTele (a : ∀ c, V c → ℝ) : List ι → ((∀ j, V j) → ℝ) → List ((∀ j, V j) → ℝ)
  | [], _ => []
  | c :: l, T => (T - rmxMode c (a c) T) :: (rmxTele a l T).map (rmxMode c (a c))

/-- Rank-one projection `⟨⊗ a, T⟩ ⊗ a`. -/
def rmxRankOneProj (a : ∀ c, V c → ℝ) (T : (∀ j, V j) → ℝ) : (∀ j, V j) → ℝ :=
  fun x => (∑ y, (∏ c, a c (y c)) * T y) * ∏ c, a c (x c)

/-- Rank one across every cell: a product along the common refinement. -/
def rmxIsRankOne (T : (∀ j, V j) → ℝ) : Prop :=
  ∃ (s : ℝ) (ψ : ∀ c, V c → ℝ), T = fun x => s * ∏ c, ψ c (x c)

/-- Product along the partition `{A⁻¹ p}` of the cells, with arbitrary factor tensors. -/
def rmxProdAlong {α : Type*} [Fintype α] (A : ι → α) (φ : ∀ p : α, (∀ c : {c // A c = p}, V c.1) → ℝ) :
    (∀ j, V j) → ℝ :=
  fun x => ∏ p, φ p (fun c => x c.1)

/-- A tensor is a product along `A`. -/
def RmxIsProdAlong {α : Type*} [Fintype α] (A : ι → α) (T : (∀ j, V j) → ℝ) : Prop :=
  ∃ φ : ∀ p : α, (∀ c : {c // A c = p}, V c.1) → ℝ, T = rmxProdAlong A φ

end Mode

section Laminar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operand supports of all product gates, and their unions. -/
def rmxMulSupp (C : Circuit ι) : Set (Finset ι) :=
  {S | ∃ (t : ℕ) (a b : Opd ι), C.gates[t]? = some (Gate.mul a b) ∧
    (S = suppOpd C t a ∨ S = suppOpd C t b ∨ S = suppOpd C t a ∪ suppOpd C t b)}

/-- Laminar family: any two members are nested or disjoint. -/
def RmxLaminar (F : Set (Finset ι)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y

/-- Syntactic multilinearity at product gates. -/
def RmxSynML (C : Circuit ι) : Prop :=
  ∀ (t : ℕ) (a b : Opd ι), C.gates[t]? = some (Gate.mul a b) → Disjoint (suppOpd C t a) (suppOpd C t b)

/-- Orientation: product gates with nonempty operand supports and equal unions have equal left supports. -/
def RmxOriented (C : Circuit ι) : Prop :=
  ∀ (t t' : ℕ) (a b a' b' : Opd ι), C.gates[t]? = some (Gate.mul a b) → C.gates[t']? = some (Gate.mul a' b') →
    (suppOpd C t a).Nonempty → (suppOpd C t b).Nonempty → (suppOpd C t' a').Nonempty → (suppOpd C t' b').Nonempty →
    suppOpd C t a ∪ suppOpd C t b = suppOpd C t' a' ∪ suppOpd C t' b' → suppOpd C t a = suppOpd C t' a'

/-- `M` is split by product gate `t = mul a b`: both operand supports meet `M` and cover it. -/
def RmxSplitsAt (C : Circuit ι) (M : Finset ι) (t : ℕ) (a b : Opd ι) : Prop :=
  C.gates[t]? = some (Gate.mul a b) ∧ M ⊆ suppOpd C t a ∪ suppOpd C t b ∧
    (M ∩ suppOpd C t a).Nonempty ∧ (M ∩ suppOpd C t b).Nonempty

/-- Split rule of a laminar circuit: `M ∩ S1` for a splitting product gate, else a fixed proper part. -/
noncomputable def rmxLamSplit (C : Circuit ι) (M : Finset ι) : Finset ι := by
  classical
  exact if h : ∃ (t : ℕ) (a b : Opd ι), RmxSplitsAt C M t a b then M ∩ suppOpd C h.choose h.choose_spec.choose
    else if hM : M.Nonempty then {hM.choose} else ∅

end Laminar

end GwExponent.Algebra

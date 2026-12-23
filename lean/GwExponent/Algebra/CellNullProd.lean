-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Independence of the cells under the null (package `CellNullProd`)

Source: CELL.md Thm 5.1 proof ("the cells are independent under U, so ∏_c E₀ φ_c² = E₀ ∏_c φ_c²").

* `cell_null_prod`: for `f_c` reading only `D_c = cellSet B col c`, `E₀ ∏_c f_c = ∏_c E₀ f_c`.
* `cell_l2Null_prod`: `‖∏_c f_c‖₂ = ∏_c ‖f_c‖₂` for such `f_c`.

Proof plan. `f_c` reads only column `c` (`cellSet B col c ⊆ univ.filter (col · = c)`), so this is the private
`sum_null_prod_eq` of Streaming/RectFactor.lean (lines 72-137) with `blk = col`: copy `blockEquiv`, `prod_blocks`,
`sum_blockMass`, `sum_null_prod`, `sum_null_mul_block`, `sum_null_prod_eq` (they use only that `g b` depends on
block `b`). `cell_l2Null_prod`: apply `cell_null_prod` to `f_c²` (`mul_pow`, `Finset.prod_pow`), then
`Real.sqrt_prod` (`Finset.prod` of nonnegatives; Mathlib `Real.sqrt_prod`? else induction with `Real.sqrt_mul`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Block factorisation of the fair law (copy of the private lemmas of `Streaming/RectFactor`) -/

section Blocks

/-- The coordinates of block `b`. -/
private abbrev CnpCoord (blk : ι → κ) (b : κ) := {j : ι // blk j = b}

/-- A bit vector is the family of its block restrictions; this re-indexing is a bijection. -/
private def cnpEquiv (blk : ι → κ) : (∀ b : κ, CnpCoord blk b → Bool) ≃ (ι → Bool) where
  toFun y j := y (blk j) ⟨j, rfl⟩
  invFun x b j := x j.1
  left_inv y := by
    funext b j
    obtain ⟨j, hj⟩ := j
    subst hj
    rfl
  right_inv x := by
    funext j
    rfl

/-- Evaluation of `cnpEquiv` at a coordinate of block `b`. -/
private lemma cnpEquiv_apply (blk : ι → κ) (y : ∀ b : κ, CnpCoord blk b → Bool) {j : ι} {b : κ}
    (hj : blk j = b) : cnpEquiv blk y j = y b ⟨j, hj⟩ := by
  subst hj
  rfl

/-- A product over the coordinates splits along the blocks. -/
private lemma cnp_prod_blocks {M : Type*} [CommMonoid M] (blk : ι → κ) (f : ι → M) :
    ∏ j, f j = ∏ b, ∏ j : CnpCoord blk b, f j.1 := by
  rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv blk) f, Fintype.prod_sigma]
  rfl

/-- The block masses of the fair law sum to one. -/
private lemma cnp_sum_blockMass (blk : ι → κ) (b : κ) :
    ∑ _z : CnpCoord blk b → Bool, ∏ _j : CnpCoord blk b, (1 / 2 : ℝ) = 1 := by
  calc ∑ _z : CnpCoord blk b → Bool, ∏ _j : CnpCoord blk b, (1 / 2 : ℝ)
      = ∏ _j : CnpCoord blk b, ∑ _c : Bool, (1 / 2 : ℝ) :=
        (Fintype.prod_sum (fun (_ : CnpCoord blk b) (_ : Bool) => (1 / 2 : ℝ))).symm
    _ = 1 := by norm_num [Fintype.sum_bool]

/-- The block coefficient `T_b(g)`: the fair mass of block `b` weighted by `g_b`, the other
blocks being set to a fixed base point. -/
private noncomputable def cnpCoef (blk : ι → κ) (g : κ → (ι → Bool) → ℝ) (b : κ) : ℝ :=
  ∑ z : CnpCoord blk b → Bool, (∏ _j : CnpCoord blk b, (1 / 2 : ℝ)) *
    g b (cnpEquiv blk (Function.update (fun (b' : κ) (_ : CnpCoord blk b') => false) b z))

/-- Expectation under the fair law of a product of block-local factors factorises over blocks.
A factor `g b` is block-local when it only depends on the coordinates of block `b`. -/
private lemma cnp_sum_null_prod (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) :
    ∑ x, nullLaw x * ∏ b, g b x = ∏ b, cnpCoef blk g b := by
  have hnull : ∀ y : ∀ b : κ, CnpCoord blk b → Bool,
      nullLaw (cnpEquiv blk y) = ∏ b, ∏ _j : CnpCoord blk b, (1 / 2 : ℝ) := by
    intro y
    simp only [nullLaw, prodLaw, zero_mul, add_zero]
    exact cnp_prod_blocks blk (fun _ : ι => (1 / 2 : ℝ))
  have hagree : ∀ (b : κ) (y : ∀ b' : κ, CnpCoord blk b' → Bool),
      g b (cnpEquiv blk y) = g b (cnpEquiv blk
        (Function.update (fun (b' : κ) (_ : CnpCoord blk b') => false) b (y b))) := by
    intro b y
    refine hg b _ _ fun j hj => ?_
    rw [cnpEquiv_apply blk y hj, cnpEquiv_apply blk _ hj, Function.update_self]
  calc ∑ x, nullLaw x * ∏ b, g b x
      = ∑ y : (∀ b : κ, CnpCoord blk b → Bool),
          nullLaw (cnpEquiv blk y) * ∏ b, g b (cnpEquiv blk y) :=
        (Equiv.sum_comp (cnpEquiv blk) (fun x => nullLaw x * ∏ b, g b x)).symm
    _ = ∑ y : (∀ b : κ, CnpCoord blk b → Bool), ∏ b, ((∏ _j : CnpCoord blk b, (1 / 2 : ℝ)) *
          g b (cnpEquiv blk
            (Function.update (fun (b' : κ) (_ : CnpCoord blk b') => false) b (y b)))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hnull y, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ => by rw [hagree b y]
    _ = ∏ b, cnpCoef blk g b :=
        (Fintype.prod_sum (fun b z => (∏ _j : CnpCoord blk b, (1 / 2 : ℝ)) *
          g b (cnpEquiv blk
            (Function.update (fun (b' : κ) (_ : CnpCoord blk b') => false) b z)))).symm

/-- Single-block version: `E₀[g_b] = T_b(g)` for a block-local `g_b`. -/
private lemma cnp_sum_null_mul_block (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) (b : κ) :
    ∑ x, nullLaw x * g b x = cnpCoef blk g b := by
  have hg' : ∀ (b' : κ) (x y : ι → Bool), (∀ j, blk j = b' → x j = y j) →
      (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' x =
        (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' y := by
    intro b' x y hxy
    dsimp only
    split_ifs with h
    · subst h
      exact hg _ x y hxy
    · rfl
  have key : ∑ x, nullLaw x * ∏ b', (if b' = b then g b x else 1) =
      ∏ b', cnpCoef blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' :=
    cnp_sum_null_prod blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) hg'
  have hL : ∀ x, ∏ b', (if b' = b then g b x else 1) = g b x := fun x => by simp
  have hR : ∏ b', cnpCoef blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b'
      = cnpCoef blk g b := by
    rw [Finset.prod_eq_single b]
    · simp [cnpCoef]
    · intro b' _ hb'
      unfold cnpCoef
      simp only [if_neg hb', mul_one]
      exact cnp_sum_blockMass blk b'
    · intro h
      exact absurd (Finset.mem_univ b) h
  simp only [hL] at key
  rw [hR] at key
  exact key

/-- Product form of the fair-law expectation: the blocks are independent. -/
private lemma cnp_sum_null_prod_eq (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) :
    ∑ x, nullLaw x * ∏ b, g b x = ∏ b, ∑ x, nullLaw x * g b x := by
  rw [cnp_sum_null_prod blk g hg]
  exact Finset.prod_congr rfl fun b _ => (cnp_sum_null_mul_block blk g hg b).symm

end Blocks

/-- A cell-local factor `f c` (reading only `cellSet B col c`) is local to the column block `c`. -/
private lemma cnp_block_local (B : Finset ι) (col : ι → κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ c, CellDep (cellSet B col c) (f c)) :
    ∀ (b : κ) (x y : ι → Bool), (∀ j, col j = b → x j = y j) → f b x = f b y := by
  intro b x y hxy
  exact hf b x y fun j hj => hxy j (Finset.mem_filter.1 hj).2

/-- The fair null law is nonnegative. -/
private lemma cnp_nullLaw_nonneg (x : ι → Bool) : 0 ≤ nullLaw x := by
  unfold nullLaw prodLaw
  refine Finset.prod_nonneg fun j _ => ?_
  have hs : (0 : ℝ) * sgn (x j) = 0 := zero_mul _
  rw [hs, add_zero]
  norm_num

/-- Null second moments are nonnegative. -/
private lemma cnp_expect_sq_nonneg (g : (ι → Bool) → ℝ) :
    0 ≤ expect nullLaw (fun x => g x ^ 2) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (cnp_nullLaw_nonneg x) (sq_nonneg _)

theorem cell_null_prod (B : Finset ι) (col : ι → κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ c, CellDep (cellSet B col c) (f c)) :
    expect nullLaw (fun x => ∏ c, f c x) = ∏ c, expect nullLaw (f c) := by
  simp only [GwExponent.Streaming.expect]
  exact cnp_sum_null_prod_eq col f (cnp_block_local B col f hf)

theorem cell_l2Null_prod (B : Finset ι) (col : ι → κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ c, CellDep (cellSet B col c) (f c)) :
    l2Null (fun x => ∏ c, f c x) = ∏ c, l2Null (f c) := by
  have hsq : ∀ c, CellDep (cellSet B col c) (fun x => f c x ^ 2) := fun c x y hxy => by
    show f c x ^ 2 = f c y ^ 2
    rw [hf c x y hxy]
  have hprod : expect nullLaw (fun x => (∏ c, f c x) ^ 2) =
      ∏ c, expect nullLaw (fun x => f c x ^ 2) := by
    have h := cell_null_prod B col (fun c x => f c x ^ 2) hsq
    simpa only [Finset.prod_pow] using h
  unfold l2Null
  rw [hprod, Real.sqrt_prod _ fun c _ => cnp_expect_sq_nonneg (f c)]

end GwExponent.Algebra

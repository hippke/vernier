-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulTprod
import GwExponent.Algebra.NuSymT

/-!
# The global `Sym` absorbs a partial symmetrisation (package `EulAbsorb`, CONJS `sym_absorb`)

Source: CONJS.md Thm 1' (iii): `Sym(X ⊗ Z) = Sym(Sym_{[k]}(X) ⊗ Z)`, because `S_k ⊆ S_j`.

Statement. `eul_sym_absorb`: `symT (tprod hkl (symT Y) v) = symT (tprod hkl Y v)`.

Proof plan. For `σ ∈ S_k` let `β σ ∈ S_j` act on the first block (`subst hkl`; `finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)`,
the same `blockPerm` as in NuSymProd, with `σ₂ = 1`). Then `tprod hkl (fun x => Y (x ∘ σ)) v z = tprod hkl Y v (z ∘ β σ)`
(`finSumFinEquiv_apply_left/right`). So `tprod (symT Y) v = (1/k!) ∑_σ (tprod Y v) ∘ β σ` (unfold `symT`, `Finset.sum_div`,
`Finset.sum_mul`). Apply `symT` (linear: `nu_symT_finsum`, scalar `symT` of `c * T` by unfolding) and use
`symT (T ∘ π) = symT T` (`nu_symT_comp_perm`); the `k!` equal terms cancel the `1/k!` (`Finset.sum_const`, `card_perm`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutation of `Fin (k + l)` that acts by `σ` on the first `k` rows and fixes the last `l` rows. -/
private def bperm {k l : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + l)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin l)))

/-- `bperm σ` sends the first block to itself, acting by `σ`. -/
private theorem bperm_castAdd {k l : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    bperm (l := l) σ (Fin.castAdd l i) = Fin.castAdd l (σ i) := by
  unfold bperm
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  simp

/-- `bperm σ` fixes every row of the second block. -/
private theorem bperm_natAdd {k l : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin l) :
    bperm (l := l) σ (Fin.natAdd k i) = Fin.natAdd k i := by
  unfold bperm
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Permuting the rows of the word `z` by `bperm σ` acts on the head block by `σ`. -/
private theorem headW_comp_bperm {k l : ℕ} (σ : Equiv.Perm (Fin k)) (z : Fin (k + l) → ι) :
    headW rfl (z ∘ bperm σ) = headW rfl z ∘ σ := by
  funext i
  simp only [headW, Function.comp_apply, Fin.cast_eq_self]
  rw [bperm_castAdd]

omit [Fintype ι] [DecidableEq ι] in
/-- Permuting the rows of the word `z` by `bperm σ` leaves the tail block unchanged. -/
private theorem tailW_comp_bperm {k l : ℕ} (σ : Equiv.Perm (Fin k)) (z : Fin (k + l) → ι) :
    tailW rfl (z ∘ bperm σ) = tailW rfl z := by
  funext i
  simp only [tailW, Function.comp_apply, Fin.cast_eq_self]
  rw [bperm_natAdd]

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor `u ⊗ v` evaluated at a permuted word: the first block is permuted by `σ`. -/
private theorem tprod_comp_bperm {k l : ℕ} (σ : Equiv.Perm (Fin k)) (Y : (Fin k → ι) → ℝ)
    (v : (Fin l → ι) → ℝ) (z : Fin (k + l) → ι) :
    tprod rfl Y v (z ∘ bperm σ) = Y (headW rfl z ∘ σ) * v (tailW rfl z) := by
  unfold tprod
  rw [headW_comp_bperm, tailW_comp_bperm]

omit [Fintype ι] [DecidableEq ι] in
/-- Averaging over head permutations: `(symT Y) ⊗ v` at `z` is the average of `(Y ⊗ v)` at `z ∘ bperm σ`. -/
private theorem tprod_symT_left {k l : ℕ} (Y : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) (z : Fin (k + l) → ι) :
    tprod rfl (symT Y) v z
      = ∑ σ : Equiv.Perm (Fin k), ((k.factorial : ℝ))⁻¹ * tprod rfl Y v (z ∘ bperm σ) := by
  simp only [tprod_comp_bperm]
  unfold tprod symT
  simp only [div_eq_inv_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Summing the permuted words `(w ∘ π) ∘ bperm σ` over `π` gives the sum over all `π`. -/
private theorem sum_perm_bperm {k l : ℕ} (σ : Equiv.Perm (Fin k)) (A : (Fin (k + l) → ι) → ℝ)
    (w : Fin (k + l) → ι) :
    ∑ π : Equiv.Perm (Fin (k + l)), A ((w ∘ π) ∘ bperm σ) = ∑ π : Equiv.Perm (Fin (k + l)), A (w ∘ π) := by
  have h := Equiv.sum_comp (Equiv.mulRight (bperm σ)) (fun τ : Equiv.Perm (Fin (k + l)) => A (w ∘ τ))
  simpa [Function.comp_assoc, Equiv.Perm.coe_mul] using h

theorem eul_sym_absorb {j k l : ℕ} (hkl : k + l = j) (Y : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    symT (tprod hkl (symT Y) v) = symT (tprod hkl Y v) := by
  subst hkl
  funext w
  show (∑ π : Equiv.Perm (Fin (k + l)), tprod rfl (symT Y) v (w ∘ π)) / ((k + l).factorial : ℝ)
      = (∑ π : Equiv.Perm (Fin (k + l)), tprod rfl Y v (w ∘ π)) / ((k + l).factorial : ℝ)
  simp only [tprod_symT_left]
  congr 1
  rw [Finset.sum_comm]
  -- for each head permutation `σ`, the sum over the outer permutations `π` is the full sum
  have hσ : ∀ σ : Equiv.Perm (Fin k),
      ∑ π : Equiv.Perm (Fin (k + l)), ((k.factorial : ℝ))⁻¹ * tprod rfl Y v ((w ∘ π) ∘ bperm σ)
        = ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin (k + l)), tprod rfl Y v (w ∘ π) := by
    intro σ
    rw [← Finset.mul_sum, sum_perm_bperm σ (tprod rfl Y v) w]
  rw [Finset.sum_congr rfl (fun σ _ => hσ σ), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

end GwExponent.Algebra

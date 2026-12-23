-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulPolHom
import GwExponent.Algebra.EulPolRestrict
import GwExponent.Algebra.EulCount
import GwExponent.Algebra.SpinePolHom

/-!
# Product rule of polarisation, symmetrised (package `EulPolSplit`)

Source: CONJS.md Thm 1' (ii) (STABLE Lemma 1.2), two-block form: for `f` homogeneous of degree `k` and `g` homogeneous of
degree `l`, `j = k + l`: `P_j(f g) = binom(j, k) · Sym(Pol f ⊗ Pol g)`.
Numerics: `test_split.py` (exact, 15 random cases, `q ≤ 3`, `j ≤ 5`).

Statement. `eul_polMap_split`.

Proof plan. `funext w`. LHS: `polMap_mul` (SpinePolHom) gives `∑_{I ⊆ univ} polMap j f I w · polMap j g (univ \ I) w`;
`univ \ I = Iᶜ` (`Finset.sdiff_eq_inter_compl`/`univ_sdiff`); terms with `I.card ≠ k` vanish (`eul_polMap_card_ne`), so
the sum is over `univ.powersetCard k` (`Finset.sum_filter`, `Finset.powersetCard_eq_filter`).
RHS: unfold `symT tprod headW tailW`: the summand for `π` is `polK k f (w ∘ hd_π) · polK l g (w ∘ tl_π)`, which by
`eul_polMap_image` (both maps injective) is `F(hdSet hkl π)` with `F I = polMap j f I w · polMap j g Iᶜ w`
(`eul_tl_compl`). `eul_sum_perm_image` turns `∑_π` into `k! l! ∑_{|I|=k}`. Finally
`binom(j,k) · k! l! / j! = 1` (`Nat.choose_mul_factorial_mul_factorial`, `subst hkl`, `Nat.add_sub_cancel_left`, `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first-block row map `i ↦ π (cast (castAdd l i))` is injective. -/
private theorem hd_row_injective {j k l : ℕ} (hkl : k + l = j) :
    Function.Injective (fun i : Fin k => Fin.cast hkl (Fin.castAdd l i)) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [Fin.val_cast, Fin.val_castAdd] at this
  exact Fin.ext this

/-- The second-block row map `i ↦ cast (natAdd k i)` is injective. -/
private theorem tl_row_injective {j k l : ℕ} (hkl : k + l = j) :
    Function.Injective (fun i : Fin l => Fin.cast hkl (Fin.natAdd k i)) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [Fin.val_cast, Fin.val_natAdd] at this
  exact Fin.ext (by omega)

theorem eul_polMap_split {j k l : ℕ} (hkl : k + l = j) {f g : MvPolynomial ι ℝ} (hf : f.IsHomogeneous k)
    (hg : g.IsHomogeneous l) :
    polMap j (f * g) univ = fun w => (j.choose k : ℝ) * symT (tprod hkl (polK k f) (polK l g)) w := by
  funext w
  -- left side: only the row sets of size `k` survive, and `univ \ I = Iᶜ`
  have hL : polMap j (f * g) univ w =
      ∑ I ∈ (univ : Finset (Fin j)).powersetCard k, polMap j f I w * polMap j g Iᶜ w := by
    rw [polMap_mul]
    simp only [rconv, ← Finset.compl_eq_univ_sdiff]
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I1 _ => ?_
    split_ifs with h
    · rfl
    · rw [eul_polMap_card_ne hf h, zero_mul]
  -- each permuted summand of `Sym (Pol f ⊗ Pol g)` is the polarised product on `hdSet π`
  have hR : ∀ π : Equiv.Perm (Fin j), tprod hkl (polK k f) (polK l g) (w ∘ π) =
      polMap j f (hdSet hkl π) w * polMap j g (hdSet hkl π)ᶜ w := by
    intro π
    have h1 : polMap j f (hdSet hkl π) w =
        polK k f (fun i => w (π (Fin.cast hkl (Fin.castAdd l i)))) :=
      eul_polMap_image f (π.injective.comp (hd_row_injective hkl)) w
    have h2 : polMap j g (hdSet hkl π)ᶜ w =
        polK l g (fun i => w (π (Fin.cast hkl (Fin.natAdd k i)))) := by
      rw [← eul_tl_compl hkl π]
      exact eul_polMap_image g (π.injective.comp (tl_row_injective hkl)) w
    rw [h1, h2]
    rfl
  -- counting factor: `binom(j, k) k! l! = j!`
  have hk : k ≤ j := by omega
  have hl : j - k = l := by omega
  have hfac : (j.choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) = (j.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hk
    rw [hl] at h
    exact_mod_cast h
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hP := eul_sum_perm_image hkl (fun I => polMap j f I w * polMap j g Iᶜ w)
  beta_reduce at hP
  unfold symT
  rw [Finset.sum_congr rfl (fun π _ => hR π), hP, hL]
  generalize (∑ I ∈ (univ : Finset (Fin j)).powersetCard k, polMap j f I w * polMap j g Iᶜ w) = S
  rw [mul_div_assoc', eq_div_iff hj]
  linear_combination (-S) * hfac

end GwExponent.Algebra

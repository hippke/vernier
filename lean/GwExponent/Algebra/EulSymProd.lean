-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs
import GwExponent.Algebra.NuSymProd

/-!
# No Sym-cancellation for `u ⊗ v` on `j = k + l` rows (package `EulSymProd`, NORMN Lemma 6 with a row cast)

Source: CONJS.md Thm 1' (v) (NORMN Lemma 6), here with two blocks `Pol(S_1)` and `Pol(complement)`.

Statement. `eul_sym_prod`: for row-symmetric `u` (k rows) and `v` (l rows),
`‖u‖² ‖v‖² ≤ binom(j, k) ‖Sym(u ⊗ v)‖²`.

Proof plan. `subst hkl`; then `tprod rfl u v = fun z => u (fun i => z (Fin.castAdd l i)) * v (fun i => z (Fin.natAdd k i))`
(`funext`, unfold `tprod headW tailW`, `Fin.cast_eq_self`); `exact nu_sym_prod u v hu hv`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eul_sym_prod {j k l : ℕ} (hkl : k + l = j) (u : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ)
    (hu : ∀ (σ : Equiv.Perm (Fin k)) x, u (x ∘ σ) = u x) (hv : ∀ (σ : Equiv.Perm (Fin l)) x, v (x ∘ σ) = v x) :
    tNormSq u * tNormSq v ≤ (j.choose k : ℝ) * tNormSq (symT (tprod hkl u v)) := by
  subst hkl
  have hT : tprod rfl u v = fun z : Fin (k + l) → ι =>
      u (fun i => z (Fin.castAdd l i)) * v (fun i => z (Fin.natAdd k i)) := by
    funext z
    rfl
  rw [hT]
  exact nu_sym_prod u v hu hv

end GwExponent.Algebra

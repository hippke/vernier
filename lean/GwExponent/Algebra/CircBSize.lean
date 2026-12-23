-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CircInterp

/-!
# Polarised circuit: size and prefix indexing (package `CircBSize`)

`polar D C` has `|ι| D + s` gates, and the prefix gate number `D · vIdx l + i` (`i < D`) is
`add (if i = 0 then const 0 else gate (D · vIdx l + i - 1)) (var (l, i))`.
Source: CANCEL.md sect. 3, Thm B ("Copies: substitute `X_l ← ∑_{c ≤ D} X_l^(c)`"); construction in `CircBDefs`.

Proof plan.
1. `prefixG_length`: `List.length_ofFn`. `polar_size`: `Circuit.size`, `List.length_append`, `List.length_map`.
2. `vIdx_lt`: `(Fintype.equivFin ι l).2`. `vOf_vIdx`: `Equiv.symm_apply_apply` after `Fin.ext`/`Fin.eta`.
3. `sumIdx_lt`: `D · vIdx l + (D - 1) < D · (vIdx l + 1) ≤ D · |ι| = |ι| · D` (`Nat.mul_le_mul_left`, `mul_comm`, `omega`
   after `hD`).
4. `prefixG_getElem`: `List.getElem_ofFn`; unfold `chainGate`; `finProdFinEquiv_symm_apply` (or unfold
   `finProdFinEquiv`: `divNat`, `modNat`): `(i + D k) / D = k` and `(i + D k) % D = i` for `i < D`
   (`Nat.add_mul_div_left`, `Nat.div_eq_of_lt`, `Nat.add_mul_mod_self_left`, `Nat.mod_eq_of_lt`); note
   `D * vIdx l + i = i + D * vIdx l` (`add_comm`); `vOf_vIdx`; `Fin.ext`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prefixG_length (D : ℕ) : (prefixG ι D).length = Fintype.card ι * D := by
  simp [prefixG]

theorem polar_size (D : ℕ) (C : Circuit ι) : (polar D C).size = Fintype.card ι * D + C.size := by
  simp [polar, Circuit.size, List.length_append, List.length_map, prefixG_length]

omit [DecidableEq ι] in
theorem vIdx_lt (l : ι) : vIdx l < Fintype.card ι := by
  exact (Fintype.equivFin ι l).isLt

omit [DecidableEq ι] in
theorem vOf_vIdx (l : ι) : vOf ⟨vIdx l, vIdx_lt l⟩ = l := by
  simp [vOf, vIdx]

omit [DecidableEq ι] in
theorem sumIdx_lt {D : ℕ} (hD : 1 ≤ D) (l : ι) : sumIdx D l < Fintype.card ι * D := by
  have h1 : D * (vIdx l + 1) ≤ D * Fintype.card ι := Nat.mul_le_mul_left D (vIdx_lt l)
  have h2 : D * (vIdx l + 1) = D * vIdx l + D := by ring
  have h3 : Fintype.card ι * D = D * Fintype.card ι := mul_comm _ _
  unfold sumIdx
  rw [h3]
  omega

theorem prefixG_getElem {D : ℕ} (l : ι) {i : ℕ} (hi : i < D)
    (h : D * vIdx l + i < (prefixG ι D).length) :
    (prefixG ι D)[D * vIdx l + i] =
      Gate.add (if i = 0 then Opd.const 0 else Opd.gate (D * vIdx l + i - 1)) (Opd.var (l, ⟨i, hi⟩)) := by
  have key : finProdFinEquiv.symm ⟨D * vIdx l + i, by simpa [prefixG_length] using h⟩
      = (⟨vIdx l, vIdx_lt l⟩, (⟨i, hi⟩ : Fin D)) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  have hget : (prefixG ι D)[D * vIdx l + i]'h =
      chainGate D ⟨D * vIdx l + i, by simpa [prefixG_length] using h⟩ := by
    simp [prefixG]
  rw [hget]
  unfold chainGate
  simp only [key, vOf_vIdx]

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulPolSplit
import GwExponent.Algebra.EulSymProd
import GwExponent.Algebra.NuSymT

/-!
# Lower bound of a split term by its blocks (package `EulLower`, CONJS Thm 1' (v), two blocks)

Source: CONJS.md Thm 1' (v): `‖E(π)‖ ≥ √M ‖Pol S_1‖ ‖Z_π‖`. Here with the two symmetric blocks `Pol f`, `Pol g`
(`M = binom(j,k)`), which is sharper than CONJS's three-block multinomial (see report).
Numerics: `eul_numerics/out_test_split.txt` (min ratio 1.145).

Statement. `eul_lower`: `binom(j,k) ‖Pol f‖ ‖Pol g‖ ≤ √binom(j,k) · ‖P_j(f g)‖`.

Proof plan. `eul_polMap_split` rewrites `P_j(f g) = binom · Sym(Pol f ⊗ Pol g)`; `nu_tNorm_smul` gives
`‖P_j(fg)‖ = binom · ‖Sym(…)‖`. `eul_sym_prod` with `eul_polK_perm` (both blocks symmetric):
`‖Pol f‖² ‖Pol g‖² ≤ binom ‖Sym‖²`. Take square roots (`Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`, `tNorm = √tNormSq`), then
`binom · a b ≤ binom · √binom · ‖Sym‖ = √binom · (binom ‖Sym‖)`; `binom = √binom · √binom` (`Real.mul_self_sqrt`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eul_lower {j k l : ℕ} (hkl : k + l = j) {f g : MvPolynomial ι ℝ} (hf : f.IsHomogeneous k)
    (hg : g.IsHomogeneous l) :
    (j.choose k : ℝ) * tNorm (polK k f) * tNorm (polK l g) ≤
      Real.sqrt (j.choose k : ℝ) * tNorm (polMap j (f * g) univ) := by
  have hc : (0 : ℝ) ≤ (j.choose k : ℝ) := Nat.cast_nonneg _
  have hrw := eul_polMap_split hkl hf hg
  -- `‖P_j(fg)‖ = binom · ‖Sym(Pol f ⊗ Pol g)‖`
  have hN : tNorm (polMap j (f * g) univ)
      = (j.choose k : ℝ) * tNorm (symT (tprod hkl (polK k f) (polK l g))) := by
    rw [hrw, nu_tNorm_smul, abs_of_nonneg hc]
  -- `‖Pol f‖² ‖Pol g‖² ≤ binom ‖Sym‖²` (both blocks row-symmetric)
  have hsq := eul_sym_prod hkl (polK k f) (polK l g) (eul_polK_perm k f) (eul_polK_perm l g)
  -- square roots: `‖Pol f‖ ‖Pol g‖ ≤ √binom ‖Sym‖`
  have hprod : tNorm (polK k f) * tNorm (polK l g)
      ≤ Real.sqrt (j.choose k : ℝ) * tNorm (symT (tprod hkl (polK k f) (polK l g))) := by
    have hA : 0 ≤ tNormSq (polK k f) := by
      unfold tNormSq
      exact Finset.sum_nonneg fun w _ => sq_nonneg _
    unfold tNorm
    rw [← Real.sqrt_mul hA, ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt hsq
  rw [hN]
  calc (j.choose k : ℝ) * tNorm (polK k f) * tNorm (polK l g)
      = (j.choose k : ℝ) * (tNorm (polK k f) * tNorm (polK l g)) := by ring
    _ ≤ (j.choose k : ℝ) * (Real.sqrt (j.choose k : ℝ)
          * tNorm (symT (tprod hkl (polK k f) (polK l g)))) :=
        mul_le_mul_of_nonneg_left hprod hc
    _ = Real.sqrt (j.choose k : ℝ) * ((j.choose k : ℝ)
          * tNorm (symT (tprod hkl (polK k f) (polK l g)))) := by ring

end GwExponent.Algebra

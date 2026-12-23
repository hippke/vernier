-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs
import GwExponent.Algebra.SpineWords

/-!
# Concatenated words `catW` (package `TreeCat`)

Source: TREE.md sect. 4 (class representatives: free rows first, then the children's rows). Reindexing lemmas for
`catW h u v = Fin.append u v ∘ Fin.cast h.symm`.

Proof plan. `subst h`; then `catW rfl u v = Fin.append u v` (`Fin.cast_eq_self`, `funext`), and `sum_append`,
`prod_append`, `tEval_append`, `tNormSq_append` of `SpineWords`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Concatenation at the identity size is `Fin.append` (the cast `Fin.cast rfl` is the identity). -/
theorem catW_rfl {f k1 : ℕ} (u : Fin f → ι) (v : Fin k1 → ι) :
    catW (rfl : f + k1 = f + k1) u v = Fin.append u v := by
  funext r
  rfl

theorem sum_catW {f k1 k : ℕ} (h : f + k1 = k) (F : (Fin k → ι) → ℝ) :
    ∑ w : Fin k → ι, F w = ∑ u : Fin f → ι, ∑ v : Fin k1 → ι, F (catW h u v) := by
  subst h
  simp only [catW_rfl]
  exact sum_append F

theorem prod_catW {f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ) (u : Fin f → ι) (v : Fin k1 → ι) :
    ∏ r, y (catW h u v r) = (∏ a, y (u a)) * ∏ a, y (v a) := by
  subst h
  simp only [catW_rfl]
  exact prod_append y u v

theorem tEval_catW {f k1 k : ℕ} (h : f + k1 = k) (T : (Fin k → ι) → ℝ) (y : ι → ℝ) :
    tEval T y = ∑ u : Fin f → ι, ∑ v : Fin k1 → ι,
      T (catW h u v) * ((∏ a, y (u a)) * ∏ a, y (v a)) := by
  subst h
  simp only [catW_rfl]
  exact tEval_append T y

theorem tNormSq_catW {f k1 k : ℕ} (h : f + k1 = k) (T : (Fin k → ι) → ℝ) :
    tNormSq T = ∑ u : Fin f → ι, ∑ v : Fin k1 → ι, T (catW h u v) ^ 2 := by
  subst h
  simp only [catW_rfl]
  exact tNormSq_append T

end GwExponent.Algebra

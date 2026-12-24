-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcCellImage
import GwPaper.TcOctSupp

/-!
# TcCellBox: a mapped cell lies in the box enlarged by the support of `A · truncOct` (package of Tc, group Ct)

Statements:
* `tc_mulVec_supp`: for `x ∈ truncOct`, `|(A x)_d| ≤ toSupp (row d of A)`;
* `tc_cell_box`: if the lattice point `O + A (bccHom k + s)` lies in `[blo, bhi]` and `F ⊆ truncOct`, its mapped cell
  lies in `[blo - h, bhi + h]`, `h_d = toSupp (A d ·)` (R2 padding / `planner_shapes._stage_box_count`).

Proof plans.
* `tc_mulVec_supp` (3-6 lines): `(A *ᵥ x) d = ∑ e, A d e * x e` (`Matrix.mulVec`, `dotProduct`; `rfl`/`simp`), then
  `tc_truncOct_support_aux (fun e => A d e) x hx`.
* `tc_cell_box` (15-25 lines): `rintro _ ⟨x, hxF, rfl⟩`; `Set.mem_Icc`, `Pi.le_def`; for every `d`:
  `(O + A *ᵥ (bccHom k + s + x)) d = (O d + (A *ᵥ (bccHom k + s)) d) + (A *ᵥ x) d` (`Matrix.mulVec_add`,
  `Pi.add_apply`, `add_assoc`); bound the second term by `abs_le.1 (tc_mulVec_supp A x (hsub hxF) d)` and the first
  by `hk d`; `constructor <;> linarith`.
-/

open Matrix

namespace GwPaper.Ct

theorem tc_mulVec_supp (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (hx : x ∈ truncOct) (d : Fin 3) :
    |(A *ᵥ x) d| ≤ toSupp (fun e => A d e) := by
  have h : (A *ᵥ x) d = ∑ e, A d e * x e := rfl
  rw [h]
  exact tc_truncOct_support_aux (fun e => A d e) x hx

theorem tc_cell_box (A : Matrix (Fin 3) (Fin 3) ℝ) (O s blo bhi : Fin 3 → ℝ) (F : Set (Fin 3 → ℝ))
    (hsub : F ⊆ truncOct) (k : Fin 3 → ℤ)
    (hk : ∀ d, O d + (A *ᵥ (bccHom k + s)) d ∈ Set.Icc (blo d) (bhi d)) :
    cellImg A O s F k ⊆ Set.Icc (fun d => blo d - toSupp (fun e => A d e))
      (fun d => bhi d + toSupp (fun e => A d e)) := by
  rintro _ ⟨x, hxF, rfl⟩
  have hx := hsub hxF
  have hmv : A *ᵥ (bccHom k + s + x) = A *ᵥ (bccHom k + s) + A *ᵥ x := Matrix.mulVec_add _ _ _
  have hd : ∀ d, -toSupp (fun e => A d e) ≤ (A *ᵥ x) d ∧ (A *ᵥ x) d ≤ toSupp (fun e => A d e) :=
    fun d => abs_le.1 (tc_mulVec_supp A x hx d)
  simp only [Set.mem_Icc, Pi.le_def, hmv, Pi.add_apply]
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have h1 := (hk d).1
    have h2 := (hd d).1
    linarith
  · have h1 := (hk d).2
    have h2 := (hd d).2
    linarith

end GwPaper.Ct

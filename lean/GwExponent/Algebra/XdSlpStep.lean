-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpMat

/-!
# Xd: one Faddeev-LeVerrier step as a straight-line program (package `XdSlpStep`)

Source: the recursion `B_(k+1) = A B_k + c_k I`, `c_k = -tr(A B_k)/(k+1)` (`xdFLB`, `xdFLc`, XdDefs), with the input
matrix `A = xdY e y` (entries `y (e (a, c))`, operands `var (e (a, c))`).

Statement (`xd_slp_step`): if every entry of `xdFLB (xdY e y) k` (as a function of `y`) is reachable after `gs`, then
`∃ hs, |hs| ≤ 2n³ + 2n + 1` such that after `gs ++ hs` every entry of `xdFLB (xdY e y) (k+1)` and the scalar
`xdFLc (xdY e y) k` are reachable.

Proof plan (about 120 lines). Write `A y := xdY e y`, `B y := xdFLB (A y) k`.
* Entries of `A`: `XdReach gs (fun y => A y a c)` by `⟨.var (e (a, c)), xd_comp_var …⟩` (`xdY`, `Matrix.of_apply`).
* Product `P = A B`: `xd_reach_matmul gs (fun a c y => A y a c) (fun a c y => B y a c)` gives `hs1`, `|hs1| ≤ 2n³`,
  and `(A y * B y) a c = ∑_l A y a l * B y l c` (`Matrix.mul_apply`).
* Trace: `xd_reach_sum (gs ++ hs1) (fun a y => (A y * B y) a a)`, `hs2`, `|hs2| = n` (`Matrix.trace`, `Matrix.diag`).
* Scalar: one `mul` gate with the constant `-((k:ℝ)+1)⁻¹` (`xd_comp_mul`, `xd_comp_const`): `hs3 = [mul _ _]`;
  its value is `xdFLc (A y) k` (unfold `xdFLc`, `ring`).
* Diagonal update: `xd_reach_fintype (gs ++ hs1 ++ hs2 ++ hs3) (fun a y => (A y * B y) a a + xdFLc (A y) k) 1`
  (`Fin n`, one `add` gate each): `hs4`, `|hs4| ≤ n`.
* New entries: `xdFLB (A y) (k+1) a c = (A y * B y) a c + (if a = c then xdFLc (A y) k else 0)` (unfold `xdFLB`; the
  scalar is `xdFLc` by `rfl`; `Matrix.add_apply`, `Matrix.smul_apply`, `Matrix.one_apply`). For `a = c` use the
  `hs4` operand; for `a ≠ c` the `hs1` operand (`xd_reach_mono`), with `simp [if_neg]`.
* `hs := hs1 ++ hs2 ++ hs3 ++ hs4` (`List.append_assoc`), length `≤ 2n³ + n + 1 + n`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The Faddeev-LeVerrier scalar is `-(k+1)⁻¹` times the sum of the diagonal of `A B_k`. -/
private theorem xdFLc_eq_diag (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    xdFLc A k = (-((k : ℝ) + 1)⁻¹) * ∑ i, (A * xdFLB A k) i i := by
  unfold xdFLc
  simp only [Matrix.trace, Matrix.diag_apply]
  ring

/-- Entry of the next Faddeev-LeVerrier matrix: `B_(k+1) a c = (A B_k) a c + [a = c] c_k`. -/
private theorem xdFLB_succ_apply (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (a c : Fin n) :
    xdFLB A (k + 1) a c = (A * xdFLB A k) a c + (if a = c then xdFLc A k else 0) := by
  rw [xdFLB]
  simp only [xdFLc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]


theorem xd_slp_step (e : DLet n ↪ ι) (gs : List (Gate ι)) (k : ℕ)
    (hB : ∀ a c, XdReach gs (fun y => xdFLB (xdY e y) k a c)) :
    ∃ hs : List (Gate ι), hs.length ≤ 2 * n ^ 3 + 2 * n + 1 ∧
      (∀ a c, XdReach (gs ++ hs) (fun y => xdFLB (xdY e y) (k + 1) a c)) ∧
      XdReach (gs ++ hs) (fun y => xdFLc (xdY e y) k) := by
  -- entries of the input matrix `A = xdY e y` are variables
  have hA : ∀ a c, XdReach gs (fun y => xdY e y a c) := fun a c =>
    ⟨.var (e (a, c)), xd_comp_var gs _⟩
  -- product `A B` by the schoolbook matrix product
  obtain ⟨hs1, hl1, hP⟩ := xd_reach_matmul gs (fun a c y => xdY e y a c)
    (fun a c y => xdFLB (xdY e y) k a c) hA hB
  have hP' : ∀ a c, XdReach (gs ++ hs1) (fun y => (xdY e y * xdFLB (xdY e y) k) a c) := by
    intro a c
    have hfun : (fun y => (xdY e y * xdFLB (xdY e y) k) a c)
        = (fun y => ∑ l, xdY e y a l * xdFLB (xdY e y) k l c) :=
      funext fun y => Matrix.mul_apply
    rw [hfun]
    exact hP a c
  -- trace of `A B` as a sum of its diagonal entries
  obtain ⟨hs2, hl2, hT⟩ := xd_reach_sum (m := n) (gs ++ hs1)
    (fun (i : Fin n) y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) i i)
    (fun i => hP' i i)
  obtain ⟨o, ho⟩ := hT
  -- the scalar `-(k+1)⁻¹ · trace`: one `mul` gate with a constant
  have hm := xd_comp_mul (xd_comp_const (gs ++ hs1 ++ hs2) (-((k : ℝ) + 1)⁻¹)) ho
  have hscal : XdReach (gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o])
      (fun y => xdFLc (xdY e y) k) :=
    ⟨_, hm.1, fun y => (hm.2 y).trans (xdFLc_eq_diag (xdY e y) k).symm⟩
  -- diagonal update: one `add` gate per row, with the scalar added on the diagonal
  have hD : ∀ i : Fin n, ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ 1 ∧
      XdReach (gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs0 ++ hs)
        (fun y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) i i + xdFLc (xdY e y) k) := by
    intro i hs0
    obtain ⟨o1, h1⟩ := hP' i i
    obtain ⟨o2, h2⟩ := hscal
    have h1' : XdComp (gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs0) o1
        (fun y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) i i) := by
      simpa only [List.append_assoc, List.singleton_append] using
        xd_comp_mono h1 (hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs0)
    have h2' : XdComp (gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs0) o2
        (fun y => xdFLc (xdY e y) k) := xd_comp_mono h2 hs0
    refine ⟨[Gate.add o1 o2], by simp, ?_⟩
    exact ⟨_, xd_comp_add h1' h2'⟩
  obtain ⟨hs4, hl4, hDiag⟩ := xd_reach_fintype
    (gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o])
    (fun (i : Fin n) y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) i i + xdFLc (xdY e y) k) 1 hD
  rw [Fintype.card_fin, one_mul] at hl4
  -- flatten the nested append: `gs ++ (hs1 ++ hs2 ++ [mul] ++ hs4)` is the list of the gates in order
  have hl : gs ++ (hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs4)
      = gs ++ hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs4 := by
    simp only [List.append_assoc]
  refine ⟨hs1 ++ hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs4, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hl2]
    omega
  · intro a c
    rw [hl]
    by_cases hac : a = c
    · subst hac
      have hfun : (fun y => xdFLB (xdY e y) (k + 1) a a)
          = (fun y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) a a
              + xdFLc (xdY e y) k) :=
        funext fun y => by simp [xdFLB_succ_apply]
      rw [hfun]
      exact hDiag a
    · have hfun : (fun y => xdFLB (xdY e y) (k + 1) a c)
          = (fun y => (xdY e y * xdFLB (xdY e y) k : Matrix (Fin n) (Fin n) ℝ) a c) :=
        funext fun y => by simp [xdFLB_succ_apply, hac]
      rw [hfun]
      have h := xd_reach_mono (hP' a c) (hs2 ++ [Gate.mul (.const (-((k : ℝ) + 1)⁻¹)) o] ++ hs4)
      simpa only [List.append_assoc, List.singleton_append] using h
  · rw [hl]
    exact xd_reach_mono hscal hs4

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamGlue
import GwExponent.Algebra.CutSplit

/-!
# Pythagoras for `projX` (package `LamProjPyth`, part Lam)

Statement. For orthonormal-or-zero `e` and every `S`:
`tNormSq S = tNormSq (projX X e S) + tNormSq (S - projX X e S)`.

Proof plan. Column form: by `tNormSq_eq_flat X` all three norms are `∑_b ∑_a (column b at a)²`, and
`flat X (projX X e S) a b = ∑_r e r a * c_r b` with `c_r b := ∑_{a'} e r a' * flat X S a' b` (`flat`, `projX`,
`splitW_glue`/`Equiv.apply_symm_apply`: `glue X a' ((splitW X).symm (a, b)) = (splitW X).symm (a', b)`).
Per column `x = flat X S · b`, `Px = ∑_r c_r e_r`:
* `∑_a (Px) a * x a = ∑_r c_r²` and `∑_a (Px) a ^ 2 = ∑_r c_r² · ‖e_r‖² = ∑_r c_r²` (orthogonality; for `e r = 0` both
  sides vanish since then `c_r = 0`; `Finset.sum_comm`, `Finset.mul_sum`);
* so `∑_a (Px) a * (x a - (Px) a) = 0` and `∑ x² = ∑ (Px)² + ∑ (x - Px)²` (expand `(Px + (x - Px))²`, `ring`).
Sum over `b` (`Finset.sum_add_distrib`). The column computation is the same as in `CutParseval` (`inner_orth`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Column Pythagoras for an orthonormal-or-zero family `e` on a finite index type: the projection
`Px a = ∑ r, e r a * c r` with `c r = ∑ a', e r a' * x a'` satisfies `‖x‖² = ‖Px‖² + ‖x - Px‖²`. -/
private theorem col_pyth {α : Type*} [Fintype α] {R : ℕ} {e : Fin R → α → ℝ} (he : OrthoZ e)
    (x : α → ℝ) :
    ∑ a, x a ^ 2 = ∑ a, (∑ r, e r a * ∑ a', e r a' * x a') ^ 2
      + ∑ a, (x a - ∑ r, e r a * ∑ a', e r a' * x a') ^ 2 := by
  obtain ⟨horth, hnorm⟩ := he
  have key : ∀ c : Fin R → ℝ, (∀ r, c r = ∑ a', e r a' * x a') →
      ∑ a, x a ^ 2 = ∑ a, (∑ r, e r a * c r) ^ 2 + ∑ a, (x a - ∑ r, e r a * c r) ^ 2 := by
    intro c hc
    -- `∑ a, P a * x a = ∑ r, c r * c r`
    have hPx : ∑ a, (∑ r, e r a * c r) * x a = ∑ r, c r * c r := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      calc ∑ a, e r a * c r * x a = c r * ∑ a, e r a * x a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by ring)
        _ = c r * c r := by rw [hc r]
    -- `∑ a, P a ^ 2 = ∑ r, c r * c r`, by orthogonality and the norms
    have hPP : ∑ a, (∑ r, e r a * c r) ^ 2 = ∑ r, c r * c r := by
      have h2 : ∀ a, (∑ r, e r a * c r) ^ 2 = ∑ r, ∑ s, c r * c s * (e r a * e s a) := by
        intro a
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      have h3 : ∀ s, ∑ a, c r * c s * (e r a * e s a) = c r * c s * ∑ a, e r a * e s a :=
        fun s => by rw [Finset.mul_sum]
      simp only [h3]
      rw [Finset.sum_eq_single r]
      · have hn : ∑ a, e r a * e r a = 1 ∨ e r = 0 := by
          rcases hnorm r with h | h
          · left; simpa [sq] using h
          · right; exact h
        rcases hn with h | h
        · rw [h, mul_one]
        · have hcr : c r = 0 := by rw [hc r, h]; simp
          rw [hcr]; ring
      · intro s _ hs
        rw [horth r s (Ne.symm hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hexp : ∀ a, (x a - ∑ r, e r a * c r) ^ 2
        = x a ^ 2 - 2 * ((∑ r, e r a * c r) * x a) + (∑ r, e r a * c r) ^ 2 := fun a => by ring
    have hsplit : ∑ a, (x a - ∑ r, e r a * c r) ^ 2
        = ∑ a, x a ^ 2 - 2 * ∑ a, (∑ r, e r a * c r) * x a + ∑ a, (∑ r, e r a * c r) ^ 2 := by
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit, hPx, hPP]
    ring
  exact key _ (fun r => rfl)

theorem tNormSq_projX_pyth (X : Finset κ) {R : ℕ} {e : Fin R → (SideA X → ι) → ℝ} (he : OrthoZ e)
    (S : (κ → ι) → ℝ) :
    tNormSq S = tNormSq (projX X e S) + tNormSq (S - projX X e S) := by
  -- the flattening of the projection: `flat (projX e S) a b = ∑ r, e r a * ∑ a', e r a' * flat S a' b`
  have hP : ∀ a b, flat X (projX X e S) a b = ∑ r, e r a * ∑ a', e r a' * flat X S a' b := by
    intro a b
    have hg : ∀ a' : SideA X → ι, glue X a' ((splitW X).symm (a, b)) = (splitW X).symm (a', b) := by
      intro a'
      unfold glue
      rw [Equiv.apply_symm_apply]
    simp only [flat, projX, Equiv.apply_symm_apply, hg]
  -- the flattening of the difference is the difference of the flattenings
  have hD : ∀ a b, flat X (S - projX X e S) a b = flat X S a b - flat X (projX X e S) a b :=
    fun a b => rfl
  -- column by column Pythagoras
  have hcol : ∀ b, ∑ a, flat X S a b ^ 2 = ∑ a, flat X (projX X e S) a b ^ 2
      + ∑ a, (flat X S a b - flat X (projX X e S) a b) ^ 2 := by
    intro b
    simp only [hP]
    exact col_pyth he (fun a => flat X S a b)
  rw [tNormSq_eq_flat X S, tNormSq_eq_flat X (projX X e S), tNormSq_eq_flat X (S - projX X e S)]
  simp only [hD]
  calc ∑ a, ∑ b, flat X S a b ^ 2 = ∑ b, ∑ a, flat X S a b ^ 2 := Finset.sum_comm
    _ = ∑ b, (∑ a, flat X (projX X e S) a b ^ 2
          + ∑ a, (flat X S a b - flat X (projX X e S) a b) ^ 2) :=
        Finset.sum_congr rfl (fun b _ => hcol b)
    _ = ∑ b, ∑ a, flat X (projX X e S) a b ^ 2
          + ∑ b, ∑ a, (flat X S a b - flat X (projX X e S) a b) ^ 2 := Finset.sum_add_distrib
    _ = ∑ a, ∑ b, flat X (projX X e S) a b ^ 2
          + ∑ a, ∑ b, (flat X S a b - flat X (projX X e S) a b) ^ 2 := by
        congr 1 <;> exact Finset.sum_comm

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: a permutation moving `0, 1, 2` to three distinct indices (`YbPermExist`)

Mathematics. For distinct `a, b, m : Fin (n+3)` there is `σ : Perm (Fin (n+3))` with `σ 0 = a`, `σ 1 = b`, `σ 2 = m`.
(EXTENSION.md B1: "Permuting indices ... costs only a fixed factor"; here it costs nothing.)

Proof plan (about 50 lines). Three swaps: `τ₁ := Equiv.swap 0 a`; `b' := τ₁ b`, `b' ≠ 0` (`τ₁ b = 0 ↔ b = a`,
`Equiv.swap_apply_eq_iff`/`Equiv.swap_apply_of_ne_of_ne`); `τ₂ := Equiv.swap 1 b'`; `m' := τ₂ (τ₁ m)`, `m' ≠ 0`,
`m' ≠ 1` (injectivity of `τ₂ ∘ τ₁` and `m ≠ a`, `m ≠ b`); `τ₃ := Equiv.swap 2 m'`; `σ := τ₁ * τ₂ * τ₃`
(`Equiv.Perm.mul_apply`). Then `σ 0 = τ₁ (τ₂ (τ₃ 0)) = τ₁ (τ₂ 0) = τ₁ 0 = a` (`Equiv.swap_apply_of_ne_of_ne`,
`Equiv.swap_apply_left`), `σ 1 = τ₁ b' = b` (`Equiv.swap_apply_self`), `σ 2 = τ₁ (τ₂ m') = τ₁ (τ₁ m) = m`
(`Equiv.swap_apply_right`, `Equiv.swap_swap`/`Equiv.swap_apply_self`). Distinctness of the literals
`(0 : Fin (n+3)) ≠ 1 ≠ 2`: `Fin.ext_iff`, `simp`/`omega`. (Alternative: `Equiv.extendSubtype`.)
-/

namespace GwExponent.Algebra

/-- Three distinct indices are the image of `0, 1, 2` under a permutation. -/
theorem yb_perm_exists {n : ℕ} {a b m : Fin (n + 3)} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) :
    ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = m := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by simp
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt] at this
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt] at this
  -- the image of `b` under the first swap is nonzero, since `b ≠ a`
  have hb0 : Equiv.swap (0 : Fin (n + 3)) a b ≠ 0 := by
    intro h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact hab h.symm
  -- the image of `m` under the first two swaps is neither `0` nor `1`
  have hm0 : Equiv.swap (1 : Fin (n + 3)) (Equiv.swap (0 : Fin (n + 3)) a b) (Equiv.swap 0 a m) ≠ 0 := by
    intro h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hb0),
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact ham h.symm
  have hm1 : Equiv.swap (1 : Fin (n + 3)) (Equiv.swap (0 : Fin (n + 3)) a b) (Equiv.swap 0 a m) ≠ 1 := by
    intro h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact hbm ((Equiv.swap (0 : Fin (n + 3)) a).injective h.symm)
  refine ⟨Equiv.swap 0 a * Equiv.swap 1 (Equiv.swap 0 a b) *
    Equiv.swap 2 (Equiv.swap 1 (Equiv.swap 0 a b) (Equiv.swap 0 a m)), ?_, ?_, ?_⟩
  · -- σ 0 = a: the later swaps fix 0
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h02 (Ne.symm hm0),
      Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hb0), Equiv.swap_apply_left]
  · -- σ 1 = b
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h12 (Ne.symm hm1), Equiv.swap_apply_left,
      Equiv.swap_apply_self]
  · -- σ 2 = m
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self, Equiv.swap_apply_self]

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvMul
import GwPaper.NvInv
import GwPaper.NvLog
import GwPaper.NvSqrt
import GwPaper.NvPi
import GwPaper.NvQtailHi

/-!
# Nv: soundness of the expression evaluator

`NvExpr.iv p e = some I` implies `Mem p I e.eval`.

Proof plan. `intro e; induction e with ...`, `intro I h`, `simp only [NvExpr.iv] at h`, then per constructor
`split at h` on the `match` of the sub-results (the `none` branches give `none = some I`, closed by
`simp at h` / `Option.noConfusion`), `Option.some.inj` (or `cases h`), and `simp only [NvExpr.eval]`:
* `rat n d`: `split_ifs at h with hd`; `mem_ivRat p n (Nat.pos_of_ne_zero hd)`.
* `pi`: `mem_ivPi`. `add`/`sub`/`neg`: `mem_ivAdd`, `mem_ivSub`, `mem_ivNeg`. `mul`: `mem_ivMul`.
* `div a b`: `mem_ivInv` gives `Mem p z (b.eval)⁻¹`; `mem_ivMul`; `div_eq_mul_inv`.
* `npow a k`: `mem_ivPow`. `exp`: `mem_ivExp`. `log`: `mem_ivLog`. `sqrt`: `mem_ivSqrt`.
* `rpow a b`: from `ivLog p x = some l`: `ivLog_pos` gives `0 < x.1`, and `x.1/2^p ≤ a.eval`, so
  `0 < a.eval`; `Real.rpow_def_of_pos : a ^ b = exp (log a * b)`; `mem_ivLog`, `mem_ivMul`, `mem_ivExp`.
* `qtail`/`bnd`/`ubnd`: the three components of `mem_ivQtail`.
-/

namespace GwPaper.Nv

theorem iv_sound (p : ℕ) : ∀ (e : NvExpr) {I : Iv}, NvExpr.iv p e = some I → Mem p I e.eval := by
  intro e
  induction e with
  | rat n d =>
    intro I h
    simp only [NvExpr.iv] at h
    split_ifs at h with hd
    cases h
    exact mem_ivRat p n (Nat.pos_of_ne_zero hd)
  | pi =>
    intro I h
    simp only [NvExpr.iv] at h
    cases h
    exact mem_ivPi p
  | add a b iha ihb =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x y hx hy
      cases h
      exact mem_ivAdd (iha hx) (ihb hy)
    · exact absurd h (by simp)
  | sub a b iha ihb =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x y hx hy
      cases h
      exact mem_ivSub (iha hx) (ihb hy)
    · exact absurd h (by simp)
  | mul a b iha ihb =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x y hx hy
      cases h
      exact mem_ivMul (iha hx) (ihb hy)
    · exact absurd h (by simp)
  | div a b iha ihb =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i z hz
        cases h
        have h1 := mem_ivMul (iha hx) (mem_ivInv (ihb hy) hz)
        simpa only [NvExpr.eval, div_eq_mul_inv] using h1
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | neg a iha =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x hx
      cases h
      exact mem_ivNeg (iha hx)
    · exact absurd h (by simp)
  | npow a k iha =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x hx
      cases h
      exact mem_ivPow (iha hx) k
    · exact absurd h (by simp)
  | exp a iha =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x hx
      exact mem_ivExp (iha hx) h
    · exact absurd h (by simp)
  | log a iha =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x hx
      exact mem_ivLog (iha hx) h
    · exact absurd h (by simp)
  | sqrt a iha =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x hx
      cases h
      exact mem_ivSqrt (iha hx)
    · exact absurd h (by simp)
  | rpow a b iha ihb =>
    intro I h
    simp only [NvExpr.iv] at h
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i l hl
        have hxm := iha hx
        have hpos : 0 < a.eval := by
          have h0 := ivLog_pos hl
          have h0R : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast h0
          have : (0 : ℝ) < (x.1 : ℝ) / 2 ^ p := by positivity
          exact lt_of_lt_of_le this hxm.1
        have h1 := mem_ivExp (mem_ivMul (mem_ivLog hxm hl) (ihb hy)) h
        simpa only [NvExpr.eval, Real.rpow_def_of_pos hpos] using h1
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | qtail tn td ln ld J =>
    intro I h
    simp only [NvExpr.iv] at h
    exact (mem_ivQtail h).1
  | bnd tn td ln ld J =>
    intro I h
    simp only [NvExpr.iv] at h
    exact (mem_ivQtail h).2.1
  | ubnd tn td ln ld J =>
    intro I h
    simp only [NvExpr.iv] at h
    exact (mem_ivQtail h).2.2

end GwPaper.Nv

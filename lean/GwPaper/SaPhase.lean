-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaPhase: the template phase is a DFT phase times a slice phase

Statements:
* `sa_phase_split`: `phase ((xy, k)) j = 2π k j / nInst + saPhC S xy j` (exact real identity).
* `sa_cexp_phase`: `e^{-i phase θ j} = e^{-2πi k j / nInst} · e^{-i saPhC S θ.1 j}` with `k = θ.2`
  (the first factor is exactly the kernel of `saDft nInst`).
* `sa_norm_cexp`: `‖e^{-i x}‖ = 1` for real `x`.
Source: `SgDefs.phase`, `freq`; `nInst = rate · TobsS`, `t_j = j / rate`, so
`2π f_k t_j = 2π · 20 j / rate + 2π k j / (rate · TobsS)` (the Fourier grid matches the instants exactly).

## Proof plan
* `sa_phase_split`: `unfold phase saPhC freq nInst`; `push_cast`; `field_simp`; `ring`
  (all denominators `rate = 1480`, `TobsS = 31536000` are positive numerals: `norm_num [rate, TobsS]`
  gives the `≠ 0` facts).
* `sa_cexp_phase`: `rw [sa_phase_split]`; `push_cast`; `← Complex.exp_add`; `congr 1`; `ring`
  (casts: `Complex.ofReal_add`, `Complex.ofReal_mul`, `Complex.ofReal_div`, `Complex.ofReal_natCast`,
  `Complex.ofReal_ofNat`).
* `sa_norm_cexp`: `← Complex.ofReal_neg`, `Complex.norm_exp_ofReal_mul_I`.
-/

noncomputable section

open Complex

namespace GwPaper.Sg

theorem sa_phase_split {S : ℕ} (θ : Tmpl S) (j : ℕ) :
    phase θ j = 2 * Real.pi * ((θ.2 : ℕ) : ℝ) * (j : ℝ) / (nInst : ℝ) + saPhC S θ.1 j := by
  simp only [phase, saPhC, freq, nInst, rate, TobsS]
  push_cast
  field_simp
  ring

theorem sa_cexp_phase {S : ℕ} (θ : Tmpl S) (j : ℕ) :
    Complex.exp (-(phase θ j : ℂ) * I) =
      Complex.exp (-(2 * (Real.pi : ℂ) * I * ((θ.2 : ℕ) : ℂ) * (j : ℂ) / (nInst : ℂ))) *
        Complex.exp (-(saPhC S θ.1 j : ℂ) * I) := by
  rw [sa_phase_split, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sa_norm_cexp (x : ℝ) : ‖Complex.exp (-(x : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

end GwPaper.Sg

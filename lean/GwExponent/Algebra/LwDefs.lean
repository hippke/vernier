-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# Part `Lw`: definitions (noise stability, the decay hypothesis NS)

Source: `SIGNDET.md` sect. 2 (Prop LW (b), Hypothesis NS, Thm H).

* `noiseStab f r = ∑_{S ≠ ∅} r^{|S|} f̂(S)²`: the noise stability `Stab_r f = E[f(x) f(x ∘ ε)] - (E f)²`
  (`ε` i.i.d. with mean `r`) in its Walsh form (the probabilistic form is NOT formalised; only the Walsh form is used).
  At `r = 1` it is `nullVar f` (Parseval, `LwStab`).
* `NoiseStabDecay f C₁ c₁ d`: hypothesis NS of the notes for one statistic of "size" `d`:
  `Stab_{1/2} f ≤ C₁ e^{-c₁ d} Var₀ f`. It is a named hypothesis (an open conjecture for the Hankel sign determinant;
  checked numerically in the notes for `d ≤ 50`); it is never hidden in a definition used elsewhere.

No theorem in this file (definitions only, no sorry).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Noise stability in Walsh form: `Stab_r f = ∑_{S ≠ ∅} r^{|S|} f̂(S)²`. -/
noncomputable def noiseStab (f : (ι → Bool) → ℝ) (r : ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty), r ^ S.card * walsh f S ^ 2

/-- Hypothesis NS(`c₁`, `C₁`) at size `d`: `Stab_{1/2} f ≤ C₁ e^{-c₁ d} Var₀ f`. -/
def NoiseStabDecay (f : (ι → Bool) → ℝ) (C₁ c₁ : ℝ) (d : ℕ) : Prop :=
  noiseStab f (1 / 2) ≤ C₁ * Real.exp (-(c₁ * (d : ℝ))) * nullVar f

end GwExponent.Algebra

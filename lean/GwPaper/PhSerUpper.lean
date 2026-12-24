-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhCubeDist

/-!
# Ph: light travel adds at most a factor `∝ S^{1/3}` to a sequential trace

Statement: for every `S` there is a placement of `S` stored values at bounded density (separation `a`) such that EVERY
sequential trace of `W` steps over them (each step a local operation or a read of one value) costs at most
`W (τ + 2√3 a (S^{1/3} + 1) / c)` in the round-trip cost model `traceCost` (gate delay `τ` per step plus the light-speed
round trip `2 · dist / c` per read, processor at the origin).

Meaning for the paper: the data-access argument only knows that a program reads `M` values and executes `≥ 1.5 M`
operations; a trace with exactly these counts costs `≤ 1.5 M (τ + 2√3 a (M^{1/3}+1)/c) = O(M^{4/3})`, so light travel
cannot raise the data-access floor above `M^{4/3}` (this is the "at most" in "at most D^2.8").

Source: the physical-limits notes sect. 2.3 (Theorem "Physical-Simulation Upper Bound": `t ≤ O(W S^{1/3}/(c ρ^{1/3}) + W/R)`).

Proof plan (~80 lines):
* Take `site i := embedZ P.a (cubePt (cubeSide S) i)`; separation is `cube_separated`.
* Each summand of `traceCost` is `≤ τ + 2√3 a (S^{1/3}+1)/c`: case `acc k = none` gives `τ + 0` (the bound term is `≥ 0`:
  `Real.sqrt_nonneg`, `Real.rpow_nonneg`, `P.ha`, `P.hc`); case `some i` uses `cube_dist_origin` and
  `div_le_div_of_nonneg_right`.
* `Finset.sum_le_sum` then `Finset.sum_const`, `Finset.card_fin`, `nsmul_eq_mul`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

theorem ser_upper (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) (S : ℕ) :
    ∃ site : Fin S → P3, Separated P.a site ∧
      ∀ (W : ℕ) (acc : Fin W → Option (Fin S)),
        traceCost P τ site acc ≤ W * (τ + 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c) := by
  refine ⟨fun i => embedZ P.a (cubePt (cubeSide S) i), cube_separated P S, ?_⟩
  intro W acc
  have hterm : ∀ k : Fin W,
      τ + (acc k).elim 0 (fun i => 2 * dist3 (embedZ P.a (cubePt (cubeSide S) i)) origin3 / P.c)
        ≤ τ + 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c := by
    intro k
    cases hk : acc k with
    | none =>
      show τ + 0 ≤ _
      have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hS : 0 ≤ (S : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg S) _
      have hnum : 0 ≤ 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h3) P.ha.le) (by linarith)
      have hK : 0 ≤ 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c :=
        div_nonneg hnum P.hc.le
      linarith
    | some i =>
      show τ + 2 * dist3 (embedZ P.a (cubePt (cubeSide S) i)) origin3 / P.c ≤ _
      have h1 := cube_dist_origin P S i
      have h2 : 2 * dist3 (embedZ P.a (cubePt (cubeSide S) i)) origin3 ≤
          2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
        linarith
      have h3 := div_le_div_of_nonneg_right h2 P.hc.le
      linarith
  unfold traceCost
  calc ∑ k : Fin W, (τ + (acc k).elim 0 (fun i => 2 * dist3 (embedZ P.a (cubePt (cubeSide S) i)) origin3 / P.c))
      ≤ ∑ _k : Fin W, (τ + 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c) :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = W * (τ + 2 * Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end GwPaper.Ph

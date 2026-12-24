-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhCubeDist

/-!
# Ph: a circuit of `W` nodes and depth `d` runs in time `(d+1)(τ + √3 a (W^{1/3}+1)/c)` with one site per node

Statement: for every circuit `G` on `W` nodes with a level function `lvl` (`u ∈ pred v → lvl u < lvl v`) there is a
placement of the nodes at separated sites (one bounded-size site per node: unbounded spatial parallelism) and a
physically valid schedule (`ValidSched`: gate delay `τ`, signals at speed `≤ c`) in which every node `v` finishes by
`(lvl v + 1) (τ + √3 a (W^{1/3} + 1) / c)`.

Meaning for the paper: with unbounded spatial parallelism, a computation of `W(D)` surrogate nodes of polylogarithmic
depth runs in time `W^{1/3} · polylog`, so work `D^{10.6}` gives wall-clock `D^{3.53 + o(1)}` ("would relax the exponent
toward D^3.5"); with the asymptotic work exponent `12` it gives `D^{4 + o(1)}`.

Source: the physical-limits notes sect. 2.4 Note 3 and Table 3 ("1 atom per template ... t = 2R(W_PB)/c ∝ W^{1/3}").
Deviation: the note ignores the circuit depth; the bound here carries the factor `d + 1`.

Proof plan (~100 lines):
* `pos v := embedZ P.a (cubePt (cubeSide W) v)`; separated by `cube_separated`.
* `Δ := √3 a (W^{1/3}+1) ≥ 0`, `tf v := (lvl v + 1) * (τ + Δ / c)`.
* `τ ≤ tf v`: `(lvl v + 1) ≥ 1` and `τ + Δ/c ≥ τ ≥ 0`.
* Edge `u ∈ pred v`: `cube_dist` gives `dist3 (pos u) (pos v) ≤ Δ`, so
  `tf u + dist/c + τ ≤ (lvl u + 2)(τ + Δ/c) ≤ (lvl v + 1)(τ + Δ/c)` using `lvl u + 1 ≤ lvl v` (cast `Nat.cast_le`),
  `div_le_div_of_nonneg_right`, `nlinarith`/`gcongr`.
* The final bound holds with equality.
-/

noncomputable section

namespace GwPaper.Ph

theorem dag_upper (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) {W : ℕ} (G : Dag W) (lvl : Fin W → ℕ)
    (hlvl : ∀ v, ∀ u ∈ G.pred v, lvl u < lvl v) :
    ∃ pos : Fin W → P3, Separated P.a pos ∧ ∃ tf : Fin W → ℝ, ValidSched P τ G pos tf ∧
      ∀ v, tf v ≤ ((lvl v : ℝ) + 1) * (τ + Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c) := by
  have hΔnn : 0 ≤ Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
    have h1 : (0 : ℝ) ≤ (W : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg W) _
    have h2 : 0 ≤ Real.sqrt 3 * P.a := mul_nonneg (Real.sqrt_nonneg 3) P.ha.le
    exact mul_nonneg h2 (by linarith)
  have hdivnn : 0 ≤ Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c :=
    div_nonneg hΔnn P.hc.le
  have hXnn : 0 ≤ τ + Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c := by
    linarith
  refine ⟨fun v => embedZ P.a (cubePt (cubeSide W) v), cube_separated P W,
    fun v => ((lvl v : ℝ) + 1) * (τ + Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c),
    ⟨?_, ?_⟩, fun v => le_refl _⟩
  · intro v
    have h1 : (1 : ℝ) ≤ (lvl v : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (lvl v : ℝ) := Nat.cast_nonneg _
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hXnn
    linarith
  · intro v u hu
    have hn : lvl u + 1 ≤ lvl v := hlvl v u hu
    have hnR : (lvl u : ℝ) + 1 + 1 ≤ (lvl v : ℝ) + 1 := by
      have : ((lvl u + 1 : ℕ) : ℝ) ≤ (lvl v : ℝ) := by exact_mod_cast hn
      push_cast at this
      linarith
    have hd := cube_dist P W u v
    have hdc := div_le_div_of_nonneg_right hd P.hc.le
    have hkey := mul_le_mul_of_nonneg_right hnR hXnn
    dsimp only
    nlinarith [hdc, hkey, hXnn]

end GwPaper.Ph

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhCell
import GwPaper.PhLattice

/-!
# Ph: light-cone packing bound and the parallel data-access floor

Statements:
* `card_le_of_within_finset` / `card_le_of_within`: at most `(4r/a + 3)³` points that are pairwise `≥ a` apart lie within
  Euclidean distance `r` of a point `x`;
* `cone_floor`: equivalently `a (M^{1/3} - 3) ≤ 4 r` for `M` such points;
* `par_read_floor`: in the parallel data-access model `ParRead` (unbounded parallelism, light speed `c`), a decision that
  depends on `M` stored values needs `a (M^{1/3} - 3) ≤ 4 c T`, i.e. time `∝ M^{1/3}`.

Source: the physical-limits notes sect. 2.2 item 1 ("3D causal light-cone, t ≥ 2R/c ∝ m^{1/3}") and Table 3 row 3.

Proof plan (~150 lines):
* `card_le_of_within_finset`: cells `cell (a/2) (y i)` are injective (`cell_injective_of_separated`, then `.injOn`).
  For `i ∈ s`: `dist3_ge_cell` gives `a/2 (d_i - 1) ≤ dist3 (y i) x ≤ r`, hence `(d_i:ℝ) ≤ 2r/a + 1`, so
  `d_i ≤ k := ⌊2r/a⌋₊ + 1` (`Nat.le_floor`, `Nat.cast_add_one`, `div_le_iff₀`). `card_le_of_supDist_le_finset` gives
  `s.card ≤ (2k+1)^3`; cast and use `(2k+1 : ℝ) ≤ 2(2r/a + 1) + 1 = 4r/a + 3` (`Nat.floor_le`, `0 ≤ 2r/a`) and
  `pow_le_pow_left`.
* `card_le_of_within`: `s = Finset.univ`, `Finset.card_univ`, `Fintype.card_fin`.
* `cone_floor`: from `M ≤ (4r/a+3)^3` take cube roots: `M^(1/3) ≤ 4r/a + 3` (`Real.rpow_le_rpow` with exponent `1/3`,
  `Real.pow_rpow_inv_natCast` or `← Real.rpow_natCast`, `← Real.rpow_mul`), multiply by `a > 0`.
* `par_read_floor`: `cone_floor` with `r = c * T ≥ 0` (`R.hT`, `R.causal`), `mul_assoc`.
-/

noncomputable section

namespace GwPaper.Ph

theorem card_le_of_within_finset (P : Phys) {ι : Type*} (y : ι → P3) (hy : Separated P.a y) (s : Finset ι)
    (x : P3) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, dist3 (y i) x ≤ r) :
    (s.card : ℝ) ≤ (4 * r / P.a + 3) ^ 3 := by
  have ha := P.ha
  have hinj := cell_injective_of_separated P hy
  set k : ℕ := ⌊2 * r / P.a⌋₊ + 1 with hk
  have hr2 : 0 ≤ 2 * r / P.a := by positivity
  have hk1 : ∀ i ∈ s, supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) ≤ k := by
    intro i hi
    have h1 := dist3_ge_cell P.a ha (y i) x
    have h2 := h i hi
    have h3 : ((supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) : ℕ) : ℝ) ≤ 2 * r / P.a + 1 := by
      have : P.a / 2 * ((supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) : ℝ) - 1) ≤ r := le_trans h1 h2
      have h4 : ((supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) : ℝ) - 1) ≤ 2 * r / P.a := by
        rw [le_div_iff₀ ha]; nlinarith
      linarith
    have h5 := Nat.lt_floor_add_one (2 * r / P.a)
    have h6 : ((supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) : ℕ) : ℝ) < (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith
    have h7 : supDistZ (cell (P.a / 2) (y i)) (cell (P.a / 2) x) < k + 1 := by exact_mod_cast h6
    omega
  have hc := card_le_of_supDist_le_finset s (fun i => cell (P.a / 2) (y i)) hinj.injOn
    (cell (P.a / 2) x) k hk1
  have hc' : (s.card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hc
  have hf := Nat.floor_le hr2
  have hle : ((2 * k + 1 : ℕ) : ℝ) ≤ 4 * r / P.a + 3 := by
    rw [hk]; push_cast
    have : 4 * r / P.a = 2 * (2 * r / P.a) := by ring
    rw [this]; linarith
  refine le_trans hc' ?_
  exact pow_le_pow_left₀ (by positivity) hle 3

theorem card_le_of_within (P : Phys) {M : ℕ} (y : Fin M → P3) (hy : Separated P.a y) (x : P3) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ i, dist3 (y i) x ≤ r) : (M : ℝ) ≤ (4 * r / P.a + 3) ^ 3 := by
  have := card_le_of_within_finset P y hy Finset.univ x r hr (fun i _ => h i)
  simpa using this

theorem cone_floor (P : Phys) {M : ℕ} (y : Fin M → P3) (hy : Separated P.a y) (x : P3) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ i, dist3 (y i) x ≤ r) : P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) - 3) ≤ 4 * r := by
  have ha := P.ha
  have h1 := card_le_of_within P y hy x r hr h
  have h2 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ ((4 * r / P.a + 3) ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((4 * r / P.a + 3) ^ 3) ^ ((1 : ℝ) / 3) = 4 * r / P.a + 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h3] at h2
  have h4 : (M : ℝ) ^ ((1 : ℝ) / 3) - 3 ≤ 4 * r / P.a := by linarith
  rw [le_div_iff₀ ha] at h4
  linarith

/-- Parallel light-cone floor for data access: time `≥ a (M^{1/3} - 3) / (4c)`. -/
theorem par_read_floor (P : Phys) {M : ℕ} (R : ParRead P M) :
    P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) - 3) ≤ 4 * P.c * R.T := by
  have := cone_floor P R.site R.sep R.out (P.c * R.T) (mul_nonneg P.hc.le R.hT) R.causal
  linarith

end GwPaper.Ph

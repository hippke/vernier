-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcCoord`: coordinates of `yeF` and of the pieces

Statements:
* `yc_sgn_abs`: `|yeSgn b| = 1`; `yc_net_cast`: `(yeNet ε : ℝ) = ∑ᵢ yeSgn (εᵢ)`;
  `yc_net_abs`: `yeNet ε ≠ 0 → 1 ≤ |(yeNet ε : ℝ)|`.
* `yc_yeF_fst`, `yc_yeF_snd_fst`: the first two output coordinates `∑ εᵢ xᵢ` and `∑ εᵢ xᵢ²/2`.
* `yc_piece_coord`: on `yePiece a b m R c δ` every coordinate lies in `[c, c + 3R]`
  (`x a ∈ [c, c+R)`, `x b ≤ x a + 2R`, `x a ≤ x i ≤ x b`).
* `yc_piece_scaled`: on the piece with translation `c = jR` (`R > 0`), with `u i = x i / R - j ∈ [0, 3]`:
  `(yeF ε x).1 / R = s j + U₁`, `(yeF ε x).2.1 / R² = s j²/2 + j U₁ + U₂` where `s = yeNet ε`,
  `U₁ = ∑ εᵢ uᵢ`, `U₂ = ∑ εᵢ uᵢ²/2`, and `|U₁| ≤ 3k`, `|U₂| ≤ 9k/2`.

Source: EXTENSION.md B2 ("Translate and scale `t_i = R(j + x_i)`").

Proof plan:
* `yc_sgn_abs`: `cases b <;> simp [yeSgn]`.
* `yc_net_cast`: `unfold yeNet yeSgn; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp`.
* `yc_net_abs`: `Int.one_le_abs hε` and `Int.cast_abs` / `exact_mod_cast`.
* `yc_yeF_fst`: `unfold yeF cubicp`; `Prod.fst_sum` (`Finset.sum` commutes with `Prod.fst`), `Prod.smul_fst`,
  `smul_eq_mul`. `yc_yeF_snd_fst`: the same with `Prod.snd_sum` twice.
* `yc_piece_coord`: unpack `hx : x ∈ yePiece ...` (`simp only [yePiece, Set.mem_ofPred_eq] at hx`), obtain
  `⟨hab, hR1, hR2, hc1, hc2, -⟩`; `c ≤ x a ≤ x i` and `x i ≤ x b ≤ x a + 2R < c + 3R`; `linarith`.
* `yc_piece_scaled`: let `u i := x i / R - j`; then `x i = R (j + u i)` (`field_simp`). By `yc_yeF_fst`,
  `(yeF ε x).1 / R = ∑ εᵢ (j + uᵢ)` (`Finset.sum_div`, `mul_div_assoc`), `= j ∑ εᵢ + ∑ εᵢ uᵢ`
  (`mul_add`, `Finset.sum_add_distrib`, `Finset.mul_sum`) and `yc_net_cast`. For the second coordinate
  `xᵢ²/(2R²) = (j + uᵢ)²/2 = j²/2 + j uᵢ + uᵢ²/2` (`ring`), then the same sum manipulations.
  Bounds: `0 ≤ uᵢ ≤ 3` from `yc_piece_coord` (`div_le_iff₀`, `le_div_iff₀`), `|εᵢ uᵢ| ≤ 3` (`abs_mul`, `yc_sgn_abs`),
  `Finset.abs_sum_le_sum_abs`, `Finset.sum_le_card_nsmul`/`Finset.sum_const`, `Finset.card_fin`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sign `yeSgn b` has absolute value one. -/
theorem yc_sgn_abs (b : Bool) : |yeSgn b| = 1 := by
  cases b <;> simp [yeSgn]

/-- The net sign `yeNet ε` cast to `ℝ` is the sum of the signs `yeSgn (ε i)`. -/
theorem yc_net_cast {k : ℕ} (ε : Fin k → Bool) : (yeNet ε : ℝ) = ∑ i, yeSgn (ε i) := by
  unfold yeNet yeSgn
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- A nonzero net sign has absolute value at least one. -/
theorem yc_net_abs {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) : 1 ≤ |(yeNet ε : ℝ)| := by
  have h : (1 : ℤ) ≤ |yeNet ε| := Int.one_le_abs hε
  have h' : (1 : ℝ) ≤ ((|yeNet ε| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at h'
  exact h'

/-- The first output coordinate of `yeF ε x` is `∑ εᵢ xᵢ`. -/
theorem yc_yeF_fst {k : ℕ} (ε : Fin k → Bool) (x : Fin k → ℝ) :
    (yeF ε x).1 = ∑ i, yeSgn (ε i) * x i := by
  simp [yeF, cubicp, Prod.fst_sum, smul_eq_mul]

/-- The second output coordinate of `yeF ε x` is `∑ εᵢ xᵢ²/2`. -/
theorem yc_yeF_snd_fst {k : ℕ} (ε : Fin k → Bool) (x : Fin k → ℝ) :
    (yeF ε x).2.1 = ∑ i, yeSgn (ε i) * (x i ^ 2 / 2) := by
  simp [yeF, cubicp, Prod.snd_sum, Prod.fst_sum, smul_eq_mul]

/-- Every coordinate of a point of `yePiece a b m R c δ` lies in `[c, c + 3R]`. -/
theorem yc_piece_coord {k : ℕ} {a b m : Fin k} {R c δ : ℝ} {x : Fin k → ℝ}
    (hx : x ∈ yePiece a b m R c δ) (i : Fin k) : c ≤ x i ∧ x i ≤ c + 3 * R := by
  simp only [yePiece, Set.mem_ofPred_eq] at hx
  obtain ⟨hmin, -, hR2, hc1, hc2, -⟩ := hx
  constructor
  · linarith [(hmin i).1]
  · linarith [(hmin i).2]

/-- On the piece with translation `jR`, the scaled coordinates `u i = x i / R - j` lie in `[0, 3]`. -/
private lemma yc_u_bounds {k : ℕ} {a b m : Fin k} {R δ : ℝ} (hR : 0 < R) (j : ℤ) {x : Fin k → ℝ}
    (hx : x ∈ yePiece a b m R ((j : ℝ) * R) δ) (i : Fin k) :
    0 ≤ x i / R - j ∧ x i / R - j ≤ 3 := by
  obtain ⟨h1, h2⟩ := yc_piece_coord hx i
  constructor
  · have : (j : ℝ) ≤ x i / R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  · have : x i / R ≤ (j : ℝ) + 3 :=
      (div_le_iff₀ hR).mpr (by linarith [show ((j : ℝ) + 3) * R = (j : ℝ) * R + 3 * R by ring])
    linarith

/-- Scaled coordinates on a translated piece: the first two output coordinates in terms of `uᵢ = xᵢ/R - j`,
with the bounds `|U₁| ≤ 3k` and `|U₂| ≤ 9k/2`. -/
theorem yc_piece_scaled {k : ℕ} (ε : Fin k → Bool) {a b m : Fin k} {R δ : ℝ} (hR : 0 < R) (j : ℤ)
    {x : Fin k → ℝ} (hx : x ∈ yePiece a b m R ((j : ℝ) * R) δ) :
    (yeF ε x).1 / R = (yeNet ε : ℝ) * j + ∑ i, yeSgn (ε i) * (x i / R - j) ∧
    (yeF ε x).2.1 / R ^ 2 = (yeNet ε : ℝ) * (j : ℝ) ^ 2 / 2 + (j : ℝ) * ∑ i, yeSgn (ε i) * (x i / R - j) +
      ∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2) ∧
    |∑ i, yeSgn (ε i) * (x i / R - j)| ≤ 3 * (k : ℝ) ∧
    |∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2)| ≤ 9 * (k : ℝ) / 2 := by
  have hR' : R ≠ 0 := hR.ne'
  have hu := fun i => yc_u_bounds hR j hx i
  have e : ∀ i, yeSgn (ε i) * x i / R = yeSgn (ε i) * (x i / R) := fun i => mul_div_assoc _ _ _
  have h1 : (yeF ε x).1 / R = (yeNet ε : ℝ) * j + ∑ i, yeSgn (ε i) * (x i / R - j) := by
    rw [yc_yeF_fst, yc_net_cast, Finset.sum_div]
    simp only [e, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have key : ∀ i, yeSgn (ε i) * (x i ^ 2 / 2) / R ^ 2 =
      yeSgn (ε i) * ((j : ℝ) ^ 2 / 2) + (j : ℝ) * (yeSgn (ε i) * (x i / R - j)) +
        yeSgn (ε i) * ((x i / R - j) ^ 2 / 2) := by
    intro i
    field_simp
    ring
  have h2 : (yeF ε x).2.1 / R ^ 2 = (yeNet ε : ℝ) * (j : ℝ) ^ 2 / 2 + (j : ℝ) * ∑ i, yeSgn (ε i) * (x i / R - j) +
      ∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2) := by
    rw [yc_yeF_snd_fst, Finset.sum_div]
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, yc_net_cast]
    ring
  have hb1 : |∑ i, yeSgn (ε i) * (x i / R - j)| ≤ 3 * (k : ℝ) := by
    calc |∑ i, yeSgn (ε i) * (x i / R - j)|
        ≤ ∑ i, |yeSgn (ε i) * (x i / R - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (3 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, yc_sgn_abs, one_mul]
          exact abs_le.mpr ⟨by linarith [(hu i).1], (hu i).2⟩
      _ = 3 * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hb2 : |∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2)| ≤ 9 * (k : ℝ) / 2 := by
    calc |∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2)|
        ≤ ∑ i, |yeSgn (ε i) * ((x i / R - j) ^ 2 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (9 : ℝ) / 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, yc_sgn_abs, one_mul, abs_of_nonneg (by positivity)]
          nlinarith [(hu i).1, (hu i).2]
      _ = 9 * (k : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨h1, h2, hb1, hb2⟩

end GwExponent.Algebra

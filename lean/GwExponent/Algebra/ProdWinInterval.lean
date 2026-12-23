-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# One-dimensional covering of a scaled torus interval by native intervals (package `ProdWinInterval`)

Let `M, M' ≥ 1`, `s > 0`, `P` natural with `M' ≤ P s M`, and `|s X| ≤ 1/4`. If `s X ∈ z + [0, 1/M)` on the torus
(`fract (s X - z) < 1/M`), then `X ∈ zc s M' z i p + [0, 1/M')` on the torus for some `i : Fin 2`, `p < P`.
(`s X - z ∈ k + [0, 1/M)` with `k = ⌊s X - z⌋ ∈ {k₀, k₀ + 1}`, `k₀ = ⌊-1/4 - z⌋`, because `s X ∈ [-1/4, 1/4]`;
then `X` lies in an interval of length `1/(s M) ≤ P/M'`, cut into `P` pieces of length `1/M'`.)
Source: proof device for FACTORS Lemma 1.1 (b) ("the pulled-back box is covered by native boxes"); the notes
omit the two integer translates `i ∈ {0, 1}` (constant `8` becomes `64`, harmless).

Proof plan.
1. Let `k = ⌊s X - z⌋`, so `0 ≤ s X - z - k < 1/M` (`Int.fract`, `Int.floor_le`, hypothesis).
2. `k₀ ≤ k ≤ k₀ + 1`: `Int.floor_mono` on `-1/4 - z ≤ s X - z`; and `k ≤ s X - z ≤ 1/4 - z < k₀ + 3/2`
   (`Int.lt_floor_add_one`), so `k < k₀ + 2` (`Int.cast_lt`). Put `i = k - k₀` (`Fin 2`, via `Int.toNat`).
3. `0 ≤ X - (z + k)/s < 1/(s M) ≤ P/M'` (`div_le_div_iff`, `hs`). Let `p = ⌊(X - (z+k)/s) M'⌋₊ < P`
   (`Nat.floor_lt`), and `0 ≤ X - zc … < 1/M'` (`Nat.floor_le`, `Nat.lt_floor_add_one`).
4. `Int.fract u = u` for `0 ≤ u < 1` (`Int.fract_eq_self`), `1/M' ≤ 1`.
-/

open Finset

namespace GwExponent.Algebra

theorem cover_1d {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M') {s X z : ℝ} (hs : 0 < s) {P : ℕ}
    (hP : (M' : ℝ) ≤ P * s * M) (hX : |s * X| ≤ 1 / 4) (h : Int.fract (s * X - z) < 1 / (M : ℝ)) :
    ∃ i : Fin 2, ∃ p : Fin P, Int.fract (X - zc s M' z i p) < 1 / (M' : ℝ) := by
  classical
  have hsX := abs_le.mp hX
  have hMpos : (0 : ℝ) < M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hM'pos : (0 : ℝ) < M' := by
    have : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
    linarith
  have hM'1 : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  have hPpos : (0 : ℝ) < P := by
    by_contra hc
    have hP0 : (P : ℝ) ≤ 0 := not_lt.mp hc
    nlinarith [mul_pos hs hMpos, (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  -- Step 1: the integer part k of s X - z, and its position relative to k₀.
  set k : ℤ := ⌊s * X - z⌋ with hk_def
  set k₀ : ℤ := ⌊-1 / 4 - z⌋ with hk₀_def
  have hfr : s * X - z - (k : ℝ) < 1 / (M : ℝ) := by
    rw [← Int.self_sub_floor] at h
    exact h
  have hk0 : k₀ ≤ k := Int.floor_mono (by linarith [hsX.1])
  have hk2 : k < k₀ + 2 := by
    have a1 : (k : ℝ) ≤ s * X - z := Int.floor_le _
    have a2 : -1 / 4 - z < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have : (k : ℝ) < (k₀ : ℝ) + 2 := by linarith [hsX.2]
    exact_mod_cast this
  -- Step 2: the index i = k - k₀ in {0, 1}.
  let i : Fin 2 := ⟨(k - k₀).toNat, by omega⟩
  have hi' : ((i : ℕ) : ℤ) = k - k₀ := Int.toNat_of_nonneg (by omega)
  have hi : ((i : ℕ) : ℝ) = (k : ℝ) - (k₀ : ℝ) := by
    have : (((i : ℕ) : ℤ) : ℝ) = ((k - k₀ : ℤ) : ℝ) := by rw [hi']
    push_cast at this
    exact this
  -- Step 3: w = X - (z + k)/s lies in [0, 1/(s M)).
  set w : ℝ := X - (z + k) / s with hw_def
  have hsw : s * w = s * X - z - k := by
    rw [hw_def]
    field_simp
    ring
  have hw0 : 0 ≤ w := by
    have h1 : 0 ≤ s * X - z - (k : ℝ) := by
      have := Int.fract_nonneg (s * X - z)
      rw [← Int.self_sub_floor] at this
      exact this
    have : 0 ≤ s * w := by rw [hsw]; exact h1
    exact nonneg_of_mul_nonneg_right (by linarith [this]) hs
  have hsw1 : s * w * M < 1 := by
    have : s * w < 1 / (M : ℝ) := by rw [hsw]; exact hfr
    exact (lt_div_iff₀ hMpos).mp this
  have hwM0 : 0 ≤ w * M' := mul_nonneg hw0 hM'pos.le
  have hwM : w * M' < P := by
    have e1 : (M' : ℝ) * w ≤ (P : ℝ) * s * M * w := mul_le_mul_of_nonneg_right hP hw0
    have e2 : (P : ℝ) * (s * w * M) < (P : ℝ) * 1 := mul_lt_mul_of_pos_left hsw1 hPpos
    nlinarith [e1, e2]
  -- Step 4: the native interval index p = ⌊w M'⌋₊ < P.
  set p : ℕ := ⌊w * M'⌋₊ with hp_def
  have hp : p < P := (Nat.floor_lt hwM0).mpr hwM
  refine ⟨i, ⟨p, hp⟩, ?_⟩
  show Int.fract (X - zc s M' z i p) < 1 / (M' : ℝ)
  -- Step 5: X - zc = w - p/M' lies in [0, 1/M').
  have hzc : zc s M' z i p = (z + k) / s + (p : ℝ) / M' := by
    unfold zc
    rw [hi]
    ring
  have hlo : (p : ℝ) / M' ≤ w := by
    rw [div_le_iff₀ hM'pos]
    exact Nat.floor_le hwM0
  have hhi : w * M' < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : X - zc s M' z i p = w - (p : ℝ) / M' := by
    rw [hzc, hw_def]
    ring
  have hnn : 0 ≤ X - zc s M' z i p := by
    rw [hdiff]; linarith
  have hlt : X - zc s M' z i p < 1 / (M' : ℝ) := by
    rw [hdiff]
    have e : w - (p : ℝ) / M' = (w * M' - p) / M' := by
      field_simp
    rw [e]
    apply (div_lt_div_iff_of_pos_right hM'pos).mpr
    linarith
  have h1M' : 1 / (M' : ℝ) ≤ 1 := by
    rw [div_le_one hM'pos]
    exact hM'1
  rw [Int.fract_eq_self.mpr ⟨hnn, by linarith⟩]
  exact hlt

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs
import GwExponent.Streaming.LargeSieve

/-!
# One-dimensional Fejér-type kernel and its box majorant (package `BoxKernel`)

`fejer M u = |∑_{p<2M} e(pu)|² ≤ min(4M², 1/(4‖u‖²))` (`‖u‖` = distance to `ℤ`). On the box
`fract u ∈ [b/M, (b+1)/M)` it is at most `kerB M b`, and `∑_{b<M} kerB M b ≤ 9 M²`.

Source: ORDERED.md sect. 1 ("Fejér majorant ... inverse-square tails ... row sums"); LOWER.md Lemma 1.4.

Proof plan.
1. `fejer_le`: triangle inequality, `norm_ee`-style `‖cexp x‖ = 1` (`Complex.norm_exp_ofReal_mul_I`),
   `Finset.card_range`.
2. Away from the end boxes: geometric sum `|∑_{p<N} e(pu)| ≤ 2/|1 - e(u)| = 1/|sin πu|`
   (`geom_sum_eq`, `Complex.norm_exp_I_mul_sub_one`-type identity, or reuse
   `GwExponent.Streaming.LargeSieveAux.norm_geom_sum_sq_le` which gives `≤ 1/(4u²)`-type bounds for
   `0 < u ≤ 1/2`), `Real.mul_le_sin` (`(2/π)x ≤ sin x`), periodicity in `u` (`Int.fract`,
   `cexp (p * (u + k)) = cexp (p * u)` for integers `k`), symmetry `fejer_neg`.
   If `b = ⌊M fract u⌋₊` with `1 ≤ b ≤ M - 2` then `dist(u, ℤ) ≥ min(b, M-1-b)/M`
   (`Nat.floor_le`, `Nat.lt_floor_add_one`).
3. `sum_kerB_le`: the two end boxes give `≤ 8M²`; the others `≤ 2 · (M²/4) ∑_{k≥1} 1/k² ≤ M²`
   (`∑_{k=1}^K 1/k² ≤ 2 - 1/K` by induction, as `inv_sq_le_telescope` in `Streaming/LargeSieve.lean`).
-/

open Finset

namespace GwExponent.Algebra

/-- Integer shifts do not change the kernel: `e(p (u + n)) = e(p u)` for `n ∈ ℤ`. -/
private lemma fejer_add_int (M : ℕ) (u : ℝ) (n : ℤ) : fejer M (u + n) = fejer M u := by
  have key : ∀ p : ℕ, cexp ((p : ℝ) * (u + n)) = cexp ((p : ℝ) * u) := by
    intro p
    have h1 : cexp ((p : ℝ) * (u + n)) = cexp ((p : ℝ) * u) *
        Complex.exp (((p * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      unfold cexp
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold fejer
  simp only [key]

/-- The kernel is even: `fejer M (-u) = fejer M u`. -/
theorem fejer_neg (M : ℕ) (u : ℝ) : fejer M (-u) = fejer M u := by
  have key : ∀ p : ℕ, cexp ((p : ℝ) * -u) = starRingEnd ℂ (cexp ((p : ℝ) * u)) := fun p => by
    rw [mul_neg]
    exact GwExponent.Streaming.LargeSieveAux.ee_neg ((p : ℝ) * u)
  unfold fejer
  simp only [key]
  rw [← map_sum, Complex.norm_conj]

/-- Nonnegativity of the kernel. -/
theorem fejer_nonneg (M : ℕ) (u : ℝ) : 0 ≤ fejer M u := by
  unfold fejer
  positivity

/-- Trivial bound `|∑_{p<2M} e(pu)| ≤ 2M`. -/
theorem fejer_le (M : ℕ) (u : ℝ) : fejer M u ≤ 4 * (M : ℝ) ^ 2 := by
  unfold fejer
  have h := GwExponent.Streaming.LargeSieveAux.norm_geom_sum_le (2 * M) u
  have h2 : ‖∑ p ∈ range (2 * M), cexp ((p : ℝ) * u)‖ ≤ 2 * (M : ℝ) := by
    push_cast at h
    exact h
  have h0 := norm_nonneg (∑ p ∈ range (2 * M), cexp ((p : ℝ) * u))
  nlinarith [mul_le_mul h2 h2 h0 (by positivity)]

/-- Geometric-sum bound `fejer M t ≤ 1/(4t²)` for `0 < t ≤ 1/2`. -/
private lemma fejer_le_inv (M : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    fejer M t ≤ 1 / (4 * t ^ 2) := by
  unfold fejer
  exact GwExponent.Streaming.LargeSieveAux.norm_geom_sum_sq_le (2 * M) ht0 ht

/-- If `s ≤ min(fract u, 1 - fract u)` with `s > 0`, then `fejer M u ≤ 1/(4s²)`. -/
private lemma fejer_le_sq (M : ℕ) (u s : ℝ) (hs : 0 < s) (hs1 : s ≤ Int.fract u)
    (hs2 : s ≤ 1 - Int.fract u) : fejer M u ≤ 1 / (4 * s ^ 2) := by
  have hu : fejer M u = fejer M (Int.fract u) := by
    have h := fejer_add_int M (Int.fract u) ⌊u⌋
    rw [Int.fract_add_floor] at h
    exact h
  rw [hu]
  rcases le_total (Int.fract u) (1 / 2) with h | h
  · calc fejer M (Int.fract u) ≤ 1 / (4 * (Int.fract u) ^ 2) :=
          fejer_le_inv M (by linarith) h
      _ ≤ 1 / (4 * s ^ 2) :=
          one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos hs 2)) (by nlinarith)
  · have hfn : fejer M (Int.fract u) = fejer M (1 - Int.fract u) := by
      have h1 := fejer_add_int M (-Int.fract u) 1
      rw [Int.cast_one, fejer_neg] at h1
      have e : (1 : ℝ) - Int.fract u = -Int.fract u + 1 := by ring
      rw [e, h1]
    rw [hfn]
    calc fejer M (1 - Int.fract u) ≤ 1 / (4 * (1 - Int.fract u) ^ 2) :=
          fejer_le_inv M (by linarith) (by linarith)
      _ ≤ 1 / (4 * s ^ 2) :=
          one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos hs 2)) (by nlinarith)

/-- Box majorant: on the box `b` the kernel is at most `kerB M b`. -/
theorem fejer_le_kerB (M : ℕ) (hM : 1 ≤ M) (u : ℝ) :
    fejer M u ≤ kerB M ⌊(M : ℝ) * Int.fract u⌋₊ := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlow : ((⌊(M : ℝ) * Int.fract u⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) * Int.fract u :=
    Nat.floor_le (by have := Int.fract_nonneg u; positivity)
  have hup : (M : ℝ) * Int.fract u < ((⌊(M : ℝ) * Int.fract u⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  generalize ⌊(M : ℝ) * Int.fract u⌋₊ = b at hlow hup ⊢
  unfold kerB
  by_cases hA : b = 0 ∨ M ≤ b + 1
  · rw [if_pos hA]
    exact fejer_le M u
  · rw [if_neg hA]
    have h0 : b ≠ 0 := fun h => hA (Or.inl h)
    have hlt : b + 1 < M := by
      have : ¬ M ≤ b + 1 := fun h => hA (Or.inr h)
      omega
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hc1 : (1 : ℝ) ≤ (M : ℝ) - 1 - b := by
      have : ((b + 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (show b + 2 ≤ M by omega)
      push_cast at this
      linarith
    set m : ℝ := min (b : ℝ) ((M : ℝ) - 1 - b) with hm
    have hm1 : 1 ≤ m := le_min hb1 hc1
    have hmb : m ≤ b := min_le_left _ _
    have hmc : m ≤ (M : ℝ) - 1 - b := min_le_right _ _
    have hs0 : 0 < m / M := div_pos (by linarith) hMpos
    have hs1 : m / M ≤ Int.fract u := by
      rw [div_le_iff₀ hMpos]
      linarith
    have hs2 : m / M ≤ 1 - Int.fract u := by
      rw [div_le_iff₀ hMpos]
      nlinarith
    refine le_trans (fejer_le_sq M u (m / M) hs0 hs1 hs2) (le_of_eq ?_)
    have hm0 : m ≠ 0 := ne_of_gt (by linarith)
    have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    field_simp

/-- `kerB` is nonnegative. -/
theorem kerB_nonneg (M b : ℕ) : 0 ≤ kerB M b := by
  unfold kerB
  split_ifs <;> positivity

/-- Partial sums of `1/b²` (with `1/0 = 0`) are at most `2`, by telescoping. -/
private lemma harm_sum_le (N : ℕ) : ∑ b ∈ range N, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ n : ℕ, ∑ b ∈ range (n + 1), ((b : ℝ) ^ 2)⁻¹ ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have ht := GwExponent.Streaming.LargeSieveAux.inv_sq_le_telescope hx
      rw [one_div] at ht
      push_cast
      linarith
  cases N with
  | zero => simp
  | succ n =>
    have h2 : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
    linarith [key n]

/-- Per-box bound: the two end boxes give `4M²` each, the middle boxes `M²/4 (b⁻² + (M-1-b)⁻²)`. -/
private lemma kerB_term (M b : ℕ) (hb : b < M) (hM : 1 ≤ M) :
    kerB M b ≤ 4 * (M : ℝ) ^ 2 * ((if b = 0 then 1 else 0) + (if b = M - 1 then 1 else 0))
      + (M : ℝ) ^ 2 / 4 * (((b : ℝ) ^ 2)⁻¹ + (((M - 1 - b : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hcast : ((M - 1 - b : ℕ) : ℝ) = (M : ℝ) - 1 - b := by
    rw [Nat.cast_sub (show b ≤ M - 1 by omega), Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  unfold kerB
  rw [hcast]
  by_cases hA : b = 0 ∨ M ≤ b + 1
  · rw [if_pos hA]
    have he : (1 : ℝ) ≤ (if b = 0 then (1 : ℝ) else 0) + (if b = M - 1 then (1 : ℝ) else 0) := by
      rcases hA with h | h
      · rw [if_pos h]
        have : (0 : ℝ) ≤ (if b = M - 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have h' : b = M - 1 := by omega
        rw [if_pos h']
        have : (0 : ℝ) ≤ (if b = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    have ha : 0 ≤ (M : ℝ) ^ 2 / 4 * (((b : ℝ) ^ 2)⁻¹ + (((M : ℝ) - 1 - b) ^ 2)⁻¹) := by
      positivity
    have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2)
    linarith
  · rw [if_neg hA]
    have h0 : b ≠ 0 := fun h => hA (Or.inl h)
    have hne : b ≠ M - 1 := by
      have : ¬ M ≤ b + 1 := fun h => hA (Or.inr h)
      omega
    have hmin : (M : ℝ) ^ 2 / (4 * min (b : ℝ) ((M : ℝ) - 1 - b) ^ 2)
        ≤ (M : ℝ) ^ 2 / 4 * (((b : ℝ) ^ 2)⁻¹ + (((M : ℝ) - 1 - b) ^ 2)⁻¹) := by
      rcases le_total (b : ℝ) ((M : ℝ) - 1 - b) with h | h
      · rw [min_eq_left h, div_eq_mul_inv, mul_inv]
        have : 0 ≤ (M : ℝ) ^ 2 * (((M : ℝ) - 1 - b) ^ 2)⁻¹ := by positivity
        nlinarith
      · rw [min_eq_right h, div_eq_mul_inv, mul_inv]
        have : 0 ≤ (M : ℝ) ^ 2 * ((b : ℝ) ^ 2)⁻¹ := by positivity
        nlinarith
    simp only [if_neg h0, if_neg hne, add_zero, mul_zero, zero_add]
    exact hmin

/-- Row sums: `∑_{b<M} kerB M b ≤ 9M²`. -/
theorem sum_kerB_le (M : ℕ) (hM : 1 ≤ M) : ∑ b ∈ range M, kerB M b ≤ 9 * (M : ℝ) ^ 2 := by
  have h1 : ∑ b ∈ range M, (if b = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp only [mem_range]
    rw [if_pos (by omega)]
  have h2 : ∑ b ∈ range M, (if b = M - 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp only [mem_range]
    rw [if_pos (by omega)]
  have h3 : ∑ b ∈ range M, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := harm_sum_le M
  have h4 : ∑ b ∈ range M, (((M - 1 - b : ℕ) : ℝ) ^ 2)⁻¹ = ∑ b ∈ range M, ((b : ℝ) ^ 2)⁻¹ :=
    Finset.sum_range_reflect (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) M
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 / 4 := by positivity
  calc ∑ b ∈ range M, kerB M b
      ≤ ∑ b ∈ range M, (4 * (M : ℝ) ^ 2 * ((if b = 0 then 1 else 0) + (if b = M - 1 then 1 else 0))
          + (M : ℝ) ^ 2 / 4 * (((b : ℝ) ^ 2)⁻¹ + (((M - 1 - b : ℕ) : ℝ) ^ 2)⁻¹)) :=
        Finset.sum_le_sum fun b hb => kerB_term M b (mem_range.1 hb) hM
    _ = 4 * (M : ℝ) ^ 2 * (∑ b ∈ range M, (if b = 0 then (1 : ℝ) else 0)
          + ∑ b ∈ range M, (if b = M - 1 then (1 : ℝ) else 0))
        + (M : ℝ) ^ 2 / 4 * (∑ b ∈ range M, ((b : ℝ) ^ 2)⁻¹
          + ∑ b ∈ range M, (((M - 1 - b : ℕ) : ℝ) ^ 2)⁻¹) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 9 * (M : ℝ) ^ 2 := by
        rw [h1, h2, h4]
        have := mul_le_mul_of_nonneg_left h3 hM2
        nlinarith

end GwExponent.Algebra

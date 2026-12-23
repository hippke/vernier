-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Lemma X: the per-pairing ratio for chirp-type constants (package `CutXRatio`)

With frame constants `Kf u = C0 (h²)^u / n²`, `H = h²`, `β = h²/n`, `w = t + v ≤ min(d_a, d_b)`,
`j + 2t = d_a + d_b`, the gap condition `|d_a - d_b| + 18 ≤ j` and `j ≤ n`:
`β^v φ(d_a - w) φ(d_b - w) ≤ (1 + C0) j² 2^{j/2} ρ_j`, `ρ_j = |h|^j / (n² √(j!))`.
Source: CANCEL.md Lemma X, proof, bullets "(Comparison with ρ_j)" and "(Which cases occur)".

Proof plan. Put `u_a = d_a - w`, `u_b = d_b - w`; then `u_a + u_b = j - 2v` (`omega`) and
`φ(u) = √C0 |h|^u / (n √(u!))` for `u ≥ 8`, `φ(u) = |h|^u / √(u!)` for `u ≤ 7`
(`Real.sqrt_div'`, `Real.sqrt_mul_self`, `(h²)^u = |h|^{2u}`, `Real.sqrt_sq`).
So `β^v φ(u_a) φ(u_b) = c · |h|^j / (n^{v + s} √(u_a! u_b!))`, `s` = number of sides with `u ≥ 8`,
`c ∈ {1, √C0, C0}` (all `≤ 1 + C0`: `Real.sqrt_le_left`/`Real.sqrt_le_sqrt` and `√x ≤ 1 + x`).
1. Factorial: `j! ≤ j^{2v} 2^{j-2v} u_a! u_b!` (`Nat.factorial_mul_pow_le_factorial`/`Nat.descFactorial_le_pow`
   for `j!/(j-2v)! ≤ j^{2v}`, `Nat.choose_le_two_pow` for the binomial), hence
   `√(j!/(u_a! u_b!)) ≤ j^v 2^{j/2}`.
2. Cases (`omega` on the hypotheses): `v = 0` forces `u_a, u_b ≥ 9` (so `s = 2`); `v = 1` forces
   `u_a, u_b ≥ 8` (`s = 2`); for `v ≥ 2`, `n^{2 - v - s} j^v ≤ j² (j/n)^{v-2} ≤ j²` using `j ≤ n`
   (and `v = 0` gives the factor `1 ≤ j²`, `v = 1` gives `j/n ≤ 1 ≤ j²`; `j ≥ 18` from the gap conditions).
3. Assemble with `div_le_div_iff₀`, `pow_le_pow_left`, `mul_le_mul`; `positivity` for the side conditions.

Implementation: both sides are nonnegative, so the claim is squared (`pow_le_pow_iff_left₀`); the squared
side factors are `φ(u)² = C0^s (h²)^u / (n^{2s} u!)` (`s ∈ {0,1}`, `s = 1` iff `u ≥ 8`), and the
squared right side is `(1+C0)² j⁴ 2^j (h²)^j / (n⁴ j!)`. The remaining inequality is the factorial bound
`j! ≤ j^{2v} 2^j u_a! u_b!` together with `C0^s n⁴ j^{2v} ≤ (1+C0)² j⁴ n^{2s+2v}`.
-/

open Finset

namespace GwExponent.Algebra

/-- Factorial bound: `j! ≤ j^{2v} 2^j u_a! u_b!` for `j = u_a + u_b + 2v` (binomial and descFactorial). -/
private lemma fact_le_aux (j ua ub v : ℕ) (hj : j = ua + ub + 2 * v) :
    j.factorial ≤ j ^ (2 * v) * 2 ^ j * ua.factorial * ub.factorial := by
  have h2v : 2 * v ≤ j := by omega
  have h1 := Nat.factorial_mul_descFactorial h2v
  have h2 : (j - 2 * v).factorial ≤ 2 ^ (ua + ub) * ua.factorial * ub.factorial := by
    have hc := Nat.add_choose_mul_factorial_mul_factorial ua ub
    have hc2 : (ua + ub).choose ub ≤ 2 ^ (ua + ub) := Nat.choose_le_two_pow _ _
    have : j - 2 * v = ua + ub := by omega
    rw [this, ← hc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc2)
  have h3 : j.descFactorial (2 * v) ≤ j ^ (2 * v) := Nat.descFactorial_le_pow _ _
  have h4 : 2 ^ (ua + ub) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← h1]
  calc (j - 2 * v).factorial * j.descFactorial (2 * v)
      ≤ (2 ^ (ua + ub) * ua.factorial * ub.factorial) * j ^ (2 * v) :=
        Nat.mul_le_mul h2 h3
    _ ≤ (2 ^ j * ua.factorial * ub.factorial) * j ^ (2 * v) := by gcongr
    _ = j ^ (2 * v) * 2 ^ j * ua.factorial * ub.factorial := by ring

/-- Numerical core: `C0^s n⁴ j^{2v} ≤ (1+C0)² j⁴ n^{2s+2v}` for `s ≤ 2`, `s + v ≥ 2`, `1 ≤ j ≤ n`. -/
private lemma num_le_aux (C0 n j : ℝ) (v s : ℕ) (hC0 : 0 ≤ C0) (hs : s ≤ 2) (hsv : 2 ≤ s + v)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    C0 ^ s * n ^ 4 * j ^ (2 * v) ≤ (1 + C0) ^ 2 * j ^ 4 * n ^ (2 * s + 2 * v) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * s + 2 * v = k + 4 := ⟨2 * s + 2 * v - 4, by omega⟩
  have hj0 : 0 ≤ j := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hC : C0 ^ s ≤ (1 + C0) ^ 2 := by
    calc C0 ^ s ≤ (1 + C0) ^ s := pow_le_pow_left₀ hC0 (by linarith) s
      _ ≤ (1 + C0) ^ 2 := pow_le_pow_right₀ (by linarith) hs
  have hA : j ^ (2 * v) ≤ j ^ (k + 4) := pow_le_pow_right₀ hj1 (by omega)
  have hB : j ^ (k + 4) ≤ j ^ 4 * n ^ k := by
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0 hjn k) (pow_nonneg hj0 _)
  calc C0 ^ s * n ^ 4 * j ^ (2 * v)
      ≤ (1 + C0) ^ 2 * n ^ 4 * j ^ (k + 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC (pow_nonneg hn0 _)) hA
          (pow_nonneg hj0 _) (by positivity)
    _ ≤ (1 + C0) ^ 2 * n ^ 4 * (j ^ 4 * n ^ k) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (1 + C0) ^ 2 * j ^ 4 * n ^ (2 * s + 2 * v) := by rw [hk, pow_add]; ring

/-- `phiX` is nonnegative (it is a square root). -/
private lemma phiX_nonneg (C0 h n : ℝ) (u : ℕ) :
    0 ≤ phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) u := by
  unfold phiX
  split_ifs <;> exact Real.sqrt_nonneg _

/-- Squared per-side factor: `φ(u)² = C0^s (h²)^u / (n^{2s} u!)` with `s ≤ 1`, and `s = 1` iff `u ≥ 8`. -/
private lemma phiX_form (C0 h n : ℝ) (hC0 : 0 ≤ C0) (u : ℕ) :
    ∃ s : ℕ, s ≤ 1 ∧ (phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) u) ^ 2 =
      C0 ^ s * (h ^ 2) ^ u / (n ^ (2 * s) * (u.factorial : ℝ)) ∧ (8 ≤ u → s = 1) := by
  by_cases hu : 8 ≤ u
  · refine ⟨1, le_refl _, ?_, fun _ => rfl⟩
    unfold phiX
    rw [if_pos hu, Real.sq_sqrt (div_nonneg (div_nonneg (mul_nonneg hC0 (pow_nonneg (sq_nonneg h) _))
      (sq_nonneg n)) (Nat.cast_nonneg _))]
    ring
  · refine ⟨0, by norm_num, ?_, fun h8 => absurd h8 hu⟩
    unfold phiX
    rw [if_neg hu, Real.sq_sqrt (by positivity)]
    ring

/-- The squared-form bound with the side exponents `sa, sb` explicit. -/
private lemma core_aux (C0 x n : ℝ) (j ua ub v sa sb : ℕ) (hC0 : 0 ≤ C0) (hx : 0 ≤ x) (hn : 1 ≤ n)
    (hj : j = ua + ub + 2 * v) (hsa : sa ≤ 1) (hsb : sb ≤ 1) (hsv : 2 ≤ sa + sb + v)
    (hj1 : (1 : ℝ) ≤ j) (hjn : (j : ℝ) ≤ n) :
    ((x / n) ^ v) ^ 2 * (C0 ^ sa * x ^ ua / (n ^ (2 * sa) * (ua.factorial : ℝ))) *
        (C0 ^ sb * x ^ ub / (n ^ (2 * sb) * (ub.factorial : ℝ))) ≤
      (1 + C0) ^ 2 * (j : ℝ) ^ 4 * 2 ^ j * x ^ j / (n ^ 4 * (j.factorial : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hFr : (j.factorial : ℝ) ≤ (j : ℝ) ^ (2 * v) * 2 ^ j * ua.factorial * ub.factorial := by
    exact_mod_cast fact_le_aux j ua ub v hj
  have hnum := num_le_aux C0 n j v (sa + sb) hC0 (by omega) (by omega) hj1 hjn
  have hxj : x ^ j = x ^ ua * x ^ ub * (x ^ v) ^ 2 := by rw [hj]; ring
  have hL : ((x / n) ^ v) ^ 2 * (C0 ^ sa * x ^ ua / (n ^ (2 * sa) * (ua.factorial : ℝ))) *
        (C0 ^ sb * x ^ ub / (n ^ (2 * sb) * (ub.factorial : ℝ))) =
      x ^ j * (C0 ^ (sa + sb) / (n ^ (2 * (sa + sb) + 2 * v) * ((ua.factorial : ℝ) * ub.factorial))) := by
    rw [hxj]; ring
  have hR : (1 + C0) ^ 2 * (j : ℝ) ^ 4 * 2 ^ j * x ^ j / (n ^ 4 * (j.factorial : ℝ)) =
      x ^ j * ((1 + C0) ^ 2 * (j : ℝ) ^ 4 * 2 ^ j / (n ^ 4 * (j.factorial : ℝ))) := by ring
  rw [hL, hR]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc C0 ^ (sa + sb) * (n ^ 4 * (j.factorial : ℝ))
      ≤ C0 ^ (sa + sb) * (n ^ 4 * ((j : ℝ) ^ (2 * v) * 2 ^ j * ua.factorial * ub.factorial)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFr (by positivity)) (pow_nonneg hC0 _)
    _ = (C0 ^ (sa + sb) * n ^ 4 * (j : ℝ) ^ (2 * v)) * (2 ^ j * ua.factorial * ub.factorial) := by ring
    _ ≤ ((1 + C0) ^ 2 * (j : ℝ) ^ 4 * n ^ (2 * (sa + sb) + 2 * v)) *
          (2 ^ j * ua.factorial * ub.factorial) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (1 + C0) ^ 2 * (j : ℝ) ^ 4 * 2 ^ j *
          (n ^ (2 * (sa + sb) + 2 * v) * ((ua.factorial : ℝ) * ub.factorial)) := by ring

theorem x_ratio {C0 h n : ℝ} (hC0 : 0 ≤ C0) (hn : 1 ≤ n) {da db j t v : ℕ}
    (hj : j + 2 * t = da + db) (hwa : t + v ≤ da) (hwb : t + v ≤ db) (hg1 : da + 18 ≤ db + j)
    (hg2 : db + 18 ≤ da + j) (hjn : (j : ℝ) ≤ n) :
    (h ^ 2 / n) ^ v * phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (da - (t + v)) *
        phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (db - (t + v)) ≤
      (1 + C0) * (j : ℝ) ^ 2 * Real.sqrt (2 ^ j) * (|h| ^ j / (n ^ 2 * Real.sqrt (j.factorial : ℝ))) := by
  have hn0 : 0 < n := by linarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  obtain ⟨sa, hsa, hPa, hsa8⟩ := phiX_form C0 h n hC0 (da - (t + v))
  obtain ⟨sb, hsb, hPb, hsb8⟩ := phiX_form C0 h n hC0 (db - (t + v))
  have hsv : 2 ≤ sa + sb + v := by
    by_cases hv : 2 ≤ v
    · omega
    · have ha : 8 ≤ da - (t + v) := by omega
      have hb : 8 ≤ db - (t + v) := by omega
      have h1 := hsa8 ha
      have h2 := hsb8 hb
      omega
  have hj' : j = (da - (t + v)) + (db - (t + v)) + 2 * v := by omega
  have hL0 : 0 ≤ (h ^ 2 / n) ^ v * phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (da - (t + v)) *
      phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (db - (t + v)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg h) hn0.le) _)
      (phiX_nonneg C0 h n _)) (phiX_nonneg C0 h n _)
  have hR0 : 0 ≤ (1 + C0) * (j : ℝ) ^ 2 * Real.sqrt (2 ^ j) *
      (|h| ^ j / (n ^ 2 * Real.sqrt (j.factorial : ℝ))) := by
    have h1C : 0 ≤ 1 + C0 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h1C (sq_nonneg _)) (Real.sqrt_nonneg _))
      (div_nonneg (pow_nonneg (abs_nonneg h) _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  rw [← pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero]
  have eL : ((h ^ 2 / n) ^ v * phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (da - (t + v)) *
      phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (db - (t + v))) ^ 2 =
      ((h ^ 2 / n) ^ v) ^ 2 * (phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (da - (t + v))) ^ 2 *
        (phiX (fun u => C0 * (h ^ 2) ^ u / n ^ 2) (h ^ 2) (db - (t + v))) ^ 2 := by
    ring
  have habs : (|h| ^ j) ^ 2 = (h ^ 2) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, sq_abs]
  have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
  have eR : ((1 + C0) * (j : ℝ) ^ 2 * Real.sqrt (2 ^ j) *
      (|h| ^ j / (n ^ 2 * Real.sqrt (j.factorial : ℝ)))) ^ 2 =
      (1 + C0) ^ 2 * (j : ℝ) ^ 4 * 2 ^ j * (h ^ 2) ^ j / (n ^ 4 * (j.factorial : ℝ)) := by
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt h2j, Real.sq_sqrt hfac, habs]
    ring
  rw [eL, eR, hPa, hPb]
  exact core_aux C0 (h ^ 2) n j (da - (t + v)) (db - (t + v)) v sa sb hC0 (sq_nonneg h) hn hj' hsa hsb
    hsv hj1 hjn

end GwExponent.Algebra

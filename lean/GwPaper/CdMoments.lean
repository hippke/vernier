-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdMoments: second and fourth moments of the phase difference (package)

Statements (exact; checked symbolically):
`¼ ∫∫_{[-1,1]²} (φ(s) - φ(t))² = 2 cdV y`, `¼ ∫∫ (φ(s) - φ(t))⁴ = 2 cdM4 y + 6 cdV y²`.

Plan. Both sides are polynomials in `y 0, y 1, y 2`.
1. Expand the integrand as a polynomial in `t` with coefficients polynomial in `(y, s)`: write
   `(φ(s) - φ(t))^k = ∑_j c_j(y,s) t^j` explicitly (`ring_nf` produces it; or state the expansion as a `have` proved by
   `ring`) and integrate termwise in `t` with `integral_pow` (`∫_{-1}^{1} t^j = (1 - (-1)^{j+1})/(j+1)`), then again in `s`.
   Use `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_finset_sum`,
   `integral_pow`; close with `simp only [cdV, cdM4]; ring`.
2. A cleaner route: introduce the centred phase `ψ(s) = φ(s) - y 1 / 3` (so `φ(s) - φ(t) = ψ(s) - ψ(t)`), compute
   the one-variable moments `½∫ψ = 0`, `½∫ψ² = cdV y`, `½∫ψ³ = m₃`, `½∫ψ⁴ = cdM4 y` (each a single `integral_pow`
   computation), and expand `(ψ(s) - ψ(t))^k` binomially: the double integral factorises
   (`intervalIntegral.integral_mul_const`), giving `2 cdV` and `2 cdM4 + 6 cdV²` (the cubic terms cancel by `½∫ψ = 0`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

lemma cdm_int_sum (c : ℕ → ℝ) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, ∑ k ∈ Finset.range n, c k * t ^ k =
      ∑ k ∈ Finset.range n, c k * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    simp
  · intro k _
    exact ((continuous_const.mul (continuous_pow k))).intervalIntegrable _ _

lemma cdm_psi2 (a b c : ℝ) :
    ∫ t in (-1 : ℝ)..1, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) ^ 2 =
      2 * (105 * a ^ 2 + 126 * a * c + 28 * b ^ 2 + 45 * c ^ 2) / 315 := by
  have e : ∀ t : ℝ, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) ^ 2 =
      ∑ k ∈ Finset.range 7, ([(b^2/9), (-2*a*b/3), (a^2 - 2*b^2/3), (2*a*b - 2*b*c/3),
        (2*a*c + b^2), (2*b*c), (c^2)] : List ℝ).getD k 0 * t ^ k := by
    intro t
    simp [Finset.sum_range_succ]
    ring
  simp_rw [e]
  rw [cdm_int_sum]
  simp [Finset.sum_range_succ]
  ring

lemma cdm_psi4 (a b c : ℝ) :
    ∫ t in (-1 : ℝ)..1, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) ^ 4 =
      2 * (27027 * a ^ 4 + 77220 * a ^ 3 * c + 37752 * a ^ 2 * b ^ 2 + 90090 * a ^ 2 * c ^ 2
        + 61776 * a * b ^ 2 * c + 49140 * a * c ^ 3 + 2288 * b ^ 4 + 26520 * b ^ 2 * c ^ 2
        + 10395 * c ^ 4) / 135135 := by
  have e : ∀ t : ℝ, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) ^ 4 =
      ∑ k ∈ Finset.range 13, ([(b^4/81), (-4*a*b^3/27), (2*a^2*b^2/3 - 4*b^4/27),
        (-4*a^3*b/3 + 4*a*b^3/3 - 4*b^3*c/27),
        (a^4 - 4*a^2*b^2 + 4*a*b^2*c/3 + 2*b^4/3),
        (4*a^3*b - 4*a^2*b*c - 4*a*b^3 + 4*b^3*c/3),
        (4*a^3*c + 6*a^2*b^2 - 8*a*b^2*c - 4*b^4/3 + 2*b^2*c^2/3),
        (12*a^2*b*c + 4*a*b^3 - 4*a*b*c^2 - 4*b^3*c),
        (6*a^2*c^2 + 12*a*b^2*c + b^4 - 4*b^2*c^2),
        (12*a*b*c^2 + 4*b^3*c - 4*b*c^3/3), (4*a*c^3 + 6*b^2*c^2), (4*b*c^3), (c^4)] : List ℝ).getD k 0 * t ^ k := by
    intro t
    simp [Finset.sum_range_succ]
    ring
  simp_rw [e]
  rw [cdm_int_sum]
  simp [Finset.sum_range_succ]
  ring

lemma cdm_psi1 (a b c : ℝ) :
    ∫ t in (-1 : ℝ)..1, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) = 0 := by
  have e : ∀ t : ℝ, (a * t + b * (t ^ 2 - 1 / 3) + c * t ^ 3) =
      ∑ k ∈ Finset.range 4, ([(-b/3), a, b, c] : List ℝ).getD k 0 * t ^ k := by
    intro t
    simp [Finset.sum_range_succ]
    ring
  simp_rw [e]
  rw [cdm_int_sum]
  simp [Finset.sum_range_succ]
  ring



lemma cdm_double (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (f s - f t) ^ n =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m) *
        ((∫ s in (-1 : ℝ)..1, f s ^ m) * ∫ t in (-1 : ℝ)..1, f t ^ (n - m)) := by
  have inner : ∀ s : ℝ, ∫ t in (-1 : ℝ)..1, (f s - f t) ^ n =
      ∑ m ∈ Finset.range (n + 1), f s ^ m * ((-1 : ℝ) ^ (n - m) * (n.choose m) *
        ∫ t in (-1 : ℝ)..1, f t ^ (n - m)) := by
    intro s
    have e : ∀ t : ℝ, (f s - f t) ^ n = ∑ m ∈ Finset.range (n + 1),
        (f s ^ m * ((-1 : ℝ) ^ (n - m) * (n.choose m))) * f t ^ (n - m) := by
      intro t
      rw [sub_eq_add_neg, (Commute.all _ _).add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro m _
      exact (continuous_const.mul ((hf.pow _))).intervalIntegrable _ _
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_mul_const]
    ring
  · intro m _
    exact ((hf.pow _).mul continuous_const).intervalIntegrable _ _



private lemma cdm_diff (y : Θ) (s t : ℝ) :
    cdPhi y s - cdPhi y t =
      (y 0 * s + y 1 * (s ^ 2 - 1 / 3) + y 2 * s ^ 3) -
        (y 0 * t + y 1 * (t ^ 2 - 1 / 3) + y 2 * t ^ 3) := by
  simp only [cdPhi]; ring

private lemma cdm_cont (y : Θ) :
    Continuous (fun t : ℝ => y 0 * t + y 1 * (t ^ 2 - 1 / 3) + y 2 * t ^ 3) := by
  fun_prop

theorem cd_mom2 (y : Θ) :
    (1 / 4) * ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 2 = 2 * cdV y := by
  have h := cdm_double _ (cdm_cont y) 2
  simp only [cdm_diff]
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, pow_zero, pow_one,
    intervalIntegral.integral_const, cdm_psi1, cdm_psi2]
  simp only [cdV, Nat.choose]
  norm_num
  ring

theorem cd_mom4 (y : Θ) :
    (1 / 4) * ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ 4 =
      2 * cdM4 y + 6 * cdV y ^ 2 := by
  have h := cdm_double _ (cdm_cont y) 4
  simp only [cdm_diff]
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd, pow_zero, pow_one,
    intervalIntegral.integral_const, cdm_psi1, cdm_psi2, cdm_psi4]
  simp only [cdV, cdM4, Nat.choose]
  norm_num
  ring

end GwPaper.Cr

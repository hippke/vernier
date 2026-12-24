-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkLegMom
import GwPaper.ChLegOrth

/-!
# CkK4: `E (u·l)⁴ ≤ 8.45` for unit `u`

Pointwise Cauchy-Schwarz `(u·l)² ≤ |u|² |l|²` gives `E(u·l)⁴ ≤ E[|l|² (u·l)²] = uᵀ M u` with
`M = E[|l|² l lᵀ] = [[103/21, 0, 52√21/77], [0, 1285/231, 0], [52√21/77, 0, 821/143]]` (`λ_max = 8.4459`), and
`8.45 I - M` is positive definite (diagonal entries positive, `(8.45 - 103/21)(8.45 - 821/143) - (52√21/77)² = 0.026 > 0`).
The true supremum is 6.5725 (U6: certified 6.588); the coarser constant costs about 1.5e-4 in power (ck_numerics).

## Plan
* `ck_K4_matrix`: compute the nine entries of `M` by `ch_avg_coeffs` (degree ≤ 12 polynomials; `√3√5`, `√3√7`, `√5√7`
  products, `Real.sqrt_mul`), state as `chAvg (fun σ => (Σ_b l_b²) l_a l_c) = M a c`.
* `ck_K4`: pointwise `(Σ u_a l_a)² ≤ (Σ u_a²)(Σ l_a²) = Σ l_a²` (`inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`),
  so `(u·l)⁴ ≤ (Σ l²) (u·l)²`; `intervalIntegral.integral_mono_on`; expand `uᵀ M u` and bound by `8.45 Σ u² = 8.45`
  via `nlinarith [sq_nonneg (u 0 - c u 2), …]` with the explicit `2x2` block (`√21 ≤ 4.5826`: `Real.sqrt_le_sqrt`, `norm_num`).
Expected 100-200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem ck4_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · have : chLegP k = fun _ => 0 := by
      funext σ
      unfold chLegP
      split <;> first | rfl | (exfalso; omega)
    rw [this]; fun_prop

private theorem ck4_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (ck4_legP_cont k)

private theorem ck4_lin_cont (u : Fin 3 → ℝ) : Continuous (ckLin u) := by
  unfold ckLin
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (ck4_legN_cont _)

private theorem ck4_avg_mono (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : ∀ σ, f σ ≤ g σ) :
    chAvg f ≤ chAvg g := by
  unfold chAvg
  have := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (by norm_num)
    (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _) (fun σ _ => h σ)
  linarith

/-- the squared norm of `l` -/
private def ck4L (σ : ℝ) : ℝ := ∑ b : Fin 3, chLegN (b.val + 1) σ ^ 2

private theorem ck4_L_cont : Continuous ck4L := by
  unfold ck4L
  exact continuous_finsetSum _ fun b _ => (ck4_legN_cont _).pow 2

private theorem ck4_L_eq (σ : ℝ) :
    ck4L σ = 3 * σ ^ 2 + 5 * ((3 * σ ^ 2 - 1) / 2) ^ 2 + 7 * ((5 * σ ^ 3 - 3 * σ) / 2) ^ 2 := by
  unfold ck4L chLegN
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, chLegP, mul_pow]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num
  ring

private theorem ck4_lin_sq_eq (u : Fin 3 → ℝ) (σ : ℝ) :
    ckLin u σ ^ 2 = u 0 ^ 2 * 3 * σ ^ 2 + u 1 ^ 2 * 5 * ((3 * σ ^ 2 - 1) / 2) ^ 2
      + u 2 ^ 2 * 7 * ((5 * σ ^ 3 - 3 * σ) / 2) ^ 2
      + 2 * u 0 * u 1 * (√3 * √5) * σ * ((3 * σ ^ 2 - 1) / 2)
      + 2 * u 0 * u 2 * (√3 * √7) * σ * ((5 * σ ^ 3 - 3 * σ) / 2)
      + 2 * u 1 * u 2 * (√5 * √7) * ((3 * σ ^ 2 - 1) / 2) * ((5 * σ ^ 3 - 3 * σ) / 2) := by
  have ha : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  unfold ckLin chLegN
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, chLegP]
  norm_num
  linear_combination (u 0 * σ) ^ 2 * ha + (u 1 * ((3 * σ ^ 2 - 1) / 2)) ^ 2 * hb
    + (u 2 * ((5 * σ ^ 3 - 3 * σ) / 2)) ^ 2 * hc

private theorem ck4_matrix (u : Fin 3 → ℝ) :
    chAvg (fun σ => ck4L σ * ckLin u σ ^ 2) =
      103 / 21 * u 0 ^ 2 + 1285 / 231 * u 1 ^ 2 + 821 / 143 * u 2 ^ 2
        + 2 * (52 / 77 * (√3 * √7)) * u 0 * u 2 := by
  set p := √3 * √5
  set q := √3 * √7
  set r := √5 * √7
  have hf : (fun σ => ck4L σ * ckLin u σ ^ 2) = fun s => ∑ n : Fin 13, (![(25*u 1^2/16 : ℝ), (-5*p*u 0*u 1/4 + 15*r*u 1*u 2/8 : ℝ),
    (-15*q*u 0*u 2/4 + 15*u 0^2/4 + 75*u 1^2/16 + 315*u 2^2/16 : ℝ),
    (-15*p*u 0*u 1/2 + 65*r*u 1*u 2/8 : ℝ),
    (-55*q*u 0*u 2/2 + 135*u 0^2/4 - 975*u 1^2/8 + 1785*u 2^2/16 : ℝ),
    (75*p*u 0*u 1 - 525*r*u 1*u 2/4 : ℝ),
    (180*q*u 0*u 2 - 495*u 0^2/4 + 3925*u 1^2/8 - 9485*u 2^2/8 : ℝ),
    (-335*p*u 0*u 1/2 + 1755*r*u 1*u 2/4 : ℝ),
    (-675*q*u 0*u 2/2 + 525*u 0^2/4 - 12675*u 1^2/16 + 26775*u 2^2/8 : ℝ),
    (525*p*u 0*u 1/4 - 4925*r*u 1*u 2/8 : ℝ),
    (875*q*u 0*u 2/4 + 7875*u 1^2/16 - 65625*u 2^2/16 : ℝ),
    (2625*r*u 1*u 2/8 : ℝ), (30625*u 2^2/16 : ℝ)] : Fin 13 → ℝ) n * s ^ (n : ℕ) := by
    funext σ
    rw [ck4_L_eq, ck4_lin_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.val_succ]
    ring
  rw [hf, ch_avg_poly]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ, Nat.even_add_one]
  ring

theorem ck_K4 (u : Fin 3 → ℝ) (hu : ∑ a, u a ^ 2 = 1) : chAvg (fun σ => ckLin u σ ^ 4) ≤ (ckK4 : ℝ) := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hu
  have hpt : ∀ σ, ckLin u σ ^ 4 ≤ ck4L σ * ckLin u σ ^ 2 := by
    intro σ
    have h1 : ckLin u σ ^ 2 ≤ ck4L σ := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun a : Fin 3 => chLegN (a.val + 1) σ)
      unfold ckLin ck4L
      rw [hu] at *
      simp only [one_mul] at this ⊢
      exact this
    have h2 : 0 ≤ ckLin u σ ^ 2 := sq_nonneg _
    calc ckLin u σ ^ 4 = ckLin u σ ^ 2 * ckLin u σ ^ 2 := by ring
      _ ≤ ck4L σ * ckLin u σ ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  have hmono := ck4_avg_mono (fun σ => ckLin u σ ^ 4) (fun σ => ck4L σ * ckLin u σ ^ 2)
    ((ck4_lin_cont u).pow 4) (ck4_L_cont.mul ((ck4_lin_cont u).pow 2)) hpt
  refine hmono.trans ?_
  rw [ck4_matrix]
  have hq : (√3 * √7) ^ 2 = 21 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hq0 : 0 ≤ √3 * √7 := by positivity
  have hK : (ckK4 : ℝ) = 169 / 20 := by unfold ckK4; push_cast; norm_num
  rw [hK]
  set q := √3 * √7
  set m := 52 / 77 * q with hm
  have hm2 : m ^ 2 = 2704 * 21 / 5929 := by rw [hm, mul_pow, hq]; norm_num
  have core : ∀ α γ m x z : ℝ, 0 < α → m ^ 2 ≤ α * γ → 0 ≤ α * x ^ 2 - 2 * m * x * z + γ * z ^ 2 := by
    intro α γ m x z hα hdet
    have h : 0 ≤ α * (α * x ^ 2 - 2 * m * x * z + γ * z ^ 2) := by
      have e : α * (α * x ^ 2 - 2 * m * x * z + γ * z ^ 2)
          = (α * x - m * z) ^ 2 + (α * γ - m ^ 2) * z ^ 2 := by ring
      rw [e]
      have := mul_nonneg (sub_nonneg.2 hdet) (sq_nonneg z)
      positivity
    exact nonneg_of_mul_nonneg_right h hα
  have key := core (169 / 20 - 103 / 21) (169 / 20 - 821 / 143) m (u 0) (u 2) (by norm_num)
    (by rw [hm2]; norm_num)
  have hB1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 169 / 20 - 1285 / 231) (sq_nonneg (u 1))
  nlinarith [key, hB1, hu']

end GwPaper.Cr

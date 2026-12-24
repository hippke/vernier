-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpEll2
import GwPaper.SpRho2
import GwPaper.SpCauchy2

/-!
# SpDens

Series densities under χ²₂ (all `u`):
`ell2 λ u ρ₂(u) = Σ poisW μ k densF k u`, `ell2² ρ₂ = e^{-λ} Σ a_k μ^k densF k`,
`4u ℓ₂'(u)² ρ₂(u) = e^{-λ} Σ cE2_k μ^{k+2} densF (k+1) u` (`μ = λ/2`).
Plan: termwise algebra (`poisW`, `densF` unfolded; `(λu/4)^k/k!² · e^{-u/2}/2 = poisW·densF·e^{λ/2}`); squares via
`SpCauchy2` (`HasSum.mul_left`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_hasSum_ell2_rho2 (lam u : ℝ) :
    HasSum (fun k : ℕ => poisW (lam / 2) k * densF k u) (ell2 lam u * rho2 u) := by
  have h : HasSum (fun i : ℕ => Real.exp (-lam / 2) * (Real.exp (-u / 2) / 2) *
      ((lam * u / 4) ^ i / ((i.factorial : ℝ) * ((i + 0).factorial : ℝ))))
      (Real.exp (-lam / 2) * (Real.exp (-u / 2) / 2) * sbBesF 0 (lam * u / 4)) :=
    ((sbBesF_summable 0 (lam * u / 4)).hasSum.mul_left
    (Real.exp (-lam / 2) * (Real.exp (-u / 2) / 2)))
  convert h using 1
  · funext k
    unfold poisW GwQ1.densF
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have e1 : Real.exp (-(lam / 2)) = Real.exp (-lam / 2) := by congr 1; ring
    have e2 : Real.exp (-(u / 2)) = Real.exp (-u / 2) := by congr 1; ring
    rw [e1, e2, show lam * u / 4 = (lam / 2) * (u / 2) by ring, mul_pow]
    simp only [add_zero]
    field_simp
  · rw [sp_ell2_eq]; unfold rho2; ring

theorem sp_hasSum_sq_rho2 (lam u : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (spA k * (lam / 2) ^ k * densF k u)) (ell2 lam u ^ 2 * rho2 u) := by
  have h := (sp_hasSum_besF0_sq (lam * u / 4)).mul_left (Real.exp (-lam) * (Real.exp (-u / 2) / 2))
  convert h using 1
  · funext k
    unfold GwQ1.densF
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have e2 : Real.exp (-(u / 2)) = Real.exp (-u / 2) := by congr 1; ring
    rw [e2, show lam * u / 4 = (lam / 2) * (u / 2) by ring, mul_pow]
    field_simp
  · rw [sp_ell2_eq]; unfold rho2
    have : Real.exp (-lam / 2) ^ 2 = Real.exp (-lam) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, this]; ring

theorem sp_hasSum_en_rho2 (lam u : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (spCE2 k * (lam / 2) ^ (k + 2) * densF (k + 1) u))
      (4 * u * spEll2D lam u ^ 2 * rho2 u) := by
  have h := (sp_hasSum_besF1_sq (lam * u / 4)).mul_left
    (Real.exp (-lam) * (Real.exp (-u / 2) / 2) * (lam ^ 2 * u / 4))
  convert h using 1
  · funext k
    unfold GwQ1.densF
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have e2 : Real.exp (-(u / 2)) = Real.exp (-u / 2) := by congr 1; ring
    rw [e2, show lam * u / 4 = (lam / 2) * (u / 2) by ring, mul_pow]
    field_simp
    ring
  · unfold spEll2D rho2
    have : Real.exp (-lam / 2) ^ 2 = Real.exp (-lam) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, this]; ring

end GwPaper.Sp

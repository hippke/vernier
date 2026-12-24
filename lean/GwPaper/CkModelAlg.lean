-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkRcov
import GwPaper.ChEquiv
import GwPaper.CiAmp

/-!
# CkModelAlg: algebra of the model in the rotated frame (U6 Lemma R'1 (iii)-(iv))

With `d₀ = x + A ≠ 0`, `O = chU2 d₀` (orthogonal, complex-linear, first column `ε = d₀/|d₀|`) and
`ξ = ckGlue x (chBlockAct O η)`: the gradient projections are `g_a = η(0, a)`, and
`ε · (slot 4 of the model + Rcov(γ̃) A) = ckMean s d₀ g + Σ_a (-Im β_a) η(1, a) + √v η(0, 3)`;
`2F ≥ (ε·Z)²` (Cauchy-Schwarz).

## Plan
* `ck_proj_rot`: `ε = O e₀` (`ch_U2_col` transposed: `O e₀ = d₀/|d₀|` from `Oᵀ d₀ = |d₀| e₀` and `O Oᵀ = 1`),
  `ε · O y = e₀ · y` (`ch_U2_orth`).
* `ck_Y_formula`: `ε·Rcov(γ̃) d₀ = |d₀| Re γ̃` (`ck_Rcov_quad`); `ε·Rcov(β) O η_a = e₀·Rcov(β) η_a` (`ch_U2_comm`)
  `= Re β η(0,a) - Im β η(1,a)` (`Rcov` row 0); `ε·√v O η₃ = √v η(0,3)`. Unfold `ckGlue`, `ckBlk`, `ckJblk`, `chBlockAct`.
* `ck_twoF_ge_proj`: `(Σ ε_c Z_c)² ≤ (Σ ε_c²)(Σ Z_c²) = twoF Z` (`Finset.inner_mul_le_norm_mul_norm`), `twoF ε = 1`
  (`ci_twoF_unitDir`).
Expected 100-180 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem ckma_twoF_pos {d : V4} (hd : d ≠ 0) : twoF d ≠ 0 := by
  intro h
  apply hd
  have h0 : ∀ i, d i ^ 2 = 0 := by
    intro i
    unfold twoF at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j))).1 h i (Finset.mem_univ _)
    exact this
  funext i
  simpa using h0 i

private theorem ckma_col (d : V4) (hd : d ≠ 0) (c : Fin 4) : unitDir d c = chU2 d c 0 := by
  have h := ckma_twoF_pos hd
  unfold unitDir chU2
  rw [if_neg h]
  fin_cases c <;> simp [mul_comm]

private theorem ckma_proj (d : V4) (hd : d ≠ 0) (y : V4) :
    ∑ c, unitDir d c * (chU2 d).mulVec y c = y 0 := by
  have horth := ch_U2_orth d
  have h1 : ∀ c, unitDir d c * (chU2 d).mulVec y c = ∑ c', chU2 d c 0 * chU2 d c c' * y c' := by
    intro c
    rw [ckma_col d hd c]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c', ∑ c, chU2 d c 0 * chU2 d c c' * y c' = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 c' * y c' := by
    intro c'
    rw [← horth, ← Finset.sum_mul]
    simp [Matrix.mul_apply]
  simp only [h2]
  simp [Matrix.one_apply, Fin.sum_univ_four]

theorem ck_g_rot (A x : V4) (hd : x + A ≠ 0) (η : Fin 4 × Fin 4 → ℝ) :
    ckG (x + A) (ckJblk (ckGlue x (chBlockAct (chU2 (x + A)) η))) = fun a => η (0, a.castSucc) := by
  funext a
  have := ckma_proj (x + A) hd (fun c' => η (c', a.castSucc))
  simp only [ckG, ckJblk, ckBlk, ckGlue, chBlockAct]
  simpa [Matrix.mulVec, dotProduct] using this

theorem ck_Y_formula (s : Fin 3 → ℝ) (A x : V4) (hd : x + A ≠ 0) (η : Fin 4 × Fin 4 → ℝ) :
    ∑ c, unitDir (x + A) c *
        (ckBlk (ckModel s (ckGlue x (chBlockAct (chU2 (x + A)) η))) 4 + (Rcov (ckGm s)).mulVec A) c =
      ckMean s (x + A) (fun a => η (0, a.castSucc)) +
        (∑ a : Fin 3, -(ckBeta s a).im * η (1, a.castSucc) + Real.sqrt (ckResVar s) * η (0, 3)) := by
  set d := x + A with hdd
  set O := chU2 d with hO
  have hproj := ckma_proj d hd
  -- the column vectors
  let col : Fin 4 → V4 := fun k c' => η (c', k)
  have hJ : ∀ a : Fin 3, ckJblk (ckGlue x (chBlockAct O η)) a = O.mulVec (col a.castSucc) := by
    intro a; funext c
    simp [ckJblk, ckBlk, ckGlue, chBlockAct, Matrix.mulVec, dotProduct, col]
  have hX : ∀ c, ckGlue x (chBlockAct O η) (c, 4) = O.mulVec (col 3) c := by
    intro c
    simp [ckGlue, chBlockAct, Matrix.mulVec, dotProduct, col]
  have h0 : ckBlk (ckGlue x (chBlockAct O η)) 0 = x := by
    funext c; simp [ckBlk, ckGlue]
  have hmodel : ∀ c, ckBlk (ckModel s (ckGlue x (chBlockAct O η))) 4 c =
      (Rcov (ckGm s)).mulVec x c + ∑ a : Fin 3, (Rcov (ckBeta s a)).mulVec (O.mulVec (col a.castSucc)) c +
        Real.sqrt (ckResVar s) * O.mulVec (col 3) c := by
    intro c
    have e : ckBlk (ckModel s (ckGlue x (chBlockAct O η))) 4 c = ckModel s (ckGlue x (chBlockAct O η)) (c, 4) := rfl
    rw [e]
    simp only [ckModel, ite_true]
    rw [h0, hX c]
    simp only [hJ]
  -- assemble
  have hsplit : ∀ c, ckBlk (ckModel s (ckGlue x (chBlockAct O η))) 4 c + (Rcov (ckGm s)).mulVec A c =
      (Rcov (ckGm s)).mulVec d c + ∑ a : Fin 3, (Rcov (ckBeta s a)).mulVec (O.mulVec (col a.castSucc)) c +
        Real.sqrt (ckResVar s) * O.mulVec (col 3) c := by
    intro c
    rw [hmodel c, hdd, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply, hsplit, mul_add, Finset.sum_add_distrib]
  have t1 : ∑ c, unitDir d c * (Rcov (ckGm s)).mulVec d c = Real.sqrt (twoF d) * (ckGm s).re := by
    have hq := ck_Rcov_quad (ckGm s) d
    have ht : 0 < Real.sqrt (twoF d) := Real.sqrt_pos.2 (lt_of_le_of_ne (by unfold twoF; positivity) (Ne.symm (ckma_twoF_pos hd)))
    have hs : Real.sqrt (twoF d) ^ 2 = twoF d := Real.sq_sqrt (by unfold twoF; positivity)
    have : ∑ c, unitDir d c * (Rcov (ckGm s)).mulVec d c =
        (Real.sqrt (twoF d))⁻¹ * ∑ c, d c * (Rcov (ckGm s)).mulVec d c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by simp [unitDir]; ring
    have key : ∀ r t re : ℝ, 0 < r → r ^ 2 = t → r⁻¹ * (re * t) = r * re := by
      intro r t re hr h; subst h; field_simp
    rw [this, hq]
    exact key _ _ _ ht hs
  have t2 : ∀ a : Fin 3, ∑ c, unitDir d c * (Rcov (ckBeta s a)).mulVec (O.mulVec (col a.castSucc)) c =
      (ckBeta s a).re * η (0, a.castSucc) + -(ckBeta s a).im * η (1, a.castSucc) := by
    intro a
    have hc : (Rcov (ckBeta s a)).mulVec (O.mulVec (col a.castSucc)) =
        O.mulVec ((Rcov (ckBeta s a)).mulVec (col a.castSucc)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ch_U2_comm d (ckBeta s a)]
    rw [hc, hproj]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Rcov, col]
  have t3 : ∑ c, unitDir d c * (Real.sqrt (ckResVar s) * O.mulVec (col 3) c) =
      Real.sqrt (ckResVar s) * η (0, 3) := by
    have := hproj (col 3)
    simp only [col] at this
    calc _ = Real.sqrt (ckResVar s) * ∑ c, unitDir d c * O.mulVec (col 3) c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [this]
  have t2' : ∑ c, ∑ a : Fin 3, unitDir d c * (Rcov (ckBeta s a)).mulVec (O.mulVec (col a.castSucc)) c =
      ∑ a : Fin 3, ((ckBeta s a).re * η (0, a.castSucc) + -(ckBeta s a).im * η (1, a.castSucc)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => t2 a
  simp only [Finset.mul_sum] at t2' ⊢
  rw [t1, t2', t3]
  unfold ckMean
  simp only [Finset.sum_add_distrib]
  ring

theorem ck_twoF_ge_proj (d Z : V4) (hd : d ≠ 0) : (∑ c, unitDir d c * Z c) ^ 2 ≤ twoF Z := by
  have h1 : twoF (unitDir d) = 1 := ci_twoF_unitDir hd
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (unitDir d) Z
  unfold twoF at h1 ⊢
  rw [h1] at *
  simpa using this

end GwPaper.Cr

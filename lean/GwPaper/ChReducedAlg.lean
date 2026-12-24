-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChCoefs
import GwPaper.ChDetMono

/-!
# Ch: the Rice integrand in the rotated frame (pointwise algebra)

With value `x = r e₀` (`r > 0`) and the rest of the noise `ξ'`, the model jet gives (U7 Lemma T1, physical units):
gradient `2 r w`, `w = Uᵀ η`; `-H = 2r (Uᵀ negS U) - 2 w wᵀ`; `Σ_c x_c² = r²`. Since `2 w wᵀ ⪰ 0`,
`|det H| 1{-H ⪰ 0} ≤ (2r)^k chDetPos(Uᵀ negS U)` (Loewner monotonicity).

## Proof plan
* `ch_red_val`: `chAmod (c, value) m = [m = (c, 0)]`, `chGlue` at `j = 0` is `r • chE0`.
* `ch_red_d1`: `chD1 z c v = Σ_k v_k Σ_j chC1 k j (Rcov(-i) ξ_{·j})_c` with `Rcov(-i)` rows
  `(0,1,0,0), (-1,0,0,0), (0,0,0,1), (0,0,-1,0)`; the `j = 0` part is `chC1 k 0 · (r e₀)` rotated (only component 1 gets
  `-m_v r`); `j = a + 1 ≤ 3`: `ch_C1_succ`; `j ≥ 4`: `ch_C1_high`. This gives
  component 0: `(Uᵀ η)_i`, component 1: `-(m_v r + (Uᵀ q)_i)`, component 2: `(Uᵀ c)_i`, component 3: `-(Uᵀ d)_i`
  (`m_v = Σ_k v_k chC1 k 0`; `U a i = Σ_k chMw k a · faceTan J i k`).
* `ch_red_d2`: component 0: `-(Σ_{kl} v_k w_l chC2 k l 0) r - Σ_{j'} (…) ξ'(0,j')`, by `ch_C2_zero`, `ch_C2_succ`.
* `ch_red_grad`: from `ch_red_val`, `ch_red_d1` (only `c = 0` survives).
* `ch_red_hess`: expand `chHess` with `ch_red_d1`, `ch_red_d2`; the cross terms `m_v (Uᵀq)_{i'}` and the
  `m_v m_{v'} r²` terms cancel against `ch_C2_zero`/`ch_C2_succ` exactly as in the docstring of `ChDefs` (re-centring
  is automatic); `ext i j`, `simp [chNegS, chBeta, Matrix.mul_apply]`, `field_simp`, `ring`.
* `ch_reduced_pt`: split on the three conditions of `chRiceInt`. If `-H ⪰ 0`: `|det H| = det(-H)`
  (`Matrix.det_neg`, `Matrix.PosSemidef.det_nonneg`, `Fintype.card` parity), `ch_det_mono` with
  `A = -H`, `B = (2r) • M` (`B - A = 2 • vecMulVec w w` is PSD: `Matrix.posSemidef_vecMulVec_self_star`-type lemma or
  `xᵀ(wwᵀ)x = (w·x)² ≥ 0`); `B ⪰ A ⪰ 0` gives `M ⪰ 0` (`r > 0`), `det((2r) • M) = (2r)^k det M` (`Matrix.det_smul`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_red_val (r : ℝ) (ξ' : Noise' → ℝ) (c : Fin 4) :
    chVal (chModelJet (chGlue (r • chE0) ξ')) c = if c = 0 then r else 0 := by
  unfold chVal chModelJet chAmod Matrix.mulVec dotProduct
  simp only [Fintype.sum_prod_type]
  simp [chGlue, chE0, Pi.single_apply, Fin.sum_univ_succ]

private lemma chra_R (c c' : Fin 4) : Rcov (-Complex.I) c c' =
    (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] : Matrix (Fin 4) (Fin 4) ℝ) c c' := by
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

private lemma chra_jet1 (x : Fin 4 → ℝ) (ξ' : Noise' → ℝ) (k : Fin 3) (c : Fin 4) :
    chModelJet (chGlue x ξ') (c, Sum.inr (Sum.inl k)) =
      ∑ c', Rcov (-Complex.I) c c' * (chC1 k 0 * x c' + ∑ a : Fin 3, chMw k a * ξ' (c', chI3 a)) := by
  unfold chModelJet chAmod Matrix.mulVec dotProduct
  simp only [Fintype.sum_prod_type]
  have e1 : chC1 k 1 = chMw k 0 := by simpa using ch_C1_succ k 0
  have e2 : chC1 k 2 = chMw k 1 := by simpa using ch_C1_succ k 1
  have e3 : chC1 k 3 = chMw k 2 := by simpa using ch_C1_succ k 2
  have i0 : chI3 0 = 0 := by decide
  have i1 : chI3 1 = 1 := by decide
  have i2 : chI3 2 = 2 := by decide
  simp [chGlue, Fin.sum_univ_succ, Fin.sum_univ_three, ch_C1_high, e1, e2, e3, i0, i1, i2]
  ring

private lemma chra_jet2 (x : Fin 4 → ℝ) (ξ' : Noise' → ℝ) (k l : Fin 3) :
    chModelJet (chGlue x ξ') (0, Sum.inr (Sum.inr (k, l))) =
      -(chC2 k l 0 * x 0 + ∑ j : Fin 6, chC2 k l (j.val + 1) * ξ' (0, j)) := by
  unfold chModelJet chAmod Matrix.mulVec dotProduct
  simp only [Fintype.sum_prod_type]
  simp [chGlue, Fin.sum_univ_succ, Finset.sum_add_distrib, mul_comm]
  ring

/-- `U_v a = Σ_k v_k Mw_{ka}`. -/
private def chraU (v : Θ) (a : Fin 3) : ℝ := ∑ k, v k * chMw k a
private def chraMu (v : Θ) : ℝ := ∑ k, v k * chC1 k 0

private lemma chra_D1_0 (r : ℝ) (ξ' : Noise' → ℝ) (v : Θ) :
    chD1 (chModelJet (chGlue (r • chE0) ξ')) 0 v = ∑ a, chraU v a * chEta ξ' a := by
  unfold chD1 chraU chEta
  simp only [chra_jet1, Fin.sum_univ_four, chra_R]
  simp [chE0, Fin.sum_univ_three]
  ring

private lemma chra_D1_1 (r : ℝ) (ξ' : Noise' → ℝ) (v : Θ) :
    chD1 (chModelJet (chGlue (r • chE0) ξ')) 1 v = -(r * chraMu v) - ∑ a, chraU v a * chQ ξ' a := by
  unfold chD1 chraU chraMu chQ
  simp only [chra_jet1, Fin.sum_univ_four, chra_R]
  simp [chE0, Fin.sum_univ_three]
  ring

private lemma chra_D1_2 (r : ℝ) (ξ' : Noise' → ℝ) (v : Θ) :
    chD1 (chModelJet (chGlue (r • chE0) ξ')) 2 v = ∑ a, chraU v a * chCc ξ' a := by
  unfold chD1 chraU chCc
  simp only [chra_jet1, Fin.sum_univ_four, chra_R]
  simp [chE0, Fin.sum_univ_three]
  ring

private lemma chra_D1_3 (r : ℝ) (ξ' : Noise' → ℝ) (v : Θ) :
    chD1 (chModelJet (chGlue (r • chE0) ξ')) 3 v = -∑ a, chraU v a * chDd ξ' a := by
  unfold chD1 chraU chDd
  simp only [chra_jet1, Fin.sum_univ_four, chra_R]
  simp [chE0, Fin.sum_univ_three]
  ring

private lemma chra_C2sum (ξ' : Noise' → ℝ) (k l : Fin 3) :
    ∑ j : Fin 6, chC2 k l (j.val + 1) * ξ' (0, j) =
      ∑ a, ∑ b, chMw k a * chMw l b * chBeta ξ' a b + chC1 k 0 * ∑ b, chMw l b * chQ ξ' b +
        chC1 l 0 * ∑ a, chMw k a * chQ ξ' a := by
  simp only [ch_C2_succ]
  unfold chBeta chXr chQ
  simp [chI3, Fin.ext_iff, Fin.sum_univ_three, Fin.sum_univ_six]
  ring

private lemma chra_D2 (r : ℝ) (ξ' : Noise' → ℝ) (v w : Θ) :
    chD2 (chModelJet (chGlue (r • chE0) ξ')) 0 v w =
      -(r * (∑ a, chraU v a * chraU w a + chraMu v * chraMu w) +
        ∑ a, ∑ b, chraU v a * chraU w b * chBeta ξ' a b +
        chraMu v * ∑ b, chraU w b * chQ ξ' b + chraMu w * ∑ a, chraU v a * chQ ξ' a) := by
  unfold chD2
  simp only [chra_jet2, ch_C2_zero, chra_C2sum]
  unfold chraU chraMu
  simp [chE0, Fin.sum_univ_three]
  ring


private lemma chra_U (J : Face) (a : Fin 3) (i : FreeIdx J) : chU J a i = chraU (faceTan J i) a := by
  simp [chU, chV, chraU, Matrix.mul_apply, mul_comm]

theorem ch_red_grad (J : Face) (r : ℝ) (ξ' : Noise' → ℝ) (i : FreeIdx J) :
    chGrad J (chModelJet (chGlue (r • chE0) ξ')) i = 2 * r * ((chU J)ᵀ.mulVec (chEta ξ')) i := by
  unfold chGrad
  simp only [Fin.sum_univ_four, ch_red_val, chra_D1_0]
  simp [Matrix.mulVec, dotProduct, chra_U, mul_comm]
  ring

private lemma chra_kap_symm (a b : Fin 3) (j : Fin 6) : chKap a b j = chKap b a j := by
  have h : chKapR a b j = chKapR b a j := by
    fin_cases a <;> fin_cases b <;> fin_cases j <;> rfl
  unfold chKap
  rw [h, show (2 * (a : ℝ) + 3) * (2 * (b : ℝ) + 3) * (2 * (j : ℝ) + 3) =
    (2 * (b : ℝ) + 3) * (2 * (a : ℝ) + 3) * (2 * (j : ℝ) + 3) by ring]

private lemma chra_beta_symm (ξ' : Noise' → ℝ) (a b : Fin 3) : chBeta ξ' a b = chBeta ξ' b a := by
  unfold chBeta
  exact Finset.sum_congr rfl fun j _ => by rw [chra_kap_symm]

theorem ch_red_hess (J : Face) (r : ℝ) (hr : 0 < r) (ξ' : Noise' → ℝ) :
    -(chHess J (chModelJet (chGlue (r • chE0) ξ'))) =
      (2 * r) • ((chU J)ᵀ * chNegS r ξ' * chU J) -
        (2 : ℝ) • Matrix.vecMulVec ((chU J)ᵀ.mulVec (chEta ξ')) ((chU J)ᵀ.mulVec (chEta ξ')) := by
  have hr0 : r ≠ 0 := hr.ne'
  ext i j
  simp only [chHess, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_four, ch_red_val, chra_D1_0, chra_D1_1, chra_D1_2, chra_D1_3, chra_D2]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, chra_U, chNegS, Fin.sum_univ_three, Matrix.transpose_apply]
  simp only [chra_beta_symm ξ' 1 0, chra_beta_symm ξ' 2 0, chra_beta_symm ξ' 2 1]
  field_simp
  ring

theorem ch_reduced_pt (J : Face) (u ε r : ℝ) (hr : 0 < r) (ξ' : Noise' → ℝ) :
    chRiceInt J u ε (chModelJet (chGlue (r • chE0) ξ')) ≤
      (if ∀ i : FreeIdx J, |2 * r * ((chU J)ᵀ.mulVec (chEta ξ')) i| ≤ (1 + 1 / 10 ^ 6) * ε then 1 else 0) *
        ((2 * r) ^ faceDim J * chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J) *
          (if u - 1500 * ε ≤ r ^ 2 then 1 else 0)) := by
  classical
  set M := (chU J)ᵀ * chNegS r ξ' * chU J with hM
  set w := (chU J)ᵀ.mulVec (chEta ξ') with hw
  have hD : 0 ≤ chDetPos M := by
    unfold chDetPos
    split_ifs with h
    · exact h.det_nonneg
    · exact le_refl _
  have hval : ∑ c, chVal (chModelJet (chGlue (r • chE0) ξ')) c ^ 2 = r ^ 2 := by
    simp [Fin.sum_univ_four, ch_red_val]
  have hH := ch_red_hess J r hr ξ'
  unfold chRiceInt
  simp only [ch_red_grad, hval]
  by_cases hc : (∀ i : FreeIdx J, |2 * r * w i| ≤ (1 + 1 / 10 ^ 6) * ε) ∧
      (-(chHess J (chModelJet (chGlue (r • chE0) ξ')))).PosSemidef ∧ u - 1500 * ε ≤ r ^ 2
  · obtain ⟨h1, h2, h3⟩ := hc
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos h3]
    have hww : (((2 : ℝ) • Matrix.vecMulVec w w)).PosSemidef := by
      have := (Matrix.posSemidef_vecMulVec_self_star w).smul (show (0 : ℝ) ≤ 2 by norm_num)
      simpa using this
    have hH' : -(chHess J (chModelJet (chGlue (r • chE0) ξ'))) =
        (2 * r) • M - (2 : ℝ) • Matrix.vecMulVec w w := hH
    have h2' := h2
    rw [hH'] at h2'
    have hBA : (((2 * r) • M) - ((2 * r) • M - (2 : ℝ) • Matrix.vecMulVec w w)).PosSemidef := by
      simpa using hww
    have hmono := ch_det_mono h2' hBA
    have hB : ((2 * r) • M).PosSemidef := by
      simpa using h2'.add hBA
    have hMp : M.PosSemidef := by
      have := hB.smul (show (0 : ℝ) ≤ (2 * r)⁻¹ by positivity)
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
    have hA0 := h2.det_nonneg
    rw [Matrix.det_smul, ← hH'] at hmono
    have hdet : (chHess J (chModelJet (chGlue (r • chE0) ξ'))).det =
        (-1) ^ faceDim J * (-(chHess J (chModelJet (chGlue (r • chE0) ξ')))).det := by
      have := Matrix.det_neg (-(chHess J (chModelJet (chGlue (r • chE0) ξ'))))
      simpa using this
    have hMd : chDetPos M = M.det := by
      unfold chDetPos; rw [if_pos hMp]
    rw [hdet, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hA0, hMd]
    linarith
  · rw [if_neg hc]
    positivity
end GwPaper.Cr

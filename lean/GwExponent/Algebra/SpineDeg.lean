-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineLevel
import GwExponent.Algebra.SpinePolEval
import GwExponent.Algebra.SpineTau
import GwExponent.Algebra.Walsh

/-!
# Small degree-`j` response off one label set (package `SpineDeg`, MLS Thm 4.3 proof, per degree)

Under H1 and the chain-norm hypothesis (N) at degree `j ≥ 24` (`∑_c ‖T_c‖ ≤ N ‖P_j‖` if `P_j ≠ 0`):
one set `E_j` of mass `≤ spineMass j d_j s C0 τ_j` with `|f_j(μ_θ)| ≤ c σ / (8 W)` off `E_j`.

Proof plan. If `polTensor C j = 0`: `tEval_polTensor` gives `j! f_j(y) = 0`, so `f_j = 0`; `E = ∅`. Otherwise
`spine_level` with `d = dSp j` (`dSp_spec`), `τ = tauJ c W N h j d` (`tauJ_pos`). Off `E`:
`j! |f_j(μ)| = |⟨P_j, μ^{⊗j}⟩| ≤ N ‖P_j‖ h^j √τ^d` and `‖P_j‖ = √(j!) √(‖f_j‖²) ≤ √(j!) σ` (`tNormSq_polTensor`,
`degNormSq_le_nullVar`, `tNorm`, `Real.sqrt_mul`); `tauJ_bound`; divide by `j! = √(j!)²`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The mass budget `spineMass` is nonnegative when `C0 ≥ 0` and `τ > 0`. -/
private theorem spineMass_nonneg_of {j d s : ℕ} {C0 τ : ℝ} (hC0 : 0 ≤ C0) (hτ : 0 < τ) :
    0 ≤ spineMass j d s C0 τ := by
  unfold spineMass
  apply div_nonneg _ hτ.le
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (Nat.cast_nonneg d))
    (Nat.cast_nonneg s)) hC0

theorem spine_degree (μ : Θ → ι → ℝ) {h C0 c W N : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hc : 0 < c) (hW : 0 < W)
    (hN : 0 < N) (C : Circuit ι) (hC : IsML (toPoly C)) {j : ℕ} (hj : 24 ≤ j)
    (hNorm : polTensor C j ≠ 0 →
      ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) ≤ N * tNorm (polTensor C j)) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * spineMass j (dSp j) C.size C0 (tauJ c W N h j (dSp j)) ∧
      ∀ θ ∉ E, |degPart (cubeFn C) j (μ θ)| ≤ c * Real.sqrt (nullVar (cubeFn C)) / (8 * W) := by
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hj1 : 1 ≤ j := by omega
  have hτ : 0 < tauJ c W N h j (dSp j) := tauJ_pos hc hW hN hh j (dSp j)
  obtain ⟨hd, hj8⟩ := dSp_spec hj
  have hmass : 0 ≤ spineMass j (dSp j) C.size C0 (tauJ c W N h j (dSp j)) :=
    spineMass_nonneg_of hC0 hτ
  have hnv : 0 ≤ c * Real.sqrt (nullVar (cubeFn C)) / (8 * W) :=
    div_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg _)) (by linarith)
  by_cases hT : polTensor C j = 0
  · -- Vanishing tensor: the degree-`j` part is identically zero, so the exceptional set is empty.
    refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hmass
    · intro θ _
      have h0 : tEval (polTensor C j) (μ θ) = 0 := by
        rw [hT]
        simp [tEval]
      have hz : (j.factorial : ℝ) * degPart (cubeFn C) j (μ θ) = 0 := by
        rw [← tEval_polTensor hC j (μ θ), h0]
      have hdeg : degPart (cubeFn C) j (μ θ) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hfac.ne'
      rw [hdeg, abs_zero]
      exact hnv
  · -- Nonvanishing tensor: apply the level-set lemma, then the chain-norm and the level bound.
    obtain ⟨E, hcard, hbound⟩ := spine_level μ hh hμ hC0 hF hτ C hd hj8
    refine ⟨E, hcard, ?_⟩
    intro θ hθ
    have hb := hbound θ hθ
    have hN' : (∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch)) ≤ N * tNorm (polTensor C j) :=
      hNorm hT
    set τ := tauJ c W N h j (dSp j) with hτdef
    -- The coefficient norm of `P_j` is at most `√(j!) σ`.
    have hsq : tNorm (polTensor C j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
      unfold tNorm
      rw [tNormSq_polTensor hC j, ← Real.sqrt_mul hfac.le]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (degNormSq_le_nullVar _ hj1) hfac.le
    have hA0 : 0 ≤ N * h ^ j * Real.sqrt τ ^ dSp j :=
      mul_nonneg (mul_nonneg hN.le (pow_nonneg hh.le j)) (pow_nonneg (Real.sqrt_nonneg _) _)
    have hA' : N * h ^ j * Real.sqrt τ ^ dSp j ≤ c * Real.sqrt (j.factorial : ℝ) / (8 * W) :=
      tauJ_bound hc hW hN hh hd
    -- Off `E`: `|T(μ_θ)| ≤ ‖T‖ · N h^j √τ^d`.
    have h1 : |tEval (polTensor C j) (μ θ)| ≤
        tNorm (polTensor C j) * (N * h ^ j * Real.sqrt τ ^ dSp j) := by
      have hS : (∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch)) * h ^ j * Real.sqrt τ ^ dSp j ≤
          (N * tNorm (polTensor C j)) * h ^ j * Real.sqrt τ ^ dSp j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN' (pow_nonneg hh.le j))
          (pow_nonneg (Real.sqrt_nonneg _) _)
      calc |tEval (polTensor C j) (μ θ)|
          ≤ (∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch)) * h ^ j * Real.sqrt τ ^ dSp j := hb
        _ ≤ (N * tNorm (polTensor C j)) * h ^ j * Real.sqrt τ ^ dSp j := hS
        _ = tNorm (polTensor C j) * (N * h ^ j * Real.sqrt τ ^ dSp j) := by ring
    have h2 : tNorm (polTensor C j) * (N * h ^ j * Real.sqrt τ ^ dSp j) ≤
        (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) *
          (c * Real.sqrt (j.factorial : ℝ) / (8 * W)) :=
      mul_le_mul hsq hA' hA0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hss : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
      Real.mul_self_sqrt hfac.le
    have h3 : (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) *
        (c * Real.sqrt (j.factorial : ℝ) / (8 * W)) =
        (j.factorial : ℝ) * (c * Real.sqrt (nullVar (cubeFn C)) / (8 * W)) := by
      linear_combination (c * Real.sqrt (nullVar (cubeFn C)) / (8 * W)) * hss
    -- Divide by `j!`: `|tEval T y| = j! |degPart f j y|`.
    have habs : |tEval (polTensor C j) (μ θ)| = (j.factorial : ℝ) * |degPart (cubeFn C) j (μ θ)| := by
      rw [tEval_polTensor hC j (μ θ), abs_mul, abs_of_pos hfac]
    have key : (j.factorial : ℝ) * |degPart (cubeFn C) j (μ θ)| ≤
        (j.factorial : ℝ) * (c * Real.sqrt (nullVar (cubeFn C)) / (8 * W)) := by
      rw [← habs, ← h3]
      exact h1.trans (h2.trans le_rfl)
    exact le_of_mul_le_mul_left key hfac

end GwExponent.Algebra

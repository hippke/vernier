-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the SU(2) rotation `chU2` and the equivariance of the model

## Proof plan
* `ch_U2_orth`: case `twoF x = 0` trivial; otherwise `ext i j; fin_cases i <;> fin_cases j`,
  `simp [chU2, Matrix.mul_apply, Fin.sum_univ_four]`, `(√t)⁻¹² · t = 1` with `t = twoF x = Σ x_i²` (`Real.sq_sqrt`,
  `field_simp`, `ring`).
* `ch_U2_col`: entries of `(chU2 x)ᵀ x`: first `= Σ x_i² / √t = √t`, the others vanish (`ring`).
* `ch_U2_comm`: `ext i j; fin_cases i <;> fin_cases j; simp [chU2, Rcov, Matrix.mul_apply]; ring` (the matrix is
  complex-linear on `ℂ²`).
* `ch_modelJet_equiv`: `chAmod p (c', j) = ℓ_{p,j} · R_p p.1 c'` with `R_p ∈ {1, Rcov(-i), -1}`; then
  `Σ_{c'',j} ℓ R_{c c''} Σ_{c'} O_{c'' c'} ξ_{c' j} = Σ_{c'} (R O)_{c c'} …` and `R O = O R` (`hO` with `g = -I`, `g = -1`,
  and `g = 1` for the value slot, `Rcov 1 = 1`); `Finset.sum_comm`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_U2_orth (x : Fin 4 → ℝ) : (chU2 x)ᵀ * chU2 x = 1 := by
  unfold chU2
  split_ifs with h
  · simp
  · have ht : 0 ≤ twoF x := by unfold twoF; positivity
    have hs : Real.sqrt (twoF x) ^ 2 = twoF x := Real.sq_sqrt ht
    have hinv : (Real.sqrt (twoF x))⁻¹ ^ 2 * twoF x = 1 := by
      rw [inv_pow, hs]; exact inv_mul_cancel₀ h
    have hsum : twoF x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simp [twoF, Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      first
      | ring1
      | linear_combination hinv - (Real.sqrt (twoF x))⁻¹ ^ 2 * hsum

theorem ch_U2_col (x : Fin 4 → ℝ) : (chU2 x)ᵀ.mulVec x = chRad x • chE0 := by
  unfold chU2 chRad
  split_ifs with h
  · have a0 : x 0 ^ 2 = 0 := by
      simp [twoF, Fin.sum_univ_four] at h
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have a1 : x 1 ^ 2 = 0 := by
      simp [twoF, Fin.sum_univ_four] at h
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have a2 : x 2 ^ 2 = 0 := by
      simp [twoF, Fin.sum_univ_four] at h
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have a3 : x 3 ^ 2 = 0 := by
      simp [twoF, Fin.sum_univ_four] at h
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have hx : x = 0 := by
      funext i
      fin_cases i
      · simpa using a0
      · simpa using a1
      · simpa using a2
      · simpa using a3
    rw [hx]
    simp [twoF]
  · have ht : 0 ≤ twoF x := by unfold twoF; positivity
    have hs : Real.sqrt (twoF x) ^ 2 = twoF x := Real.sq_sqrt ht
    have hsne : Real.sqrt (twoF x) ≠ 0 := by
      rw [Ne, Real.sqrt_eq_zero ht]; exact h
    have hinv_s : (Real.sqrt (twoF x))⁻¹ * Real.sqrt (twoF x) = 1 := inv_mul_cancel₀ hsne
    have hsum : twoF x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simp [twoF, Fin.sum_univ_four]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, chE0, Pi.single, Function.update] <;>
      first
      | ring1
      | linear_combination (-(Real.sqrt (twoF x))⁻¹) * hsum - (Real.sqrt (twoF x))⁻¹ * hs
          + Real.sqrt (twoF x) * hinv_s

theorem ch_U2_comm (x : Fin 4 → ℝ) (g : ℂ) : chU2 x * Rcov g = Rcov g * chU2 x := by
  unfold chU2
  split_ifs
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rcov, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Slotwise equivariance: a block `f j · R c c'` with `R` commuting with `O`. -/
private lemma ch_slot_equiv (O R : Matrix (Fin 4) (Fin 4) ℝ) (hR : O * R = R * O) (f : Fin 7 → ℝ)
    (ξ : Noise → ℝ) (c : Fin 4) :
    ∑ m : Noise, (f m.2 * R c m.1) * (∑ c', O m.1 c' * ξ (c', m.2)) =
      ∑ c', O c c' * ∑ m : Noise, (f m.2 * R c' m.1) * ξ m := by
  have hL : ∑ m : Noise, (f m.2 * R c m.1) * (∑ c', O m.1 c' * ξ (c', m.2)) =
      ∑ j : Fin 7, ∑ c' : Fin 4, f j * (R * O) c c' * ξ (c', j) := by
    have e0 : ∑ m : Noise, (f m.2 * R c m.1) * (∑ c', O m.1 c' * ξ (c', m.2)) =
        ∑ c'' : Fin 4, ∑ j : Fin 7, ∑ c' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    have e1 : ∑ c'' : Fin 4, ∑ j : Fin 7, ∑ c' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) =
        ∑ j : Fin 7, ∑ c'' : Fin 4, ∑ c' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) :=
      Finset.sum_comm
    have e2 : ∑ j : Fin 7, ∑ c'' : Fin 4, ∑ c' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) =
        ∑ j : Fin 7, ∑ c' : Fin 4, ∑ c'' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have e3 : ∀ (j : Fin 7) (c' : Fin 4), ∑ c'' : Fin 4, (f j * R c c'') * (O c'' c' * ξ (c', j)) =
        f j * (R * O) c c' * ξ (c', j) := by
      intro j c'
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e0, e1, e2]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c' _ => e3 j c'
  have hR' : ∑ c' : Fin 4, O c c' * ∑ m : Noise, (f m.2 * R c' m.1) * ξ m =
      ∑ j : Fin 7, ∑ c'' : Fin 4, f j * (O * R) c c'' * ξ (c'', j) := by
    have e0 : ∑ c' : Fin 4, O c c' * ∑ m : Noise, (f m.2 * R c' m.1) * ξ m =
        ∑ c' : Fin 4, ∑ c'' : Fin 4, ∑ j : Fin 7, O c c' * ((f j * R c' c'') * ξ (c'', j)) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    have e1 : ∑ c' : Fin 4, ∑ c'' : Fin 4, ∑ j : Fin 7, O c c' * ((f j * R c' c'') * ξ (c'', j)) =
        ∑ c'' : Fin 4, ∑ c' : Fin 4, ∑ j : Fin 7, O c c' * ((f j * R c' c'') * ξ (c'', j)) :=
      Finset.sum_comm
    have e2 : ∑ c'' : Fin 4, ∑ c' : Fin 4, ∑ j : Fin 7, O c c' * ((f j * R c' c'') * ξ (c'', j)) =
        ∑ c'' : Fin 4, ∑ j : Fin 7, ∑ c' : Fin 4, O c c' * ((f j * R c' c'') * ξ (c'', j)) :=
      Finset.sum_congr rfl fun c'' _ => Finset.sum_comm
    have e3 : ∑ c'' : Fin 4, ∑ j : Fin 7, ∑ c' : Fin 4, O c c' * ((f j * R c' c'') * ξ (c'', j)) =
        ∑ j : Fin 7, ∑ c'' : Fin 4, ∑ c' : Fin 4, O c c' * ((f j * R c' c'') * ξ (c'', j)) :=
      Finset.sum_comm
    have e4 : ∀ (j : Fin 7) (c'' : Fin 4), ∑ c' : Fin 4, O c c' * ((f j * R c' c'') * ξ (c'', j)) =
        f j * (O * R) c c'' * ξ (c'', j) := by
      intro j c''
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e0, e1, e2, e3]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c'' _ => e4 j c''
  rw [hL, hR', hR]

theorem ch_modelJet_equiv (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : ∀ g : ℂ, O * Rcov g = Rcov g * O)
    (ξ : Noise → ℝ) : chModelJet (chBlockAct O ξ) = chCompAct O (chModelJet ξ) := by
  funext p
  obtain ⟨c, s⟩ := p
  have key : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 7 → ℝ), O * R = R * O →
      (∀ (c' : Fin 4) (m : Noise), chAmod (c', s) m = f m.2 * R c' m.1) →
      chModelJet (chBlockAct O ξ) (c, s) = chCompAct O (chModelJet ξ) (c, s) := by
    intro R f hR hA
    simp only [chModelJet, chCompAct, Matrix.mulVec, dotProduct, chBlockAct, hA]
    exact ch_slot_equiv O R hR f ξ c
  cases s with
  | inl u =>
    refine key 1 (fun j => if j = 0 then 1 else 0) (by simp) ?_
    intro c' m
    by_cases h1 : c' = m.1 <;> by_cases h2 : m.2 = 0 <;> simp [chAmod, Matrix.one_apply, h1, h2]
  | inr t =>
    cases t with
    | inl k =>
      exact key (Rcov (-Complex.I)) (fun j => chC1 k j) (hO _) (fun _ _ => rfl)
    | inr kl =>
      refine key 1 (fun j => -chC2 kl.1 kl.2 j) (by simp) ?_
      intro c' m
      simp only [chAmod, Matrix.one_apply]
      split_ifs <;> ring

end GwPaper.Cr

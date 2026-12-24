-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the Rice integrand is invariant under orthogonal maps of the component index

## Proof plan
`chVal`, `chD1 · · v`, `chD2 · · v w` of `chCompAct O z` are `O` applied to the component vectors of `z`
(`Finset.sum_comm`, `Finset.mul_sum`). Every quantity in `chRiceInt` is a sum over components of a product of two such
vectors: `Σ_c (O a)_c (O b)_c = Σ_c a_c b_c` from `Oᵀ O = 1` (`Matrix.mul_apply`, `Matrix.transpose_apply`,
`Finset.sum_comm`). Hence `chGrad`, `chHess` and `Σ_c chVal² ` are unchanged and so is `chRiceInt` (`simp only`
with the three equalities; `congr`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_compAct_sum_mul (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1) (a b : Fin 4 → ℝ) :
    ∑ c, (∑ c', O c c' * a c') * (∑ c', O c c' * b c') = ∑ c, a c * b c := by
  have h : ∀ c' d, ∑ c, O c c' * O c d = if c' = d then 1 else 0 := by
    intro c' d
    have := congrFun (congrFun hO c') d
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have e1 : ∀ c, (∑ c', O c c' * a c') * (∑ d, O c d * b d)
      = ∑ c', ∑ d, (O c c' * O c d) * (a c' * b d) := by
    intro c
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ c', ∑ c, ∑ d, (O c c' * O c d) * (a c' * b d) = a c' * b c' := by
    intro c'
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h]
    simp
  exact Finset.sum_congr rfl fun c' _ => e2 c'

private lemma chorth_d1 (O : Matrix (Fin 4) (Fin 4) ℝ) (z : JetIdx → ℝ) (c : Fin 4) (v : Θ) :
    chD1 (chCompAct O z) c v = ∑ c', O c c' * chD1 z c' v := by
  unfold chD1 chCompAct
  simp_rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun k _ => by ring

private lemma chorth_d2 (O : Matrix (Fin 4) (Fin 4) ℝ) (z : JetIdx → ℝ) (c : Fin 4) (v w : Θ) :
    chD2 (chCompAct O z) c v w = ∑ c', O c c' * chD2 z c' v w := by
  unfold chD2 chCompAct
  simp only [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

private lemma chorth_val (O : Matrix (Fin 4) (Fin 4) ℝ) (z : JetIdx → ℝ) (c : Fin 4) :
    chVal (chCompAct O z) c = ∑ c', O c c' * chVal z c' := rfl

theorem ch_riceInt_orth (J : Face) (u ε : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1)
    (z : JetIdx → ℝ) : chRiceInt J u ε (chCompAct O z) = chRiceInt J u ε z := by
  have hg : chGrad J (chCompAct O z) = chGrad J z := by
    funext i
    unfold chGrad
    simp_rw [chorth_val, chorth_d1]
    rw [ch_compAct_sum_mul O hO (chVal z) (fun c => chD1 z c (faceTan J i))]
  have hs : ∑ c, chVal (chCompAct O z) c ^ 2 = ∑ c, chVal z c ^ 2 := by
    simp_rw [chorth_val, sq]
    exact ch_compAct_sum_mul O hO (chVal z) (chVal z)
  have hh : chHess J (chCompAct O z) = chHess J z := by
    ext i j
    unfold chHess
    simp_rw [chorth_val, chorth_d1, chorth_d2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [ch_compAct_sum_mul O hO (fun c => chD1 z c (faceTan J i)) (fun c => chD1 z c (faceTan J j)),
      ch_compAct_sum_mul O hO (chVal z) (fun c => chD2 z c (faceTan J j) (faceTan J i))]
  unfold chRiceInt
  rw [hg, hs, hh]

end GwPaper.Cr

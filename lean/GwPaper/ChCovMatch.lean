-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChJetCov
import GwPaper.ChParseval

/-!
# Ch: the model has the jet covariance

`Σ_m A_{pm} A_{qm} = jetCov p q` for the model matrix `chAmod`.

## Proof plan
Write `chAmod p (c', j) = ℓ_{slot p, j} · R_{slot p} p.1 c'` with `R = 1, Rcov(-i), Rcov(-1)` for orders 0, 1, 2 and
`ℓ = δ_{j0}`, `chC1 k j`, `chC2 k l j`. Then
`Σ_m A_pm A_qm = (Σ_j ℓ_{p j} ℓ_{q j}) · (R_p R_qᵀ) p.1 q.1` (`Finset.sum_product`, `Fintype.sum_prod_type`).
* `Σ_j ℓ_{p j} ℓ_{q j} = ⟨Π ψ⟩` by `ch_parseval` (both factors are polynomials of degree `≤ 6` in `s`: `chPsi k s` is
  a monomial; take `a, b : Fin 7 → ℝ` the coefficient vectors; the value slot is the constant polynomial `1` and
  `chAvg (1 · p_j) = δ_{j0}` by `ch_legN_orth` with `chLegN 0 = 1`).
* `R_p R_qᵀ = Rcov(u_p conj(u_q))` with `u = 1, -i, -1` (`Rcov` is a ring hom from `ℂ` to `4×4` matrices and
  `Rcov(g)ᵀ = Rcov(conj g)`; `ext i j; fin_cases i <;> fin_cases j <;> simp [Rcov, Matrix.mul_apply]`).
* Compare with `ch_jetCov_eq`: `(-1)^{|a|} i^{|a|+|b|} = u_p · conj(u_q)` for all nine order pairs (case split on
  `p.2`, `q.2`; `Complex.ext_iff`, `Complex.I_sq`). The direction products: `Fin.append (jetDirs p.2) (jetDirs q.2)`
  evaluated on `Pi.single` vectors gives `Π ψ_{k_r}` (`Fin.prod_univ_add`, `Fin.append_left`, `Fin.append_right`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Polynomial attached to a jet slot. -/
private def chcmF : (Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) → ℝ → ℝ
  | Sum.inl _, _ => 1
  | Sum.inr (Sum.inl k), s => chPsi k s
  | Sum.inr (Sum.inr kl), s => chPsi kl.1 s * chPsi kl.2 s

private def chcmL (a : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) (j : Fin 7) : ℝ :=
  chAvg fun s => chcmF a s * chLegN j s

private def chcmU : (Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => -Complex.I
  | Sum.inr (Sum.inr _) => -1

private lemma chcm_legN0 (s : ℝ) : chLegN 0 s = 1 := by
  simp [chLegN, chLegP]

private lemma chcm_L0 (j : Fin 7) : chcmL (Sum.inl ()) j = if j = 0 then 1 else 0 := by
  have h := ch_legN_orth 0 j (by norm_num) (by omega)
  unfold chcmL
  simp only [chcmF, one_mul]
  have h2 : (fun s => chLegN (j : ℕ) s) = fun s => chLegN 0 s * chLegN j s := by
    funext s; rw [chcm_legN0, one_mul]
  rw [show (fun s => chLegN (j : ℕ) s) = chLegN (j : ℕ) from rfl] at h2
  rw [h2, h]
  by_cases hj : j = 0
  · subst hj; simp
  · have : (0 : ℕ) ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
    simp [this, hj]

private lemma chcm_amod (p : JetIdx) (m : Noise) :
    chAmod p m = chcmL p.2 m.2 * Rcov (chcmU p.2) p.1 m.1 := by
  obtain ⟨c, a⟩ := p
  obtain ⟨d, j⟩ := m
  rcases a with u | k | ⟨k, l⟩
  · obtain rfl : u = () := Subsingleton.elim _ _
    simp only [chAmod, chcm_L0, chcmU]
    fin_cases c <;> fin_cases d <;> fin_cases j <;> simp [Rcov]
  · simp only [chAmod, chcmL, chcmU, chcmF, chC1]
  · simp only [chAmod, chcmL, chcmU, chcmF, chC2]
    fin_cases c <;> fin_cases d <;> simp [Rcov]

private lemma chcm_mono (n : Fin 7) (c : ℝ) (s : ℝ) :
    c * s ^ (n : ℕ) = ∑ m : Fin 7, (Pi.single n c : Fin 7 → ℝ) m * s ^ (m : ℕ) := by
  simp [Pi.single_apply]

private lemma chcm_poly (a : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) :
    ∃ c : Fin 7 → ℝ, ∀ s, chcmF a s = ∑ n : Fin 7, c n * s ^ (n : ℕ) := by
  rcases a with u | k | ⟨k, l⟩
  · refine ⟨Pi.single 0 1, fun s => ?_⟩
    have := chcm_mono 0 1 s
    simpa [chcmF] using this
  · refine ⟨Pi.single ⟨k.val + 1, by omega⟩
      (2 * π * (Tspan / 2) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)), fun s => ?_⟩
    rw [← chcm_mono]
    simp only [chcmF, chPsi]
    ring
  · refine ⟨Pi.single ⟨k.val + l.val + 2, by omega⟩
      ((2 * π * (Tspan / 2) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) *
       (2 * π * (Tspan / 2) ^ (l.val + 1) / ((l.val + 1).factorial : ℝ))), fun s => ?_⟩
    rw [← chcm_mono]
    simp only [chcmF, chPsi]
    ring

private lemma chcm_parseval (a b : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) :
    ∑ j : Fin 7, chcmL a j * chcmL b j = chAvg fun s => chcmF a s * chcmF b s := by
  obtain ⟨c, hc⟩ := chcm_poly a
  obtain ⟨d, hd⟩ := chcm_poly b
  have h := ch_parseval c d
  have e1 : (fun s => chcmF a s * chcmF b s) =
      fun s => (∑ n : Fin 7, c n * s ^ (n : ℕ)) * (∑ n : Fin 7, d n * s ^ (n : ℕ)) := by
    funext s; rw [hc, hd]
  have e2 : ∀ j : Fin 7, chcmL a j = chAvg (fun s => (∑ n : Fin 7, c n * s ^ (n : ℕ)) * chLegN j s) := by
    intro j; unfold chcmL; congr 1; funext s; rw [hc]
  have e3 : ∀ j : Fin 7, chcmL b j = chAvg (fun s => (∑ n : Fin 7, d n * s ^ (n : ℕ)) * chLegN j s) := by
    intro j; unfold chcmL; congr 1; funext s; rw [hd]
  rw [e1, h]
  exact Finset.sum_congr rfl fun j _ => by rw [e2, e3]

private lemma chcm_prod_append {n m : ℕ} (u : Fin n → Θ) (v : Fin m → Θ) (s : ℝ) :
    ∏ r : Fin (n + m), ∑ k, Fin.append u v r k * chPsi k s =
      (∏ r : Fin n, ∑ k, u r k * chPsi k s) * ∏ r : Fin m, ∑ k, v r k * chPsi k s := by
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma chcm_dirs (a : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) (s : ℝ) :
    ∏ r : Fin (jetOrd a), ∑ k, jetDirs a r k * chPsi k s = chcmF a s := by
  rcases a with ⟨⟩ | k | ⟨k, l⟩
  · exact (Fin.prod_univ_zero _).trans rfl
  · exact (Fin.prod_univ_one _).trans (by simp [jetDirs, chcmF, Pi.single_apply])
  · exact (Fin.prod_univ_two _).trans (by simp [jetDirs, chcmF, Pi.single_apply])

private lemma chcm_RR (u v : ℂ) (i j : Fin 4) :
    ∑ c : Fin 4, Rcov u i c * Rcov v j c = Rcov (u * (starRingEnd ℂ) v) i j := by
  fin_cases i <;> fin_cases j <;> simp [Rcov, Fin.sum_univ_four] <;> ring

private lemma chcm_Rreal (r : ℝ) (g : ℂ) (i j : Fin 4) :
    Rcov ((r : ℂ) * g) i j = r * Rcov g i j := by
  fin_cases i <;> fin_cases j <;> simp [Rcov]

private lemma chcm_key (a b : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) :
    chcmU a * (starRingEnd ℂ) (chcmU b) =
      (((-1 : ℝ) ^ jetOrd a : ℝ) : ℂ) * Complex.I ^ (jetOrd a + jetOrd b) := by
  rcases a with u | k | ⟨k, l⟩ <;> rcases b with u' | k' | ⟨k', l'⟩ <;>
    simp [chcmU, jetOrd, pow_succ, Complex.ext_iff]

theorem ch_Amod_cov (p q : JetIdx) : ∑ m, chAmod p m * chAmod q m = jetCov p q := by
  rw [ch_jetCov_eq]
  obtain ⟨c, a⟩ := p
  obtain ⟨d, b⟩ := q
  have hS : (chAvg fun s => ∏ r, ∑ k,
      Fin.append (jetDirs (c, a).2) (jetDirs (d, b).2) r k * chPsi k s) =
      ∑ j : Fin 7, chcmL a j * chcmL b j := by
    rw [chcm_parseval]
    congr 1; funext s
    simp only []
    rw [chcm_prod_append, chcm_dirs, chcm_dirs]
  rw [hS]
  have h1 : ∑ m : Noise, chAmod (c, a) m * chAmod (d, b) m =
      (∑ j : Fin 7, chcmL a j * chcmL b j) *
        ∑ c' : Fin 4, Rcov (chcmU a) c c' * Rcov (chcmU b) d c' := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [chcm_amod, chcm_amod]
    simp only []
    ring
  rw [h1, chcm_RR, chcm_key]
  simp only []
  rw [chcm_Rreal, mul_comm (Complex.I ^ (jetOrd a + jetOrd b)), chcm_Rreal]
  ring

end GwPaper.Cr

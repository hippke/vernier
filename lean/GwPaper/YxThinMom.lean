-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxDefs

/-!
# Yx: second moment identity behind the thinning chi-square (package)

For `K` uniform signs `s_k`: `∑_s (∏_k (1 + α s_k) - (1 + α ∑_k s_k))² = 2^K ((1 + α²)^K - 1 - K α²)`, and the two
basic sums `∑_s ∏_k (1 + α s_k) = 2^K`, `∑_s (1 + α ∑_k s_k) = 2^K`. Checked exactly (rationals) for `K ≤ 6`.

Proof plan. Product sums by `Fintype.prod_sum` backwards: `∑_s ∏_k g_k(s_k) = ∏_k (g_k true + g_k false)`.
* `∑_s ∏ (1 + α sgn) = ∏_k 2 = 2^K`; `∑_s ∏ (1 + α sgn)² = ∏_k (2 + 2α²) = 2^K (1+α²)^K`
  (`Fintype.sum_bool`, `sgn`, `ring`; `Finset.prod_const`, `Finset.card_fin`, `mul_pow`).
* `∑_s sgn (s i) = 0` and `∑_s sgn (s i) sgn (s l) = 2^K [i = l]`, `∑_s sgn (s i) ∏_k (1 + α sgn (s k)) = 2^K α`
  (the product formula with one modified factor: `g_i b = sgn b (1 + α sgn b)` sums to `2α`, the others to `2`;
  `Finset.prod_mul_prod_compl`/`Finset.mul_prod_erase`).
* Expand the square (`sub_sq`, `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_comm`):
  `2^K (1+α²)^K - 2 (2^K + α · K · 2^K α) + (2^K + α² K 2^K)`; `ring`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

/-- product sums over sign vectors -/
theorem yx_aux_prod_sum (K : ℕ) (g : Fin K → Bool → ℝ) :
    ∑ s : Fin K → Bool, ∏ k, g k (s k) = ∏ k, (g k true + g k false) := by
  have h := Finset.prod_univ_sum (fun k => (Finset.univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [Fintype.sum_bool]

theorem yx_aux_prod (K : ℕ) (α : ℝ) : ∑ s : Fin K → Bool, ∏ k, (1 + α * sgn (s k)) = 2 ^ K := by
  rw [yx_aux_prod_sum K (fun _ b => 1 + α * sgn b)]
  have : ∀ k : Fin K, ((1 + α * sgn true) + (1 + α * sgn false)) = 2 := by
    intro k; simp [sgn]; ring
  rw [Finset.prod_congr rfl (fun k _ => this k)]
  simp

theorem yx_aux_one (K : ℕ) : ∑ s : Fin K → Bool, (1 : ℝ) = 2 ^ K := by
  simp

theorem yx_aux_sgn (K : ℕ) (i : Fin K) : ∑ s : Fin K → Bool, sgn (s i) = 0 := by
  have h := yx_aux_prod_sum K (fun k b => if k = i then sgn b else 1)
  have e : ∀ s : Fin K → Bool, (∏ k, if k = i then sgn (s k) else (1 : ℝ)) = sgn (s i) := by
    intro s; simp
  simp only [e] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [sgn]

theorem yx_aux_sgn_prod (K : ℕ) (α : ℝ) (i : Fin K) :
    ∑ s : Fin K → Bool, sgn (s i) * ∏ k, (1 + α * sgn (s k)) = 2 ^ K * α := by
  have h := yx_aux_prod_sum K (fun k b => (1 + α * sgn b) * (if k = i then sgn b else 1))
  have e : ∀ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k)) * (if k = i then sgn (s k) else (1 : ℝ)))
      = sgn (s i) * ∏ k, (1 + α * sgn (s k)) := by
    intro s; rw [Finset.prod_mul_distrib]; simp [mul_comm]
  simp only [e] at h
  rw [h]
  have : ∀ k : Fin K, ((1 + α * sgn true) * (if k = i then sgn true else 1)
      + (1 + α * sgn false) * (if k = i then sgn false else 1)) = 2 * (if k = i then α else 1) := by
    intro k; split_ifs <;> simp [sgn] <;> ring
  rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_mul_distrib]
  simp

theorem yx_aux_sgn_sgn (K : ℕ) (i l : Fin K) :
    ∑ s : Fin K → Bool, sgn (s i) * sgn (s l) = if i = l then 2 ^ K else 0 := by
  split_ifs with hil
  · subst hil
    have : ∀ s : Fin K → Bool, sgn (s i) * sgn (s i) = 1 := by
      intro s; cases s i <;> simp [sgn]
    simp [this]
  · have h := yx_aux_prod_sum K (fun k b => (if k = i then sgn b else 1) * (if k = l then sgn b else 1))
    have e : ∀ s : Fin K → Bool, (∏ k, (if k = i then sgn (s k) else (1 : ℝ)) *
        (if k = l then sgn (s k) else (1 : ℝ))) = sgn (s i) * sgn (s l) := by
      intro s; rw [Finset.prod_mul_distrib]; simp
    simp only [e] at h
    rw [h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [sgn, hil]

theorem yx_aux_lin (K : ℕ) (α : ℝ) : ∑ s : Fin K → Bool, (1 + α * ∑ k, sgn (s k)) = 2 ^ K := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp [yx_aux_sgn]

theorem yx_aux_sq (K : ℕ) (α : ℝ) :
    ∑ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k))) ^ 2 = 2 ^ K * (1 + α ^ 2) ^ K := by
  have : ∀ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k))) ^ 2 = ∏ k, (1 + α * sgn (s k)) ^ 2 := by
    intro s; rw [← Finset.prod_pow]
  simp only [this]
  rw [yx_aux_prod_sum K (fun _ b => (1 + α * sgn b) ^ 2)]
  have : ∀ k : Fin K, ((1 + α * sgn true) ^ 2 + (1 + α * sgn false) ^ 2) = 2 * (1 + α ^ 2) := by
    intro k; simp [sgn]; ring
  rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_mul_distrib]
  simp

theorem yx_aux_cross (K : ℕ) (α : ℝ) :
    ∑ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k))) * (1 + α * ∑ k, sgn (s k)) =
      2 ^ K * (1 + K * α ^ 2) := by
  have : ∀ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k))) * (1 + α * ∑ k, sgn (s k))
      = ∏ k, (1 + α * sgn (s k)) + α * ∑ i, sgn (s i) * ∏ k, (1 + α * sgn (s k)) := by
    intro s; rw [← Finset.sum_mul]; ring
  simp only [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, yx_aux_prod]
  simp only [yx_aux_sgn_prod]
  simp
  ring

theorem yx_aux_linsq (K : ℕ) (α : ℝ) :
    ∑ s : Fin K → Bool, (1 + α * ∑ k, sgn (s k)) ^ 2 = 2 ^ K * (1 + K * α ^ 2) := by
  have : ∀ s : Fin K → Bool, (1 + α * ∑ k, sgn (s k)) ^ 2
      = 1 + 2 * α * ∑ k, sgn (s k) + α ^ 2 * ∑ i, ∑ l, sgn (s i) * sgn (s l) := by
    intro s; rw [← Finset.sum_mul_sum]; ring
  simp only [this]
  have h1 : ∑ s : Fin K → Bool, ∑ k, sgn (s k) = 0 := by
    rw [Finset.sum_comm]; simp [yx_aux_sgn]
  have h2 : ∑ s : Fin K → Bool, ∑ i, ∑ l, sgn (s i) * sgn (s l) = 2 ^ K * K := by
    rw [Finset.sum_comm]
    simp only [fun i : Fin K => Finset.sum_comm (s := (Finset.univ : Finset (Fin K → Bool))) (t := (Finset.univ : Finset (Fin K)))
      (f := fun s l => sgn (s i) * sgn (s l))]
    simp [yx_aux_sgn_sgn]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  simp
  ring

theorem yx_thin_sum_prod (K : ℕ) (α : ℝ) : ∑ s : Fin K → Bool, ∏ k, (1 + α * sgn (s k)) = 2 ^ K := by
  exact yx_aux_prod K α

theorem yx_thin_sum_lin (K : ℕ) (α : ℝ) : ∑ s : Fin K → Bool, (1 + α * ∑ k, sgn (s k)) = 2 ^ K := by
  exact yx_aux_lin K α

theorem yx_thin_mom (K : ℕ) (α : ℝ) :
    ∑ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k)) - (1 + α * ∑ k, sgn (s k))) ^ 2 =
      2 ^ K * ((1 + α ^ 2) ^ K - 1 - K * α ^ 2) := by
  have : ∀ s : Fin K → Bool, (∏ k, (1 + α * sgn (s k)) - (1 + α * ∑ k, sgn (s k))) ^ 2 =
      (∏ k, (1 + α * sgn (s k))) ^ 2 - 2 * ((∏ k, (1 + α * sgn (s k))) * (1 + α * ∑ k, sgn (s k)))
        + (1 + α * ∑ k, sgn (s k)) ^ 2 := by
    intro s; ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, yx_aux_sq, yx_aux_cross,
    yx_aux_linsq]
  ring

end GwPaper.Yw

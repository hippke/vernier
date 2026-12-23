-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WordMatrix

/-!
# Frame estimate for the eighth power of the transfer matrix; bad-label mass (package `MatrixFrame`)

With a frame bound `K₈` at word length 8 and a contractive representation of dimension `r`:
  `E_θ ‖M(μ_θ)⁸‖_F² ≤ K₈ r`, and the bad set `{θ : ‖(k₀ M(μ_θ))⁸‖_F² > η²}` has mass `≤ k₀¹⁶ K₈ r / η²`.

Source: ORDERED.md sect. 2 ("Apply (1) entrywise: E‖M⁸‖_F² ≤ C r h¹⁶/n²"); LOWER.md Thm 2.1 proof
(bad set mass `δ ≤ C L^{2b} k₀¹⁶ h¹⁶ r/n²`).

Extra hypothesis: `0 ≤ K₈` (if `ι` is empty, `FrameBound μ 8 K₈` holds for every `K₈`, including negative ones).

Proof plan.
1. Entry `(a, b)` of `M(μ)⁸` is `∑_{|w|=8} μ_w (wordMat w)_{ab}` (`sum_wordMat_eq_pow`, `Matrix.sum_apply`,
   `Matrix.smul_apply`); apply `FrameBound` with `c_w = (wordMat w)_{ab}`; sum over `a, b`
   (`eθ` is additive: unfold, `Finset.sum_comm`, `Finset.sum_div`); `frob_words_le`.
2. Markov: indicator `≤ frob/η²` pointwise; `(k₀ M)⁸ = k₀⁸ M⁸` (`smul_pow`), `frob (c • A) = c² frob A`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ] {r : ℕ}

/-- `eθ` is additive over finite sums. -/
private lemma mf_eθ_sum {β : Type*} (s : Finset β) (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, eθ (f i) := by
  simp only [eθ]
  rw [Finset.sum_comm, Finset.sum_div]

/-- `eθ` is monotone. -/
private lemma mf_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  gcongr with θ
  exact h θ

/-- `eθ` commutes with a constant factor. -/
private lemma mf_eθ_const_mul (c : ℝ) (f : Θ → ℝ) : eθ (fun θ => c * f θ) = c * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum]
  ring

/-- The Frobenius norm of a power of `op` is a sum of squared entries of word sums. -/
private lemma mf_frob_pow_eq (R : LinRep ι r) (y : ι → ℝ) (j : ℕ) :
    frob ((R.op y) ^ j) = ∑ a, ∑ b, (∑ w : Fin j → ι, (R.wordMat (List.ofFn w)) a b * ∏ t, y (w t)) ^ 2 := by
  rw [← sum_wordMat_eq_pow]
  simp [frob, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Frobenius norm is nonnegative. -/
private lemma mf_frob_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ frob A := by
  unfold frob
  positivity

/-- Scaling a matrix by `c` multiplies its Frobenius norm by `c²`. -/
private lemma mf_frob_smul {r : ℕ} (c : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) : frob (c • A) = c ^ 2 * frob A := by
  unfold frob
  simp [Finset.mul_sum, mul_pow]

theorem frob_pow8_frame (μ : Θ → ι → ℝ) {K8 : ℝ} (hK8 : 0 ≤ K8) (hF : FrameBound μ 8 K8)
    (R : LinRep ι r) (hR : R.Contractive) :
    eθ (fun θ => frob ((R.op (μ θ)) ^ 8)) ≤ K8 * r := by
  have hent : ∀ a b : Fin r, eθ (fun θ => (∑ w : Fin 8 → ι, (R.wordMat (List.ofFn w)) a b * ∏ t, μ θ (w t)) ^ 2)
      ≤ K8 * ∑ w : Fin 8 → ι, (R.wordMat (List.ofFn w)) a b ^ 2 :=
    fun a b => hF (fun w => (R.wordMat (List.ofFn w)) a b)
  calc eθ (fun θ => frob ((R.op (μ θ)) ^ 8))
      = eθ (fun θ => ∑ a, ∑ b, (∑ w : Fin 8 → ι, (R.wordMat (List.ofFn w)) a b * ∏ t, μ θ (w t)) ^ 2) := by
        simp only [mf_frob_pow_eq]
    _ = ∑ a, ∑ b, eθ (fun θ => (∑ w : Fin 8 → ι, (R.wordMat (List.ofFn w)) a b * ∏ t, μ θ (w t)) ^ 2) := by
        simp only [mf_eθ_sum]
    _ ≤ ∑ a, ∑ b, K8 * ∑ w : Fin 8 → ι, (R.wordMat (List.ofFn w)) a b ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    _ = K8 * ∑ w : Fin 8 → ι, frob (R.wordMat (List.ofFn w)) := by
        simp only [frob, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ K8 * r := mul_le_mul_of_nonneg_left (frob_words_le R hR 8) hK8

theorem bad_mass_le (μ : Θ → ι → ℝ) {K8 : ℝ} (hK8 : 0 ≤ K8) (hF : FrameBound μ 8 K8)
    (R : LinRep ι r) (hR : R.Contractive) (k0 : ℝ) {η : ℝ} (hη : 0 < η) :
    eθ (fun θ => if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) ≤
      k0 ^ 16 * K8 * r / η ^ 2 := by
  have hc : 0 ≤ k0 ^ 16 / η ^ 2 := by positivity
  have hk : ∀ θ, (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0)
      ≤ (k0 ^ 16 / η ^ 2) * frob ((R.op (μ θ)) ^ 8) := by
    intro θ
    have hs : frob ((k0 • R.op (μ θ)) ^ 8) = k0 ^ 16 * frob ((R.op (μ θ)) ^ 8) := by
      rw [smul_pow, mf_frob_smul]
      ring
    rw [hs]
    have hG := mf_frob_nonneg ((R.op (μ θ)) ^ 8)
    split_ifs with h
    · calc (1 : ℝ) ≤ k0 ^ 16 * frob ((R.op (μ θ)) ^ 8) / η ^ 2 :=
            (one_le_div (pow_pos hη 2)).mpr h.le
        _ = (k0 ^ 16 / η ^ 2) * frob ((R.op (μ θ)) ^ 8) := by ring
    · exact mul_nonneg hc hG
  calc eθ (fun θ => if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0)
      ≤ eθ (fun θ => (k0 ^ 16 / η ^ 2) * frob ((R.op (μ θ)) ^ 8)) := mf_eθ_mono hk
    _ = (k0 ^ 16 / η ^ 2) * eθ (fun θ => frob ((R.op (μ θ)) ^ 8)) := mf_eθ_const_mul _ _
    _ ≤ (k0 ^ 16 / η ^ 2) * (K8 * r) :=
        mul_le_mul_of_nonneg_left (frob_pow8_frame μ hK8 hF R hR) hc
    _ = k0 ^ 16 * K8 * r / η ^ 2 := by ring

end GwExponent.Algebra

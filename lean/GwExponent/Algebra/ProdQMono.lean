-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# FACTORS Lemma 2.1 (b), (c): monotonicity and the `p`-quasi-triangle inequality (package `ProdQMono`)

(b) For `0 < p ≤ q`: `‖v‖_p ≤ ‖v‖_q` (power means increase; Jensen).
(c) For `0 < p ≤ 1`: `E|∑_r f_r|^p ≤ ∑_r E|f_r|^p`.
Also `qMass_smul`: `E|t v|^p = |t|^p E|v|^p` (used for the coefficients of a sum of products).
Source: FACTORS.md sect. 2, Lemma 2.1 (b), (c).

Proof plan.
1. `qNorm_mono`: if `Θ = ∅` both sides are `0^{1/p} = 0^{1/q} = 0` (`Real.zero_rpow`, `1/p ≠ 0`). Otherwise
   apply `Real.rpow_arith_mean_le_arith_mean_rpow` (weights `1/|Θ|`, `z_θ = |v θ|^p ≥ 0`, exponent `q/p ≥ 1`):
   `(E |v|^p)^{q/p} ≤ E |v|^q` (`← Real.rpow_mul`, `p · (q/p) = q`). Raise to `1/q`
   (`Real.rpow_le_rpow`, both sides `≥ 0`) and simplify `((·)^{q/p})^{1/q} = (·)^{1/p}`.
2. `qMass_sum_le`: pointwise `|∑ f_r|^p ≤ (∑ |f_r|)^p ≤ ∑ |f_r|^p`: `Finset.abs_sum_le_sum_abs`,
   `Real.rpow_le_rpow`, and induction on `s` with `NNReal.rpow_add_le_add_rpow` (or its real form for
   nonnegative arguments: `Real.add_rpow_le_rpow_add` / prove `(a + b)^p ≤ a^p + b^p` from concavity).
   Then average (`eθ` is linear and monotone: unfold, `Finset.sum_comm`, `div_le_div_of_nonneg_right`).
3. `qMass_smul`: `|t v|^p = |t|^p |v|^p` (`abs_mul`, `Real.mul_rpow`), pull the constant out of `eθ`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] {α : Type*}

/-- `eθ` is additive over a finite sum of functions. -/
private lemma eθ_sum_fun {α : Type*} (s : Finset α) (φ : α → Θ → ℝ) :
    eθ (fun θ => ∑ r ∈ s, φ r θ) = ∑ r ∈ s, eθ (φ r) := by
  simp only [eθ, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- `eθ` is monotone. -/
private lemma eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  gcongr with θ
  exact h θ

/-- `eθ` of a nonnegative function is nonnegative. -/
private lemma eθ_nonneg {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` is the average `∑ θ, (1 / |Θ|) * φ θ`. -/
private lemma sum_inv_card_mul (φ : Θ → ℝ) :
    ∑ θ, (1 / (Fintype.card Θ : ℝ)) * φ θ = eθ φ := by
  unfold eθ
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- `(|x|^p)^(q/p) = |x|^q` for `0 < p`. -/
private lemma rpow_abs_rpow_div {p q : ℝ} (hp : 0 < p) (x : ℝ) :
    (|x| ^ p) ^ (q / p) = |x| ^ q := by
  rw [← Real.rpow_mul (abs_nonneg _)]
  congr 1
  field_simp

theorem qNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (v : Θ → ℝ) : qNorm p v ≤ qNorm q v := by
  have hq : 0 < q := hp.trans_le hpq
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · -- empty index set: both quasi-means are `0`
    have h1 : qMass p v = 0 := by simp [qMass, eθ]
    have h2 : qMass q v = 0 := by simp [qMass, eθ]
    rw [qNorm, qNorm, h1, h2, Real.zero_rpow (one_div_ne_zero hp.ne'),
      Real.zero_rpow (one_div_ne_zero hq.ne')]
  · have hcard : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
    have hw : ∀ _θ ∈ (Finset.univ : Finset Θ), (0 : ℝ) ≤ 1 / (Fintype.card Θ : ℝ) :=
      fun _ _ => (one_div_pos.2 hcard).le
    have hw' : ∑ _θ ∈ (Finset.univ : Finset Θ), 1 / (Fintype.card Θ : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hz : ∀ θ ∈ (Finset.univ : Finset Θ), (0 : ℝ) ≤ |v θ| ^ p :=
      fun θ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hr : (1 : ℝ) ≤ q / p := (one_le_div hp).2 hpq
    -- Jensen for the convex map `x ↦ x^(q/p)` with uniform weights
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Θ => 1 / (Fintype.card Θ : ℝ)) (fun θ => |v θ| ^ p) hw hw' hz hr
    simp only [rpow_abs_rpow_div hp] at hJ
    rw [sum_inv_card_mul, sum_inv_card_mul] at hJ
    have hA0 : 0 ≤ qMass p v := eθ_nonneg fun θ => Real.rpow_nonneg (abs_nonneg _) _
    have hB0 : 0 ≤ qMass q v := eθ_nonneg fun θ => Real.rpow_nonneg (abs_nonneg _) _
    -- `A^(1/p) = (A^(q/p))^(1/q) ≤ B^(1/q)`
    unfold qNorm
    calc qMass p v ^ (1 / p) = (qMass p v ^ (q / p)) ^ (1 / q) := by
          rw [← Real.rpow_mul hA0]
          congr 1
          field_simp
      _ ≤ qMass q v ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hJ (one_div_nonneg.2 hq.le)

theorem qMass_sum_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset α) (f : α → Θ → ℝ) :
    qMass p (fun θ => ∑ r ∈ s, f r θ) ≤ ∑ r ∈ s, qMass p (f r) := by
  have hpt : ∀ θ, |∑ r ∈ s, f r θ| ^ p ≤ ∑ r ∈ s, |f r θ| ^ p := by
    intro θ
    calc |∑ r ∈ s, f r θ| ^ p ≤ (∑ r ∈ s, |f r θ|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp.le
      _ ≤ ∑ r ∈ s, |f r θ| ^ p :=
          Real.rpow_sum_le_sum_rpow s (fun r _ => abs_nonneg _) hp hp1
  calc qMass p (fun θ => ∑ r ∈ s, f r θ)
      = eθ (fun θ => |∑ r ∈ s, f r θ| ^ p) := rfl
    _ ≤ eθ (fun θ => ∑ r ∈ s, |f r θ| ^ p) := eθ_mono hpt
    _ = ∑ r ∈ s, eθ (fun θ => |f r θ| ^ p) := eθ_sum_fun s (fun r θ => |f r θ| ^ p)
    _ = ∑ r ∈ s, qMass p (f r) := rfl

theorem qMass_smul {p : ℝ} (hp : 0 ≤ p) (t : ℝ) (v : Θ → ℝ) :
    qMass p (fun θ => t * v θ) = |t| ^ p * qMass p v := by
  calc qMass p (fun θ => t * v θ) = eθ (fun θ => |t| ^ p * |v θ| ^ p) := by
        simp only [qMass]
        congr 1
        funext θ
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    _ = |t| ^ p * qMass p v := by
        simp only [qMass, eθ]
        rw [← Finset.mul_sum, mul_div_assoc]

end GwExponent.Algebra

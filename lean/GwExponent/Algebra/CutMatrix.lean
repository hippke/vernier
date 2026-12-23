-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutOrtho
import GwExponent.Algebra.CutParseval

/-!
# Single-cut transfer in matrix form (package `CutMatrix`)

Let `x θ : α → ℝ`, `z θ : β → ℝ` satisfy frame bounds on coefficients supported on `P` resp. `Q`
(constants `KA`, `KB`), and let `M` be supported on `P × Q` with a rank-`R` factorisation. Then
`E_θ |∑_{a,b} M a b x_θ(a) z_θ(b)| ≤ √(KA KB R) ‖M‖_F`.
Source: LOWER.md Lemma 3.1, proof ("SVD, Lemma 1.4 on each side, Cauchy-Schwarz, Σ s_ρ ≤ √R ‖T‖").

Proof plan.
1. Replace `u r` by `u' r a := if P a then u r a else 0` and `v` likewise with `Q`; the factorisation of `M`
   still holds because `M a b = 0` off `P × Q` (`hM`; `classical`, `by_cases`).
2. `exists_orth_factor P u'` gives `e`. Each column `M · b = ∑_r v' r b • u' r` lies in the span of `e`
   (combine the coefficient vectors). `parseval_cols` gives `M a b = ∑ₖ e k a w k b`,
   `w k b := ∑ a', e k a' M a' b`, and `∑ₖ ‖w k‖² = ‖M‖_F²`. `w k` is supported on `Q` (from `hM`).
3. Pointwise: `∑_{a,b} M a b x a z b = ∑ₖ (∑_a e k a x a)(∑_b w k b z b)` (`Finset.sum_comm`,
   `Finset.mul_sum`), so `|…| ≤ ∑ₖ |X_k θ| |Z_k θ|`.
4. Cauchy-Schwarz in `θ` (helper: `eθ (|X| |Z|) ≤ √(eθ X²) √(eθ Z²)` from
   `Finset.sum_mul_sq_le_sq_mul_sq` / `inner_mul_le_norm_mul_norm`, `eθ` is a normalised sum), then the frame
   bounds `hx (e k)`, `hz (w k)`: `E|X_k||Z_k| ≤ √(KA ‖e k‖²) √(KB ‖w k‖²) ≤ √(KA KB) ‖w k‖` (`‖e k‖² ≤ 1`).
5. Cauchy-Schwarz in `k`: `∑ₖ ‖w k‖ ≤ √R √(∑ₖ ‖w k‖²)` (`Finset.sum_mul_sq_le_sq_mul_sq` with `1`,
   `Finset.card_fin`). Combine with step 2; `Real.sqrt_mul` (`KA, KB ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {Θ : Type*} [Fintype Θ]

/-- `eθ` is nonnegative on nonnegative functions. -/
private lemma cm_eθ_nonneg {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ) : 0 ≤ eθ f :=
  div_nonneg (sum_nonneg fun θ _ => hf θ) (Nat.cast_nonneg _)

/-- `eθ` is monotone. -/
private lemma cm_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` commutes with finite sums. -/
private lemma cm_eθ_sum {κ : Type*} [Fintype κ] (f : κ → Θ → ℝ) :
    eθ (fun θ => ∑ k, f k θ) = ∑ k, eθ (f k) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy-Schwarz for `eθ`: `(eθ (f g))² ≤ eθ (f²) · eθ (g²)`. -/
private lemma cm_eθ_cs (f g : Θ → ℝ) :
    (eθ (fun θ => f θ * g θ)) ^ 2 ≤ eθ (fun θ => f θ ^ 2) * eθ (fun θ => g θ ^ 2) := by
  unfold eθ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Θ) f g
  calc ((∑ θ, f θ * g θ) / (Fintype.card Θ : ℝ)) ^ 2
      = (∑ θ, f θ * g θ) ^ 2 / (Fintype.card Θ : ℝ) ^ 2 := div_pow _ _ _
    _ ≤ ((∑ θ, f θ ^ 2) * ∑ θ, g θ ^ 2) / (Fintype.card Θ : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hCS (sq_nonneg _)
    _ = ((∑ θ, f θ ^ 2) / (Fintype.card Θ : ℝ)) * ((∑ θ, g θ ^ 2) / (Fintype.card Θ : ℝ)) := by
        rw [div_mul_div_comm, sq]

/-- If `x ≥ 0`, `y ≥ 0` and `x² ≤ y z`, then `x ≤ √y · √z`. -/
private lemma cm_le_sqrt_mul {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y * z) :
    x ≤ Real.sqrt y * Real.sqrt z := by
  rw [← Real.sqrt_mul hy]
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (y * z) := Real.sqrt_le_sqrt h

/-- One cut pair: `eθ |f g| ≤ √A · √B` when `eθ f² ≤ A` and `eθ g² ≤ B`. -/
private lemma cm_pair (f g : Θ → ℝ) {A B : ℝ}
    (hf : eθ (fun θ => f θ ^ 2) ≤ A) (hg : eθ (fun θ => g θ ^ 2) ≤ B) :
    eθ (fun θ => |f θ| * |g θ|) ≤ Real.sqrt A * Real.sqrt B := by
  have hCS := cm_eθ_cs (fun θ => |f θ|) (fun θ => |g θ|)
  simp only [sq_abs] at hCS
  have hy : 0 ≤ eθ (fun θ => f θ ^ 2) := cm_eθ_nonneg fun θ => sq_nonneg _
  have hz : 0 ≤ eθ (fun θ => g θ ^ 2) := cm_eθ_nonneg fun θ => sq_nonneg _
  have hx : 0 ≤ eθ (fun θ => |f θ| * |g θ|) :=
    cm_eθ_nonneg fun θ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (cm_le_sqrt_mul hx hy hCS).trans
    (mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

theorem matrix_transfer {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) (Q : β → Prop)
    (x : Θ → α → ℝ) (z : Θ → β → ℝ) {KA KB : ℝ} (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (hx : ∀ c : α → ℝ, (∀ a, ¬ P a → c a = 0) →
      eθ (fun θ => (∑ a, c a * x θ a) ^ 2) ≤ KA * ∑ a, c a ^ 2)
    (hz : ∀ c : β → ℝ, (∀ b, ¬ Q b → c b = 0) →
      eθ (fun θ => (∑ b, c b * z θ b) ^ 2) ≤ KB * ∑ b, c b ^ 2)
    (M : α → β → ℝ) (hM : ∀ a b, M a b ≠ 0 → P a ∧ Q b) {R : ℕ} (u : Fin R → α → ℝ)
    (v : Fin R → β → ℝ) (huv : ∀ a b, M a b = ∑ r, u r a * v r b) :
    eθ (fun θ => |∑ a, ∑ b, M a b * x θ a * z θ b|) ≤
      Real.sqrt (KA * KB * R) * Real.sqrt (∑ a, ∑ b, M a b ^ 2) := by
  classical
  -- Step 1: truncate the factors to `P` resp. `Q`
  obtain ⟨u', hu'⟩ : ∃ u' : Fin R → α → ℝ, ∀ r a, u' r a = if P a then u r a else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Fin R → β → ℝ, ∀ r b, v' r b = if Q b then v r b else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hu_supp : ∀ r a, ¬ P a → u' r a = 0 := fun r a ha => by rw [hu', if_neg ha]
  have hv_supp : ∀ r b, ¬ Q b → v' r b = 0 := fun r b hb => by rw [hv', if_neg hb]
  have hM0 : ∀ a b, ¬ (P a ∧ Q b) → M a b = 0 := fun a b h =>
    by_contra fun hne => h (hM a b hne)
  have huv' : ∀ a b, M a b = ∑ r, u' r a * v' r b := by
    intro a b
    by_cases ha : P a <;> by_cases hb : Q b
    · simp only [hu', hv', if_pos ha, if_pos hb]
      exact huv a b
    · rw [hM0 a b (fun h => hb h.2)]
      exact (Finset.sum_eq_zero fun r _ => by rw [hv_supp r b hb, mul_zero]).symm
    · rw [hM0 a b (fun h => ha h.1)]
      exact (Finset.sum_eq_zero fun r _ => by rw [hu_supp r a ha, zero_mul]).symm
    · rw [hM0 a b (fun h => ha h.1)]
      exact (Finset.sum_eq_zero fun r _ => by rw [hu_supp r a ha, zero_mul]).symm
  -- Step 2: orthonormal-or-zero basis `e` of the span of the left factors
  obtain ⟨e, horth, hnorm, hesupp, hespan⟩ := exists_orth_factor P u' hu_supp
  choose cfr hcfr using hespan
  have hcol : ∀ b, ∃ cf : Fin R → ℝ, ∀ a, M a b = ∑ k, cf k * e k a := by
    intro b
    refine ⟨fun k => ∑ r, v' r b * cfr r k, fun a => ?_⟩
    rw [huv' a b]
    simp_rw [hcfr, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨hrep, hpars⟩ := parseval_cols e horth hnorm M hcol
  -- coefficients `w k b = ⟪e k, M · b⟫`
  obtain ⟨w, hw⟩ : ∃ w : Fin R → β → ℝ, ∀ k b, w k b = ∑ a', e k a' * M a' b :=
    ⟨_, fun _ _ => rfl⟩
  have hrep' : ∀ a b, M a b = ∑ k, e k a * w k b := by
    intro a b
    simp only [hw]
    exact hrep a b
  have hpars' : ∑ k, ∑ b, w k b ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
    rw [← hpars]
    simp only [hw]
  have hw_supp : ∀ k b, ¬ Q b → w k b = 0 := fun k b hb => by
    rw [hw]
    exact Finset.sum_eq_zero fun a _ => by rw [hM0 a b (fun h => hb h.2), mul_zero]
  -- Step 3: pointwise factorisation `∑ M x z = ∑ₖ X_k Z_k`
  have hpt : ∀ θ, ∑ a, ∑ b, M a b * x θ a * z θ b
      = ∑ k, (∑ a, e k a * x θ a) * (∑ b, w k b * z θ b) := by
    intro θ
    calc ∑ a, ∑ b, M a b * x θ a * z θ b
        = ∑ a, ∑ b, ∑ k, e k a * x θ a * (w k b * z θ b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hrep' a b, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ a, ∑ k, ∑ b, e k a * x θ a * (w k b * z θ b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, e k a * x θ a * (w k b * z θ b) := Finset.sum_comm
      _ = ∑ k, (∑ a, e k a * x θ a) * (∑ b, w k b * z θ b) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hbound : ∀ θ, |∑ a, ∑ b, M a b * x θ a * z θ b|
      ≤ ∑ k, |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b| := by
    intro θ
    rw [hpt θ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => abs_mul _ _
  have hE1 : eθ (fun θ => |∑ a, ∑ b, M a b * x θ a * z θ b|)
      ≤ ∑ k, eθ (fun θ => |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|) := by
    calc eθ (fun θ => |∑ a, ∑ b, M a b * x θ a * z θ b|)
        ≤ eθ (fun θ => ∑ k, |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|) :=
          cm_eθ_mono hbound
      _ = ∑ k, eθ (fun θ => |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|) :=
          cm_eθ_sum (fun k θ => |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|)
  -- Step 4: per-cut bound by Cauchy-Schwarz in θ and the frame bounds
  have hk : ∀ k, eθ (fun θ => |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|)
      ≤ Real.sqrt KA * (Real.sqrt KB * Real.sqrt (∑ b, w k b ^ 2)) := by
    intro k
    have hs : ∑ a, e k a ^ 2 ≤ 1 := by
      rcases hnorm k with h | h
      · exact h.le
      · simp [h]
    have hX : eθ (fun θ => (∑ a, e k a * x θ a) ^ 2) ≤ KA :=
      (hx (e k) (hesupp k)).trans (mul_le_of_le_one_right hKA hs)
    have hZ := hz (w k) (hw_supp k)
    have hB : 0 ≤ KB * ∑ b, w k b ^ 2 := mul_nonneg hKB (sum_nonneg fun b _ => sq_nonneg _)
    have hpair := cm_pair (fun θ => ∑ a, e k a * x θ a) (fun θ => ∑ b, w k b * z θ b)
      hX hZ
    rw [Real.sqrt_mul hKB] at hpair
    exact hpair
  have hE2 : eθ (fun θ => |∑ a, ∑ b, M a b * x θ a * z θ b|)
      ≤ Real.sqrt KA * (Real.sqrt KB * ∑ k, Real.sqrt (∑ b, w k b ^ 2)) := by
    calc _ ≤ ∑ k, eθ (fun θ => |∑ a, e k a * x θ a| * |∑ b, w k b * z θ b|) := hE1
      _ ≤ ∑ k, Real.sqrt KA * (Real.sqrt KB * Real.sqrt (∑ b, w k b ^ 2)) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp only [Finset.mul_sum]
  -- Step 5: Cauchy-Schwarz over the cuts
  have hsq : ∑ k, Real.sqrt (∑ b, w k b ^ 2) ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
    rw [← hpars']
    exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (sum_nonneg fun b _ => sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin R)) (fun _ => (1 : ℝ))
    (fun k => Real.sqrt (∑ b, w k b ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS
  rw [hsq] at hCS
  have hρ : ∑ k, Real.sqrt (∑ b, w k b ^ 2) ≤ Real.sqrt (R : ℝ) * Real.sqrt (∑ a, ∑ b, M a b ^ 2) :=
    cm_le_sqrt_mul (sum_nonneg fun k _ => Real.sqrt_nonneg _) (Nat.cast_nonneg R) hCS
  -- Step 6: assemble
  have hfin : Real.sqrt KA * (Real.sqrt KB * ∑ k, Real.sqrt (∑ b, w k b ^ 2))
      ≤ Real.sqrt (KA * KB * R) * Real.sqrt (∑ a, ∑ b, M a b ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hKA hKB), Real.sqrt_mul hKA]
    have h1 := mul_le_mul_of_nonneg_left hρ (Real.sqrt_nonneg KB)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg KA)
    calc _ ≤ Real.sqrt KA * (Real.sqrt KB * (Real.sqrt (R : ℝ) * Real.sqrt (∑ a, ∑ b, M a b ^ 2))) :=
          h2
      _ = Real.sqrt KA * Real.sqrt KB * Real.sqrt (R : ℝ) * Real.sqrt (∑ a, ∑ b, M a b ^ 2) := by
          ring
  exact hE2.trans hfin

end GwExponent.Algebra

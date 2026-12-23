-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkSigma
import GwExponent.Algebra.SpkFrob

/-!
# Effective dimension and Lemma 0 (a) (package `SpkDeff`)

* `hsSq A ≤ |c| s` and `hsSq A ≤ |r| s` under `RowColBound A s`; hence `d_eff ≤ min(d₁, d₂)` when `σ² > 0`;
* Lemma 0 (a): `‖M(w)‖² ≤ σ² |w|²` for every `w ∈ ℂ^L`.

Source: SPIKE.md sect. 1 ("d_eff ≤ min(d1, d2), because ∑ ‖A_l‖_F² = tr ∑ A Aᴴ ≤ d1 σ²"; Lemma 0 (a)).

Proof plan.
1. `hsSq_le_card_mul`: column bound: `cfrob (A l) = ∑_b cnsq (A l *ᵥ e_b)` (`cfrob_eq_sum_col`), swap sums,
   `h.2 (Pi.single b 1)`, `cnsq (Pi.single b 1) = 1`, `Finset.sum_const`, `Finset.card_univ`. Row bound: same with
   `cfrob (A l) = cfrob (A l)ᴴ` (`cfrob_conjTranspose`) and `h.1`.
2. `deff_le_card`: `deff = hsSq / σ²`, `div_le_iff₀ hσ`, step 1 with `rowColBound_sigmaSq`, `le_min`.
3. `specNorm_liftM_le`: `specNorm_le_of` would need a square root; instead use `exists_specNorm_attained`:
   `y` with `cnsq y ≤ 1`, `‖M(w)‖² ≤ cnsq (M(w) *ᵥ y)`. Coordinatewise `(M(w) *ᵥ y) a = ∑_l w_l (A_l *ᵥ y) a`
   (`liftM`, `Matrix.sum_mulVec`, `Matrix.smul_mulVec_assoc`, `Finset.sum_apply`); Cauchy-Schwarz per coordinate
   (`norm_sum_le`, `norm_mul`, `Finset.sum_mul_sq_le_sq_mul_sq`): `|(M y)_a|² ≤ cnsq w · ∑_l |(A_l y)_a|²`;
   sum over `a`, swap: `cnsq (M y) ≤ cnsq w · ∑_l cnsq (A_l y) ≤ cnsq w · σ² · cnsq y ≤ σ² cnsq w`
   (`rowColBound_sigmaSq`, `sigmaSq_nonneg`, `cnsq_nonneg`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- Column sum of Frobenius norms: `∑_l ‖B_l‖_F² ≤ |n| s` when `∑_l |B_l y|² ≤ s |y|²` for all `y`.
Expand each `cfrob` over the standard basis vectors `e_b` (`cfrob_eq_sum_col`), swap the sums, and use
`|e_b|² = 1`. -/
private theorem sum_cfrob_le_card {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (B : ι → Matrix m n ℂ) {s : ℝ} (h : ∀ y : n → ℂ, ∑ l, cnsq (B l *ᵥ y) ≤ s * cnsq y) :
    ∑ l, cfrob (B l) ≤ (Fintype.card n : ℝ) * s := by
  have hone : ∀ b : n, cnsq (Pi.single b 1 : n → ℂ) = 1 := fun b => by
    unfold cnsq
    simp [Pi.single_apply, apply_ite]
  calc ∑ l, cfrob (B l) = ∑ l, ∑ b, cnsq (B l *ᵥ Pi.single b 1) :=
        Finset.sum_congr rfl fun l _ => cfrob_eq_sum_col (B l)
    _ = ∑ b, ∑ l, cnsq (B l *ᵥ Pi.single b 1) := Finset.sum_comm
    _ ≤ ∑ b : n, s * cnsq (Pi.single b 1 : n → ℂ) := Finset.sum_le_sum fun b _ => h _
    _ = (Fintype.card n : ℝ) * s := by simp [hone, Finset.sum_const, Finset.card_univ, mul_comm]

theorem hsSq_le_card_mul (A : L → Matrix r c ℂ) {s : ℝ} (h : RowColBound A s) :
    hsSq A ≤ (Fintype.card c : ℝ) * s ∧ hsSq A ≤ (Fintype.card r : ℝ) * s := by
  constructor
  · exact sum_cfrob_le_card A h.2
  · have := sum_cfrob_le_card (fun l => (A l)ᴴ) h.1
    unfold hsSq
    simpa [cfrob_conjTranspose] using this

theorem deff_le_card (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) :
    deff A ≤ min (Fintype.card r : ℝ) (Fintype.card c : ℝ) := by
  unfold deff
  rw [div_le_iff₀ hσ, min_mul_of_nonneg _ _ hσ.le]
  obtain ⟨hc, hr⟩ := hsSq_le_card_mul A (rowColBound_sigmaSq A)
  exact le_min hr hc

theorem specNorm_liftM_le (A : L → Matrix r c ℂ) (w : L → ℂ) :
    specNorm (liftM A w) ^ 2 ≤ sigmaSq A * cnsq w := by
  obtain ⟨y, hy1, hy2⟩ := exists_specNorm_attained (liftM A w)
  -- coordinatewise Cauchy-Schwarz for `(liftM A w *ᵥ y) a = ∑_l w_l (A_l y)_a`
  have hexp : ∀ a : r, (liftM A w *ᵥ y) a = ∑ l, w l * (A l *ᵥ y) a := by
    intro a
    simp [liftM, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply]
  have hcoord : ∀ a : r, ‖(liftM A w *ᵥ y) a‖ ^ 2 ≤ cnsq w * ∑ l, ‖(A l *ᵥ y) a‖ ^ 2 := by
    intro a
    rw [hexp a]
    have h1 : ‖∑ l, w l * (A l *ᵥ y) a‖ ≤ ∑ l, ‖w l‖ * ‖(A l *ᵥ y) a‖ :=
      (norm_sum_le _ _).trans (le_of_eq (by simp))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset L) (fun l => ‖w l‖)
      (fun l => ‖(A l *ᵥ y) a‖)
    calc ‖∑ l, w l * (A l *ᵥ y) a‖ ^ 2 ≤ (∑ l, ‖w l‖ * ‖(A l *ᵥ y) a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ l, ‖w l‖ ^ 2) * ∑ l, ‖(A l *ᵥ y) a‖ ^ 2 := h2
      _ = cnsq w * ∑ l, ‖(A l *ᵥ y) a‖ ^ 2 := rfl
  -- sum over the coordinates, then swap the sums
  have hsumA : cnsq (liftM A w *ᵥ y) ≤ cnsq w * ∑ l, cnsq (A l *ᵥ y) := by
    calc cnsq (liftM A w *ᵥ y) = ∑ a, ‖(liftM A w *ᵥ y) a‖ ^ 2 := rfl
      _ ≤ ∑ a, cnsq w * ∑ l, ‖(A l *ᵥ y) a‖ ^ 2 := Finset.sum_le_sum fun a _ => hcoord a
      _ = cnsq w * ∑ l, cnsq (A l *ᵥ y) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
  calc specNorm (liftM A w) ^ 2 ≤ cnsq (liftM A w *ᵥ y) := hy2
    _ ≤ cnsq w * ∑ l, cnsq (A l *ᵥ y) := hsumA
    _ ≤ cnsq w * (sigmaSq A * cnsq y) :=
        mul_le_mul_of_nonneg_left ((rowColBound_sigmaSq A).2 y) (cnsq_nonneg w)
    _ ≤ cnsq w * (sigmaSq A * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy1 (sigmaSq_nonneg A)) (cnsq_nonneg w)
    _ = sigmaSq A * cnsq w := by ring

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumVar
import GwExponent.Algebra.DsumCS
import GwExponent.Algebra.WchBound

/-!
# A sum over disjoint segments cannot combine the segments' signal coherently (package `DsumWindow`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC). Direct-sum lemma part (c).

Statements (pairwise disjoint `A q`, `f q` depending only on `A q`, any labels `Θ`, any real means `μ`, every label `θ`):
* `dsum_shift_sq_rho`: if `shift(f_q)² ≤ ρ_q² Var₀ f_q` for every `q` (at this `θ`), then
  `shift(∑ f_q)² ≤ (∑_q ρ_q²) Var₀(∑ f_q)`.
* `dsum_window_chi2`: `shift(∑ f_q)² ≤ (∑_q (∏_{i ∈ A q}(1 + μ_θ(i)²) - 1)) Var₀(∑ f_q)` (no further hypothesis).
* `dsum_window_chi2_y`: the same at an arbitrary real vector `y` in place of `μ θ` (as `mlExt` difference).

Proof plan.
1. `dsum_shift_sq_rho`: `rw [dsum_shift, dsum_nullVar hA hf]`; `exact dsum_cs_rho (fun q => nullVar_nonneg _) hρ`.
2. `dsum_window_chi2`: `rw [dsum_shift, dsum_nullVar hA hf]; unfold dsumChi2`;
   `exact dsum_cs_weights (fun q => sub_nonneg.mpr (dsum_one_le_prod _ _)) (fun q => nullVar_nonneg _)
     (fun q => wch_window_chi2_shift μ (hf q) θ)`.
3. `dsum_window_chi2_y`: `dsum_window_chi2 (Θ := Unit) (fun _ => y) hA hf ()` (`shift` unfolds to the `mlExt` difference;
   `exact` should close it definitionally, as in `wch_window_chi2`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- Direct-sum lemma (c), general form: per-segment ratio bounds combine by Cauchy-Schwarz. -/
theorem dsum_shift_sq_rho (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) (θ : Θ) {ρ : κ → ℝ}
    (hρ : ∀ q, shift μ (f q) θ ^ 2 ≤ ρ q ^ 2 * nullVar (f q)) :
    shift μ (dsumF f) θ ^ 2 ≤ (∑ q, ρ q ^ 2) * nullVar (dsumF f) := by
  rw [dsum_shift, dsum_nullVar hA hf]
  exact dsum_cs_rho (fun q => nullVar_nonneg _) hρ

/-- Direct-sum lemma (c) with the window chi-square bound per segment: linear in the number of segments. -/
theorem dsum_window_chi2 (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) (θ : Θ) :
    shift μ (dsumF f) θ ^ 2 ≤ dsumChi2 A (μ θ) * nullVar (dsumF f) := by
  rw [dsum_shift, dsum_nullVar hA hf]
  unfold dsumChi2
  exact dsum_cs_weights (fun q => sub_nonneg.mpr (dsum_one_le_prod _ _)) (fun q => nullVar_nonneg _)
    (fun q => wch_window_chi2_shift μ (hf q) θ)

/-- Pointwise form at an arbitrary real vector `y`. -/
theorem dsum_window_chi2_y (y : ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) :
    (mlExt (dsumF f) y - mlExt (dsumF f) 0) ^ 2 ≤ dsumChi2 A y * nullVar (dsumF f) := by
  exact dsum_window_chi2 (Θ := Unit) (fun _ => y) hA hf ()

end GwExponent.Algebra

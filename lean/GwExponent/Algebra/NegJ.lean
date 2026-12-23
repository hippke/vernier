-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.ValWalshOrth
import GwExponent.Algebra.RspMain
import GwExponent.Algebra.CutDefs

/-!
# Part `Neg`, package 9: Prop J, response is not compositional

Source: `RESPFORM.md` sect. 2.2, Prop J. `S` nonempty, disjoint from `B`, `D` depends only on `x_B`;
`J₁ := χ_S`, `J₂ := χ_S D`. Then `shift J₁ = ∏_{l∈S} μ_θ(l)`, `shift J₂ = (∏_{l∈S} μ_θ(l)) · E_θ D`, and `J₁ J₂ = D` (since `χ_S² = 1`).
With `|μ_θ(l)| ≤ a` both responses are `≤ a^|S|` (times `|E_θ D|`), while the product is `D` itself (e.g. a spread detector).
[num] brute force, n = 4, S = {0,1}, B = {2,3}: identities hold to 1e-16.

Plan.
* `neg_mlExt_chi`: `mlExt_eq_walsh` (Walsh.lean) and `walsh_chi` (ValWalshOrth.lean): `∑ T, (if T = S then 1 else 0) * ∏_{i∈T} y i`,
  `Finset.sum_ite_eq'`. (Alternative: `mlExt_prod_of_depOn` (ProdKProd) with `mlExt_sgn` (DetCCMean).)
* `neg_chi_depOn`: `intro x x' h; unfold chi; exact Finset.prod_congr rfl (fun i hi => by rw [h i hi])`.
* `neg_chi_sq`: `chi S x * chi S x = ∏ (sgn (x i))^2`-style: `← Finset.prod_mul_distrib`, each `sgn b * sgn b = 1` (`cases b <;> simp [sgn]`).
* `neg_J`: (a) `shift` unfolds to `mlExt (chi S) (μ θ) - mlExt (chi S) 0`; `neg_mlExt_chi` twice; `∏_{S} 0 = 0` since `S.Nonempty`
  (`Finset.prod_eq_zero` with a member). (b) `classical` first (`rsp_main_prod_shift` carries an unused `[DecidableEq Θ]`), then `rsp_main_prod_shift hSB (neg_chi_depOn S) hD μ θ`, then `mlExt (chi S) 0 = 0` and
  `shift μ D θ + mlExt D 0 = mlExt D (μ θ)` (unfold `shift`), `ring`. (c) `neg_chi_sq`, `mul_assoc`. (d) `Finset.abs_prod` and
  `Finset.prod_le_pow_card`-type lemma (`Finset.prod_le_prod` with `abs_nonneg`, then `Finset.prod_const`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]

/-- The multilinear extension of a character `χ_S` is the product `∏_{i∈S} yᵢ`: by `mlExt_eq_walsh`
the Walsh coefficients of `χ_S` are the unit vectors `walsh_chi`, so only the term `T = S` survives. -/
theorem neg_mlExt_chi (S : Finset ι) (y : ι → ℝ) : mlExt (chi S) y = ∏ i ∈ S, y i := by
  rw [mlExt_eq_walsh]
  simp [walsh_chi]

/-- The character `χ_S` depends only on the coordinates in `S`. -/
theorem neg_chi_depOn (S : Finset ι) : DepOn S (chi S) := by
  intro x x' h
  unfold chi
  exact Finset.prod_congr rfl (fun i hi => by rw [h i hi])

/-- `χ_S² = 1`, since every sign `sgn b` squares to `1`. -/
theorem neg_chi_sq (S : Finset ι) (x : ι → Bool) : chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun i _ => ?_)
  cases hb : x i <;> simp [sgn]

/-- Prop J. -/
theorem neg_J {S B : Finset ι} (hSB : Disjoint S B) (hS : S.Nonempty) {D : (ι → Bool) → ℝ} (hD : DepOn B D)
    (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (chi S) θ = ∏ i ∈ S, μ θ i ∧
    shift μ (fun x => chi S x * D x) θ = (∏ i ∈ S, μ θ i) * mlExt D (μ θ) ∧
    (∀ x, chi S x * (chi S x * D x) = D x) ∧
    (∀ a : ℝ, (∀ i, |μ θ i| ≤ a) → |∏ i ∈ S, μ θ i| ≤ a ^ S.card) := by
  classical
  -- `χ_S` vanishes at `0` on `S ≠ ∅`, so `E₀ χ_S = 0`.
  obtain ⟨j, hj⟩ := hS
  have h0 : mlExt (chi S) 0 = 0 := by
    rw [neg_mlExt_chi]
    exact Finset.prod_eq_zero hj rfl
  have hshift : shift μ (chi S) θ = ∏ i ∈ S, μ θ i := by
    unfold shift
    rw [neg_mlExt_chi, h0, sub_zero]
  refine ⟨hshift, ?_, ?_, ?_⟩
  · rw [rsp_main_prod_shift hSB (neg_chi_depOn S) hD μ θ, h0, hshift]
    unfold shift
    ring
  · intro x
    rw [← mul_assoc, neg_chi_sq, one_mul]
  · intro a ha
    rw [Finset.abs_prod]
    calc ∏ i ∈ S, |μ θ i| ≤ ∏ i ∈ S, a :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ha i)
      _ = a ^ S.card := Finset.prod_const a

end GwExponent.Algebra

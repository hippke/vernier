-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQUnaryVar

/-!
# k-sample queries: product structure (package `SQKProd`)

Source: SQ.md sect. 2.2, proof of Corollary 2.3 (setting): `D_θ^k` has density `∏_i (1 + g_θ(z_i))` w.r.t. the
uniform `D₀^k`, `E_{D₀} g = 0`, `‖g_θ‖²_{D₀} = n^-1 ∑_l (μ₁² + μ₂² + μ₁² μ₂²)`.

Statements (`Z = L × (Fin 2 → Bool)`).
* `eθ_prod_coord`: `eθ (w ↦ ∏_i f_i(w_i)) = ∏_i eθ f_i` on `Fin k → Z` (any finite `Z`, also empty).
* `eθ_gDen`: `eθ_Z gDen μ₀ = 0`.
* `eθ_gDen_sq`: `eθ_Z gDen² = (∑_i μ₀ i² + ∑_l (μ₀(l,0) μ₀(l,1))²) / n`.
* `one_add_gDen_nonneg`: `|μ₀| ≤ 1 → 0 ≤ 1 + gDen μ₀ z`.
* `eθ_split`: for `i : Fin k`, `eθ (w ↦ F w · u (w i)) = eθ_Z (z ↦ u z · eθ (r ↦ F ((funSplitAt i Z).symm (z, r))))`.
* `kMean_zero`: `kMean 0 k φ = eθ φ`.
* `kMean_mem`: `|μ₀| ≤ 1`, `φ ∈ [0,1]`, `L` non-empty: `kMean μ₀ k φ ∈ [0,1]`.

Proof plan.
* `eθ_prod_coord`: `Fintype.prod_sum` (Mathlib, `Algebra/BigOperators/Ring/Finset.lean`: `∏ i, ∑ j, f i j =
  ∑ x : ∀ i, κ i, ∏ i, f i (x i)`), `Fintype.card_fun`/`Fintype.card_pi`, `Finset.prod_div_distrib`, `Finset.prod_const`.
* `eθ_gDen`, `eθ_gDen_sq`: `Fintype.sum_prod_type`; for fixed `l` the four sign patterns
  (`Fintype.sum_pow`-free: `Fintype.sum_fun_fin_two`-style: `(Fin 2 → Bool) ≃ Bool × Bool` via `finTwoArrowEquiv`, then
  `Fintype.sum_prod_type`, `Fintype.sum_bool`); `gDen = y₀ s₀ + y₁ s₁ + y₀ y₁ s₀ s₁` (`sgn² = 1`), `ring_nf`;
  `card Z = 4 n` (`Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_bool`). Empty `L`: both sides `0`.
* `one_add_gDen_nonneg`: `1 + gDen = ∏_b (1 + μ₀ sgn)`, each factor `≥ 0` (`abs_le`, `sgn = ±1`), `Finset.prod_nonneg`.
* `eθ_split`: `(Equiv.funSplitAt i Z).symm.sum_comp` turns `∑_w` into `∑_{(z,r)}` (`Fintype.sum_prod_type`); note
  `((funSplitAt i Z).symm (z, r)) i = z` (`simp [Equiv.funSplitAt, Equiv.piSplitAt]`); cardinalities
  `card (Fin k → Z) = card Z · card ({j // j ≠ i} → Z)` (`Fintype.card_congr (Equiv.funSplitAt i Z)`, `Fintype.card_prod`);
  `field_simp`. Empty `Z`: both sides `0`.
* `kMean_zero`: `gDen_zero`, `simp [kMean]`.
* `kMean_mem`: density `∏_i (1 + gDen (w i)) ≥ 0`, its `eθ` is `∏_i eθ_Z (1 + gDen) = 1` (`eθ_prod_coord`, `eθ_gDen`,
  `eθ_Z 1 = 1` for non-empty `Z`, `eθ` additive); then `0 ≤ eθ(φ · dens) ≤ eθ dens = 1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L]

/-- A sum over sign vectors `s : Fin 2 → Bool` of a function of `(s 0, s 1)` is the four-term sum. -/
private lemma sum_fin2_bool (G : Bool → Bool → ℝ) :
    ∑ s : Fin 2 → Bool, G (s 0) (s 1) = G true true + G true false + G false true + G false false := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) (fun s : Fin 2 → Bool => G (s 0) (s 1))
    (fun p : Bool × Bool => G p.1 p.2) (fun s => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- On a fibre `{l} × (Fin 2 → Bool)`, `gDen` is the product of the two sign factors minus one. -/
private lemma gDen_fiber (μ0 : L × Fin 2 → ℝ) (l : L) (s : Fin 2 → Bool) :
    gDen μ0 (l, s) = (1 + μ0 (l, 0) * sgn (s 0)) * (1 + μ0 (l, 1) * sgn (s 1)) - 1 := by
  simp [gDen, Fin.prod_univ_two]

theorem eθ_prod_coord {Z : Type*} [Fintype Z] {k : ℕ} (f : Fin k → Z → ℝ) :
    eθ (fun w : Fin k → Z => ∏ i, f i (w i)) = ∏ i, eθ (f i) := by
  simp only [eθ]
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Finset.prod_const, Finset.card_univ]
  simp

theorem eθ_gDen (μ0 : L × Fin 2 → ℝ) : eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z) = 0 := by
  simp only [eθ]
  rw [Fintype.sum_prod_type]
  have h : ∀ l : L, ∑ s : Fin 2 → Bool, gDen μ0 (l, s) = 0 := by
    intro l
    simp only [gDen_fiber]
    rw [sum_fin2_bool (fun a b => (1 + μ0 (l, 0) * sgn a) * (1 + μ0 (l, 1) * sgn b) - 1)]
    norm_num [sgn]
    ring
  simp only [h, Finset.sum_const_zero, zero_div]

theorem eθ_gDen_sq (μ0 : L × Fin 2 → ℝ) :
    eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) =
      (∑ i, μ0 i ^ 2 + ∑ l, (μ0 (l, 0) * μ0 (l, 1)) ^ 2) / Fintype.card L := by
  have hZ : (Fintype.card (L × (Fin 2 → Bool)) : ℝ) = 4 * Fintype.card L := by
    simp [Fintype.card_prod]
    ring
  have hfib : ∀ l : L, ∑ s : Fin 2 → Bool, gDen μ0 (l, s) ^ 2 =
      4 * (μ0 (l, 0) ^ 2 + μ0 (l, 1) ^ 2 + (μ0 (l, 0) * μ0 (l, 1)) ^ 2) := by
    intro l
    simp only [gDen_fiber]
    rw [sum_fin2_bool (fun a b => ((1 + μ0 (l, 0) * sgn a) * (1 + μ0 (l, 1) * sgn b) - 1) ^ 2)]
    norm_num [sgn]
    ring
  have hnum : ∑ z : L × (Fin 2 → Bool), gDen μ0 z ^ 2 =
      4 * ((∑ i, μ0 i ^ 2) + ∑ l, (μ0 (l, 0) * μ0 (l, 1)) ^ 2) := by
    simp only [Fintype.sum_prod_type, hfib, Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [eθ]
  rw [hnum, hZ, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

theorem one_add_gDen_nonneg (μ0 : L × Fin 2 → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) (z : L × (Fin 2 → Bool)) :
    0 ≤ 1 + gDen μ0 z := by
  have h : 1 + gDen μ0 z = ∏ b, (1 + μ0 (z.1, b) * sgn (z.2 b)) := by
    unfold gDen
    ring
  rw [h]
  apply Finset.prod_nonneg
  intro b _
  have hb := abs_le.mp (hμ (z.1, b))
  cases hs : z.2 b <;> simp [sgn, hs] <;> linarith [hb.1, hb.2]

theorem eθ_split {Z : Type*} [Fintype Z] {k : ℕ} (i : Fin k) (F : (Fin k → Z) → ℝ) (u : Z → ℝ) :
    eθ (fun w => F w * u (w i)) =
      eθ (fun z => u z * eθ (fun r : {j // j ≠ i} → Z => F ((Equiv.funSplitAt i Z).symm (z, r)))) := by
  simp only [eθ]
  have hcard : (Fintype.card (Fin k → Z) : ℝ) =
      (Fintype.card Z : ℝ) * (Fintype.card ({j // j ≠ i} → Z) : ℝ) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i Z), Fintype.card_prod]
    push_cast
    ring
  have hi : ∀ (z : Z) (r : {j // j ≠ i} → Z), (Equiv.funSplitAt i Z).symm (z, r) i = z := by
    intro z r
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hsum : ∑ w : Fin k → Z, F w * u (w i) = ∑ z, u z * ∑ r, F ((Equiv.funSplitAt i Z).symm (z, r)) := by
    rw [← Equiv.sum_comp (Equiv.funSplitAt i Z).symm (fun w => F w * u (w i)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hi z r]
    ring
  have hrhs : ∑ z, u z * ((∑ r, F ((Equiv.funSplitAt i Z).symm (z, r))) / (Fintype.card ({j // j ≠ i} → Z) : ℝ))
      = (∑ z, u z * ∑ r, F ((Equiv.funSplitAt i Z).symm (z, r))) / (Fintype.card ({j // j ≠ i} → Z) : ℝ) := by
    simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [hsum, hcard, hrhs]
  ring

theorem kMean_zero {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) : kMean 0 k φ = eθ φ := by
  simp [kMean, gDen_zero]

theorem kMean_mem [Nonempty L] (μ0 : L × Fin 2 → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) {k : ℕ}
    (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) (hφ : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1) :
    0 ≤ kMean μ0 k φ ∧ kMean μ0 k φ ≤ 1 := by
  have hcard : (Fintype.card (L × (Fin 2 → Bool)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdens_nn : ∀ w : Fin k → L × (Fin 2 → Bool), 0 ≤ ∏ i, (1 + gDen μ0 (w i)) := fun w =>
    Finset.prod_nonneg fun i _ => by
      have := one_add_gDen_nonneg μ0 hμ (w i)
      linarith
  have h1 : eθ (fun z : L × (Fin 2 → Bool) => 1 + gDen μ0 z) = 1 := by
    have hg := eθ_gDen μ0
    simp only [eθ] at hg ⊢
    rw [Finset.sum_add_distrib, add_div, hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hcard, add_zero]
  have hprod : eθ (fun w : Fin k → L × (Fin 2 → Bool) => ∏ i, (1 + gDen μ0 (w i))) = 1 := by
    rw [eθ_prod_coord (k := k) (fun _ z => 1 + gDen μ0 z)]
    simp [h1]
  unfold kMean
  simp only [eθ] at hprod ⊢
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hφ w).1 (hdens_nn w)) (Nat.cast_nonneg _)
  · have hle : ∑ w : Fin k → L × (Fin 2 → Bool), φ w * ∏ i, (1 + gDen μ0 (w i)) ≤ ∑ w : Fin k → L × (Fin 2 → Bool), ∏ i, (1 + gDen μ0 (w i)) :=
      Finset.sum_le_sum fun w _ => mul_le_of_le_one_left (hdens_nn w) (hφ w).2
    calc (∑ w : Fin k → L × (Fin 2 → Bool), φ w * ∏ i, (1 + gDen μ0 (w i))) / (Fintype.card (Fin k → L × (Fin 2 → Bool)) : ℝ)
        ≤ (∑ w : Fin k → L × (Fin 2 → Bool), ∏ i, (1 + gDen μ0 (w i))) / (Fintype.card (Fin k → L × (Fin 2 → Bool)) : ℝ) :=
          div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = 1 := hprod

end GwExponent.Algebra

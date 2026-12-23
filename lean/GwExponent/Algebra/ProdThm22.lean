-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdCentredProd
import GwExponent.Algebra.ProdQHolder
import GwExponent.Algebra.ProdSpreadQ

/-!
# FACTORS Thm 2.2 (ii): L1-advantages of the factors of a spread product multiply (package `ProdThm22`)

`T = ∏_{t ∈ s} (q_t - E₀ q_t)`, `k = |s| ≥ 1`, `q_t` depending only on pairwise disjoint blocks, `σ_t > 0`.
If `T` is `(c, K)`-spread with `c > 0`, then
  `Δ_T / (K^{k-1} σ_T) ≤ ∏_t γ₁(q_t)`  and  `c / K^{k-1} ≤ ∏_t γ₁(q_t)`.
Extra hypothesis `c > 0` (not in the notes): with `c ≤ 0` and `K < 0` (allowed by `IsSpread` when the response
vanishes identically, e.g. `c = K = -1`, `k = 2`) the right side `c / K^{k-1} = 1` exceeds `∏ γ₁ = 0`.
`σ_t > 0` is the notes' hypothesis (it makes `σ_T > 0`).
Source: FACTORS.md sect. 2, Thm 2.2 (ii). Checked numerically (`prod_numerics/test_prod.py`, k ≤ 4).

Proof plan.
1. `σ_T = ∏_t σ_t > 0` (`prod_centre_nullVar`, `Real.sqrt` of a product of positives: `Finset.prod_pos`,
   `√(∏ a) = ∏ √a` by induction or `Real.sqrt_prod`-style lemma; `Real.sqrt_pos`).
2. `gap_le_qNorm` with `k = s.card` (`Finset.card_pos.mpr hs`): `Δ_T ≤ K^{k-1} ‖u_T‖_{1/k}`;
   `u_T = ∏_t u_t` pointwise (`prod_centre_shift`, `funext`); `qNorm_prod_le`: `‖∏ u_t‖_{1/k} ≤ ∏_t E|u_t|`.
3. `E|u_t| = γ₁(q_t) σ_t` (`l1Adv`, `div_mul_cancel₀`, `σ_t > 0`); so `Δ_T ≤ K^{k-1} σ_T ∏ γ₁`.
   `K > 0`: `0 < Δ_T² ≤ (E u_T)² ≤ E u_T² ≤ K Δ_T²` (Jensen `(eθ u)² ≤ eθ u²` via
   `sq_sum_le_card_mul_sum_sq` or `inner_mul_le_norm_mul_norm`), so `K ≥ 1`. Divide (`div_le_iff₀`).
4. `prod_l1Adv_ge`: `c σ_T ≤ Δ_T` (`IsSpread.1`), step 3 (`div_le_div_of_nonneg_right`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- A `(c, K)`-spread detector with `c > 0` and `σ > 0` has `K ≥ 1`: the mean shift `gap > 0` forces
`Θ` nonempty, and Cauchy-Schwarz gives `gap² ≤ E shift²  ≤ K gap²`. -/
private lemma spread_K_one (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c)
    (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) : 1 ≤ K := by
  obtain ⟨h1, h2⟩ := hsp
  have hpos : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.mpr hσ)) h1
  have hcard : Fintype.card Θ ≠ 0 := by
    intro h
    have h0 : gap μ f = 0 := by
      unfold gap eθ
      rw [h]
      simp
    linarith
  have hcpos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hJ : gap μ f ^ 2 ≤ eθ (fun θ => shift μ f θ ^ 2) := by
    have h : (∑ θ, shift μ f θ) ^ 2 ≤ (Finset.univ : Finset Θ).card * ∑ θ, shift μ f θ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ] at h
    unfold gap eθ
    rw [div_pow, div_le_div_iff₀ (pow_pos hcpos 2) hcpos]
    nlinarith [mul_le_mul_of_nonneg_right h hcpos.le]
  have hg2 : 0 < gap μ f ^ 2 := pow_pos hpos 2
  by_contra hK
  have hK' : K < 1 := not_le.mp hK
  nlinarith [hJ, h2, hg2]

/-- Spread bound for a product of factors on disjoint blocks: `Δ_T / (K^{k-1} σ_T) ≤ ∏_t γ₁(q_t)`. -/
theorem prod_l1Adv_ge_gap (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t))
    (hσ : ∀ t ∈ s, 0 < nullVar (q t)) {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread μ (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    gap μ (fun x => ∏ t ∈ s, centre (q t) x) /
        (K ^ (s.card - 1) * Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x))) ≤
      ∏ t ∈ s, l1Adv μ (q t) := by
  have hk : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hnull : nullVar (fun x => ∏ t ∈ s, centre (q t) x) = ∏ t ∈ s, nullVar (q t) :=
    prod_centre_nullVar s hs B hdisj q hq
  have hnullpos : 0 < nullVar (fun x => ∏ t ∈ s, centre (q t) x) := by
    rw [hnull]
    exact Finset.prod_pos hσ
  have hsqrt : Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x)) =
      ∏ t ∈ s, Real.sqrt (nullVar (q t)) := by
    rw [hnull]
    exact Real.sqrt_prod s fun t ht => (hσ t ht).le
  have hK : 1 ≤ K := spread_K_one μ _ hc hnullpos hsp
  have hK0 : 0 < K := by linarith
  have hgap := gap_le_qNorm hk μ (fun x => ∏ t ∈ s, centre (q t) x) hc hnullpos hsp
  have hshift : shift μ (fun x => ∏ t ∈ s, centre (q t) x) =
      fun θ => ∏ t ∈ s, shift μ (q t) θ :=
    funext fun θ => prod_centre_shift μ s hs B hdisj q hq θ
  have hq1 : qNorm (1 / (s.card : ℝ)) (fun θ => ∏ t ∈ s, shift μ (q t) θ) ≤
      ∏ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) :=
    qNorm_prod_le s hs (fun t θ => shift μ (q t) θ)
  have hfac : ∀ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) =
      l1Adv μ (q t) * Real.sqrt (nullVar (q t)) := by
    intro t ht
    unfold l1Adv
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hσ t ht)))]
  have hprod : ∏ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) =
      (∏ t ∈ s, l1Adv μ (q t)) * ∏ t ∈ s, Real.sqrt (nullVar (q t)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hfac
  have hmain : gap μ (fun x => ∏ t ∈ s, centre (q t) x) ≤
      K ^ (s.card - 1) * ∏ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) := by
    calc gap μ (fun x => ∏ t ∈ s, centre (q t) x)
        ≤ K ^ (s.card - 1) * qNorm (1 / (s.card : ℝ))
            (shift μ (fun x => ∏ t ∈ s, centre (q t) x)) := hgap
      _ = K ^ (s.card - 1) * qNorm (1 / (s.card : ℝ))
            (fun θ => ∏ t ∈ s, shift μ (q t) θ) := by rw [hshift]
      _ ≤ K ^ (s.card - 1) * ∏ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) :=
          mul_le_mul_of_nonneg_left hq1 (pow_nonneg hK0.le _)
  have hS : 0 < Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x)) :=
    Real.sqrt_pos.mpr hnullpos
  rw [div_le_iff₀ (mul_pos (pow_pos hK0 _) hS)]
  calc gap μ (fun x => ∏ t ∈ s, centre (q t) x)
      ≤ K ^ (s.card - 1) * ∏ t ∈ s, eθ (fun θ => |shift μ (q t) θ|) := hmain
    _ = K ^ (s.card - 1) * ((∏ t ∈ s, l1Adv μ (q t)) * ∏ t ∈ s, Real.sqrt (nullVar (q t))) := by
        rw [hprod]
    _ = (∏ t ∈ s, l1Adv μ (q t)) *
          (K ^ (s.card - 1) * Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x))) := by
        rw [hsqrt]
        ring

theorem prod_l1Adv_ge (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t))
    (hσ : ∀ t ∈ s, 0 < nullVar (q t)) {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread μ (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    c / K ^ (s.card - 1) ≤ ∏ t ∈ s, l1Adv μ (q t) := by
  have h1 := hsp.1
  have hk : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hnull : nullVar (fun x => ∏ t ∈ s, centre (q t) x) = ∏ t ∈ s, nullVar (q t) :=
    prod_centre_nullVar s hs B hdisj q hq
  have hnullpos : 0 < nullVar (fun x => ∏ t ∈ s, centre (q t) x) := by
    rw [hnull]
    exact Finset.prod_pos hσ
  have hS : 0 < Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x)) :=
    Real.sqrt_pos.mpr hnullpos
  have hK : 1 ≤ K := spread_K_one μ _ hc hnullpos hsp
  have hK0 : 0 < K := by linarith
  have hg := prod_l1Adv_ge_gap μ s hs B hdisj q hq hσ hc hsp
  have e : c / K ^ (s.card - 1) =
      (c * Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x))) /
        (K ^ (s.card - 1) * Real.sqrt (nullVar (fun x => ∏ t ∈ s, centre (q t) x))) :=
    (mul_div_mul_right c _ hS.ne').symm
  rw [e]
  exact (div_le_div_of_nonneg_right h1 (mul_pos (pow_pos hK0 _) hS).le).trans hg

end GwExponent.Algebra

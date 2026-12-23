-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutProduct
import GwExponent.Algebra.ProdQHolder
import GwExponent.Algebra.ProdQMono
import GwExponent.Algebra.ProdSpreadQ

/-!
# FACTORS Thm 3.2 (k = 2): sums of independently computed products (package `ProdThm32`)

`T = ∑_{r < R} t_r (a_r - E₀ a_r)(b_r - E₀ b_r)`, where for each `r` the factor `a_r` depends only on `A r`,
`b_r` only on `B r`, `A r ∩ B r = ∅` (the cut may depend on `r`), `σ_{a_r}, σ_{b_r} > 0`, and
(NP) `∑_r |t_r| σ_{a_r} σ_{b_r} ≤ N σ_T`, `σ_T > 0`. If `T` is `(c, K)`-spread with `c > 0`, then
  `c ≤ K N ∑_r γ₁(a_r) γ₁(b_r)`     (the notes' `c / (K N) ≤ ∑_r γ₁ γ₁`, written without division).
Source: FACTORS.md Thm 3.2, inequality (3.2) for `k = 2`. The general-`k` form (3.2) is not formalised.
Checked numerically (`prod_numerics/test_prod.py`, 3000 random finite models).

Proof plan.
1. `shift_sumprod`: `shift` is linear in the detector (`mlExt` linear: unfold `shift`, `mlExt`, `expect`,
   `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_sub_distrib`), and `product_shift` (CutProduct) per term:
   `u_T(θ) = ∑_r t_r u_{a_r}(θ) u_{b_r}(θ)`.
2. `qMass_sum_le` (`p = 1/2`), `qMass_smul`, `qMass_half_mul_le`:
   `qMass (1/2) u_T ≤ ∑_r |t_r|^{1/2} √(E|u_{a_r}| E|u_{b_r}|) = ∑_r √(|t_r| σ_a σ_b) √(γ_a γ_b)`
   (`E|u| = γ σ`, `Real.sqrt_mul`, `Real.sqrt_eq_rpow`).
3. Cauchy-Schwarz over `r` (`Finset.inner_mul_le_norm_mul_norm` or `Real.sum_sqrt_mul_sqrt_le`):
   `≤ √(∑ |t_r| σ_a σ_b) √(∑ γ_a γ_b) ≤ √(N σ_T) √(∑ γ γ)`. Square.
4. `gap_le_qNorm` with `k = 2`: `Δ_T ≤ K (qMass (1/2) u_T)²` (`qNorm (1/2) = qMass^2`, `Real.rpow_two`
   / `Real.rpow_natCast`). With `c σ_T ≤ Δ_T`: `c σ_T ≤ K N σ_T ∑ γγ` (`K ≥ 0` from `IsSpread.2`, `N ≥ 0` from
   (NP)); cancel `σ_T > 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `mlExt` is linear over finite weighted sums of functions. -/
private lemma sp_mlExt_sum {R : ℕ} (g : Fin R → (ι → Bool) → ℝ) (t : Fin R → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r, t r * g r x) y = ∑ r, t r * mlExt (g r) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring

/-- `E_θ |v|^p` is nonnegative. -/
private lemma sp_qMass_nonneg (p : ℝ) (v : Θ → ℝ) : 0 ≤ qMass p v := by
  unfold qMass eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Nat.cast_nonneg _)

/-- `eθ` of a pointwise nonnegative family is nonnegative. -/
private lemma sp_eθ_nonneg (φ : Θ → ℝ) (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The L1-advantage is nonnegative. -/
private lemma sp_l1Adv_nonneg (μ : Θ → ι → ℝ) (q : (ι → Bool) → ℝ) : 0 ≤ l1Adv μ q :=
  div_nonneg (sp_eθ_nonneg _ fun _ => abs_nonneg _) (Real.sqrt_nonneg _)

/-- `E_θ |u_q| = γ₁(q) σ_q` when `σ_q > 0`. -/
private lemma sp_eθ_abs_eq (μ : Θ → ι → ℝ) (q : (ι → Bool) → ℝ) (hσ : 0 < nullVar q) :
    eθ (fun θ => |shift μ q θ|) = l1Adv μ q * Real.sqrt (nullVar q) := by
  unfold l1Adv
  exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hσ).ne').symm

/-- Per-term bound: `|t|^{1/2} q ≤ √(|t| sa sb) √(γa γb)` when `q ≤ √(γa sa γb sb)`. -/
private lemma sp_term_bound (t sa sb γa γb q : ℝ) (hsa : 0 ≤ sa)
    (hsb : 0 ≤ sb) (hq : q ≤ Real.sqrt (γa * sa * (γb * sb))) :
    |t| ^ (1 / 2 : ℝ) * q ≤ Real.sqrt (|t| * sa * sb) * Real.sqrt (γa * γb) := by
  have hA : 0 ≤ |t| * sa * sb := mul_nonneg (mul_nonneg (abs_nonneg _) hsa) hsb
  have h1 : |t| ^ (1 / 2 : ℝ) * q ≤ |t| ^ (1 / 2 : ℝ) * Real.sqrt (γa * sa * (γb * sb)) :=
    mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg (abs_nonneg _) _)
  have h2 : |t| ^ (1 / 2 : ℝ) * Real.sqrt (γa * sa * (γb * sb))
      = Real.sqrt (|t| * (γa * sa * (γb * sb))) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (abs_nonneg _)]
  have h4 : |t| * (γa * sa * (γb * sb)) = |t| * sa * sb * (γa * γb) := by ring
  have h3 : Real.sqrt (|t| * sa * sb) * Real.sqrt (γa * γb)
      = Real.sqrt (|t| * sa * sb * (γa * γb)) := by
    rw [Real.sqrt_mul hA]
  calc |t| ^ (1 / 2 : ℝ) * q ≤ |t| ^ (1 / 2 : ℝ) * Real.sqrt (γa * sa * (γb * sb)) := h1
    _ = Real.sqrt (|t| * (γa * sa * (γb * sb))) := h2
    _ = Real.sqrt (|t| * sa * sb * (γa * γb)) := by rw [h4]
    _ = Real.sqrt (|t| * sa * sb) * Real.sqrt (γa * γb) := h3.symm

/-- The shift of a sum of centred products is the weighted sum of the shifts of the products.
Uses the linearity of `mlExt` and `product_shift` per term. -/
theorem shift_sumprod (μ : Θ → ι → ℝ) {R : ℕ} (A B : Fin R → Finset ι) (hAB : ∀ r, Disjoint (A r) (B r))
    (a b : Fin R → (ι → Bool) → ℝ) (ha : ∀ r, DepOn (A r) (a r)) (hb : ∀ r, DepOn (B r) (b r))
    (t : Fin R → ℝ) (θ : Θ) :
    shift μ (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) θ =
      ∑ r, t r * (shift μ (a r) θ * shift μ (b r) θ) := by
  calc shift μ (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) θ
      = mlExt (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) (μ θ)
        - mlExt (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) 0 := rfl
    _ = ∑ r, t r * mlExt (fun x => centre (a r) x * centre (b r) x) (μ θ)
        - ∑ r, t r * mlExt (fun x => centre (a r) x * centre (b r) x) 0 := by
          rw [sp_mlExt_sum (fun r x => centre (a r) x * centre (b r) x) t (μ θ),
            sp_mlExt_sum (fun r x => centre (a r) x * centre (b r) x) t 0]
    _ = ∑ r, t r * (mlExt (fun x => centre (a r) x * centre (b r) x) (μ θ)
        - mlExt (fun x => centre (a r) x * centre (b r) x) 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r, t r * shift μ (fun x => centre (a r) x * centre (b r) x) θ := rfl
    _ = ∑ r, t r * (shift μ (a r) θ * shift μ (b r) θ) :=
          Finset.sum_congr rfl fun r _ => by rw [product_shift μ (hAB r) (ha r) (hb r) θ]

theorem sumprod_l1Adv (μ : Θ → ι → ℝ) {R : ℕ} (A B : Fin R → Finset ι) (hAB : ∀ r, Disjoint (A r) (B r))
    (a b : Fin R → (ι → Bool) → ℝ) (ha : ∀ r, DepOn (A r) (a r)) (hb : ∀ r, DepOn (B r) (b r))
    (hσa : ∀ r, 0 < nullVar (a r)) (hσb : ∀ r, 0 < nullVar (b r)) (t : Fin R → ℝ) {N c K : ℝ}
    (hσT : 0 < nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)))
    (hNP : ∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)) ≤
      N * Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))))
    (hc : 0 < c) (hsp : IsSpread μ (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) c K) :
    c ≤ K * N * ∑ r, l1Adv μ (a r) * l1Adv μ (b r) := by
  set T := (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) with hT
  set G := ∑ r, l1Adv μ (a r) * l1Adv μ (b r) with hG
  have hs : 0 < Real.sqrt (nullVar T) := Real.sqrt_pos.mpr hσT
  have hshT : shift μ T = fun θ => ∑ r, t r * (shift μ (a r) θ * shift μ (b r) θ) :=
    funext fun θ => shift_sumprod μ A B hAB a b ha hb t θ
  have hG0 : 0 ≤ G :=
    Finset.sum_nonneg fun r _ => mul_nonneg (sp_l1Adv_nonneg μ _) (sp_l1Adv_nonneg μ _)
  have hW0 : 0 ≤ ∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- qMass (1/2) of u_T, termwise: t_r u_a u_b, then the half-mass product bound
  have hQ : qMass (1 / 2) (shift μ T) ≤
      Real.sqrt (∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r))) * Real.sqrt G := by
    rw [hshT]
    calc qMass (1 / 2) (fun θ => ∑ r, t r * (shift μ (a r) θ * shift μ (b r) θ))
        ≤ ∑ r, qMass (1 / 2) (fun θ => t r * (shift μ (a r) θ * shift μ (b r) θ)) :=
          qMass_sum_le (p := 1 / 2) (by norm_num) (by norm_num) Finset.univ
            (fun r θ => t r * (shift μ (a r) θ * shift μ (b r) θ))
      _ ≤ ∑ r, Real.sqrt (|t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)))
            * Real.sqrt (l1Adv μ (a r) * l1Adv μ (b r)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine le_trans (le_of_eq (qMass_smul (p := 1 / 2) (by norm_num) (t r)
            (fun θ => shift μ (a r) θ * shift μ (b r) θ))) ?_
          refine sp_term_bound (t r) _ _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
          have hm := qMass_half_mul_le (shift μ (a r)) (shift μ (b r))
          rw [sp_eθ_abs_eq μ (a r) (hσa r), sp_eθ_abs_eq μ (b r) (hσb r)] at hm
          exact hm
      _ ≤ Real.sqrt (∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r))) * Real.sqrt G :=
          Real.sum_sqrt_mul_sqrt_le _
            (fun r => mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (fun r => mul_nonneg (sp_l1Adv_nonneg μ _) (sp_l1Adv_nonneg μ _))
  -- squared: qMass^2 ≤ (∑ w) G ≤ N σ_T G
  have hQsq : qMass (1 / 2) (shift μ T) ^ 2 ≤
      (∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r))) * G := by
    have h := pow_le_pow_left₀ (sp_qMass_nonneg _ _) hQ 2
    rw [mul_pow, Real.sq_sqrt hW0, Real.sq_sqrt hG0] at h
    exact h
  -- Δ ≤ K qNorm_{1/2}(u_T) = K qMass^2 (k = 2 in gap_le_qNorm)
  have hgap : gap μ T ≤ K * qMass (1 / 2) (shift μ T) ^ 2 := by
    have h := gap_le_qNorm (k := 2) (by norm_num) μ T hc hσT hsp
    have hq : qNorm (1 / ((2 : ℕ) : ℝ)) (shift μ T) = qMass (1 / 2) (shift μ T) ^ 2 := by
      unfold qNorm
      rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
        show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]
    have e : K ^ (2 - 1) = K := by norm_num
    rw [hq, e] at h
    exact h
  have hgap_pos : 0 < gap μ T := lt_of_lt_of_le (mul_pos hc hs) hsp.1
  have hK : 0 ≤ K := by
    have h0 : 0 ≤ eθ (fun θ => shift μ T θ ^ 2) := sp_eθ_nonneg _ fun θ => sq_nonneg _
    have h3 : 0 ≤ K * gap μ T ^ 2 := le_trans h0 hsp.2
    exact (mul_nonneg_iff_of_pos_right (pow_pos hgap_pos 2)).mp h3
  have hN : 0 ≤ N := by
    have h3 : 0 ≤ N * Real.sqrt (nullVar T) := le_trans hW0 hNP
    exact (mul_nonneg_iff_of_pos_right hs).mp h3
  have hfin : c * Real.sqrt (nullVar T) ≤ (K * N * G) * Real.sqrt (nullVar T) := by
    calc c * Real.sqrt (nullVar T) ≤ gap μ T := hsp.1
      _ ≤ K * qMass (1 / 2) (shift μ T) ^ 2 := hgap
      _ ≤ K * ((∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r))) * G) :=
          mul_le_mul_of_nonneg_left hQsq hK
      _ ≤ K * ((N * Real.sqrt (nullVar T)) * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNP hG0) hK
      _ = (K * N * G) * Real.sqrt (nullVar T) := by ring
  exact le_of_mul_le_mul_right hfin hs

end GwExponent.Algebra

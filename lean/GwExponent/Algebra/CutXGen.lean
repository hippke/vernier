-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutXTerms
import GwExponent.Algebra.CutDerivNorm

/-!
# CANCEL.md Lemma X, generic form (package `CutXGen`)

For `a`, `b` homogeneous of degrees `d_a`, `d_b` in any (overlapping) variables, `j + 2t = d_a + d_b`,
`μ_{θ,l}² ≤ β`, `∑_l μ_{θ,l}² ≤ H` and frame bounds `Kf u` at every length `u ≥ 8`:
`E_θ |[ab]_j(μ_θ)| ≤ (∑_v β^v C(t+v,t) √(C(d_a,t+v) C(d_b,t+v)) φ(d_a-t-v) φ(d_b-t-v)) ‖a‖ ‖b‖`.

Proof plan.
1. `lemmaX_terms`.
2. For each `v`: `sum_TV` with `F W = √(dNormSq a W) √(dNormSq b W)` gives
   `C(t+v,t) ∑_{|W|=t+v} √‖∂_W a‖² √‖∂_W b‖²`; Cauchy-Schwarz over `W`
   (`Finset.sum_mul_sq_le_sq_mul_sq`, `Real.sqrt_le_sqrt`, `Real.sq_sqrt`) and `sum_dNormSq` twice give
   `≤ C(t+v,t) √(C(d_a,w) C(d_b,w)) ‖a‖ ‖b‖`.
3. Multiply by the nonnegative factor `β^v φ φ` (`phiX ≥ 0`: `Real.sqrt_nonneg`), sum over `v`
   (`Finset.sum_le_sum`), and pull `‖a‖ ‖b‖` out (`Finset.sum_mul`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The per-side factor `phiX` is nonnegative (a square root in both branches). -/
private lemma phiX_nonneg' (Kf : ℕ → ℝ) (H : ℝ) (u : ℕ) : 0 ≤ phiX Kf H u := by
  unfold phiX
  split <;> exact Real.sqrt_nonneg _

/-- `‖∂_W a‖²` is a sum of squares, hence nonnegative. -/
private lemma dNormSq_nonneg' (a : (ι → Bool) → ℝ) (W : Finset ι) : 0 ≤ dNormSq a W :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy-Schwarz over the words of weight `w`, then the norm identity `sum_dNormSq`:
`∑_{|W| = w} ‖∂_W a‖ ‖∂_W b‖ ≤ √(C(da,w) C(db,w)) ‖a‖ ‖b‖`. -/
private lemma cs_weight (a b : (ι → Bool) → ℝ) {da db : ℕ} (ha : Homog a da) (hb : Homog b db)
    (w : ℕ) :
    ∑ W ∈ (univ : Finset ι).powersetCard w, Real.sqrt (dNormSq a W) * Real.sqrt (dNormSq b W) ≤
      Real.sqrt ((da.choose w : ℝ) * (db.choose w : ℝ)) * Real.sqrt (degNormSq a da) *
        Real.sqrt (degNormSq b db) := by
  have hCS := Real.sum_sqrt_mul_sqrt_le ((univ : Finset ι).powersetCard w)
    (fun W => dNormSq_nonneg' a W) (fun W => dNormSq_nonneg' b W)
  rw [sum_dNormSq a ha w, sum_dNormSq b hb w] at hCS
  have hCa : (0 : ℝ) ≤ (da.choose w : ℝ) := Nat.cast_nonneg _
  have hCb : (0 : ℝ) ≤ (db.choose w : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_mul hCa, Real.sqrt_mul hCb] at hCS
  rw [Real.sqrt_mul hCa]
  calc _ ≤ _ := hCS
    _ = _ := by ring

theorem lemmaX_gen (μ : Θ → ι → ℝ) (a b : (ι → Bool) → ℝ) {da db j t : ℕ} (ha : Homog a da)
    (hb : Homog b db) (hj : j + 2 * t = da + db) {β H : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ θ l, μ θ l ^ 2 ≤ β) (hH : ∀ θ, ∑ l, μ θ l ^ 2 ≤ H) (Kf : ℕ → ℝ) (hK0 : ∀ u, 0 ≤ Kf u)
    (hK : ∀ u, 8 ≤ u → FrameBound μ u (Kf u)) :
    eθ (fun θ => |degPart (fun x => a x * b x) j (μ θ)|) ≤
      (∑ v ∈ range (da + db + 1), β ^ v * ((t + v).choose t : ℝ) *
          Real.sqrt ((da.choose (t + v) : ℝ) * (db.choose (t + v) : ℝ)) *
            phiX Kf H (da - (t + v)) * phiX Kf H (db - (t + v))) *
        Real.sqrt (degNormSq a da) * Real.sqrt (degNormSq b db) := by
  have h1 := lemmaX_terms μ a b ha hb hj hβ0 hβ hH Kf hK0 hK
  -- regroup the pairs (T, V) by their union W = T ∪ V (norm identity `sum_TV`)
  have hTV : ∀ v : ℕ, ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powersetCard v,
      Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V)) =
      ((t + v).choose t : ℝ) * ∑ W ∈ (univ : Finset ι).powersetCard (t + v),
        Real.sqrt (dNormSq a W) * Real.sqrt (dNormSq b W) :=
    fun v => sum_TV (fun W => Real.sqrt (dNormSq a W) * Real.sqrt (dNormSq b W)) t v
  simp only [hTV] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hp : 0 ≤ β ^ v * phiX Kf H (da - (t + v)) * phiX Kf H (db - (t + v)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hβ0 v) (phiX_nonneg' _ _ _)) (phiX_nonneg' _ _ _)
  have hC : (0 : ℝ) ≤ ((t + v).choose t : ℝ) := Nat.cast_nonneg _
  have key := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cs_weight a b ha hb (t + v)) hC) hp
  refine le_of_le_of_eq key ?_
  ring

end GwExponent.Algebra

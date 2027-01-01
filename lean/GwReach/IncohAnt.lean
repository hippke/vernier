-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import PruneTree.SubbinCrossLY
import GwReach.CrossAnt

/-!
# Shift-averaged law `incoh_ant/1`: antenna-weighted INCOH_DIRECT stages

The bin and column offsets `ε s`, `η s` of a template track are i.i.d. uniform on `[-1/2, 1/2)` (per-segment random
shifts). With the antenna weights of a source polarisation the mismatch is, up to the worst-case residuals,
`Y = Q + ∑ s (Z₁ s ε² + 2 X₁ s ε + Z₂ s η² + 2 X₂ s η)` with unequal `Z s`, and it is affine in the (normalised) weights.

* `tail_le_of_vertices`: for `Y = ∑ i, c i * Y i` in the convex hull of finitely many `Y i`, a bound `B` of every
  `E exp (θ (Y i - q))` bounds `P (q ≤ Y)`: one `θ`, worst vertex (no statement about the polarisation between vertices needed).
* `cross_absorb`: the `ε η` product of a segment is absorbed into its two squares.
* `tiltedLogMgf_incr_mono`: the increment `F κ u - F κ 0` of `F κ u = log E exp (κ ε²) cosh (√u ε)` grows with `κ`.
* `sum_tiltedLogMgf_le`: `∑ s F (κ s) (u s) ≤ ∑ s F (κ s) 0 + M (F K U - F K 0)` for `κ s ≤ K`, `∑ u ≤ M U`: every segment
  keeps its own quadratic term, the cross terms take the equal split at the largest `κ`.
-/

open Real Finset MeasureTheory Set PruneTree

namespace GwReach.IncohAnt

/-- Chernoff bound at the vertices of a convex hull. -/
theorem tail_le_of_vertices {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (I : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i) (hc1 : ∑ i ∈ I, c i = 1) (Y : ι → Ω → ℝ) (θ q B : ℝ) (hθ : 0 ≤ θ)
    (hint : ∀ i ∈ I, Integrable (fun ω => exp (θ * (Y i ω - q))) P) (hB : ∀ i ∈ I, ∫ ω, exp (θ * (Y i ω - q)) ∂P ≤ B) :
    P.real {ω | q ≤ ∑ i ∈ I, c i * Y i ω} ≤ B := by
  have hs : Integrable (fun ω => ∑ i ∈ I, c i * exp (θ * (Y i ω - q))) P :=
    integrable_finsetSum _ fun i hi => (hint i hi).const_mul _
  have hnn : ∀ ω, 0 ≤ ∑ i ∈ I, c i * exp (θ * (Y i ω - q)) := fun ω =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (exp_pos _).le
  have hsub : {ω | q ≤ ∑ i ∈ I, c i * Y i ω} ⊆ {ω | 1 ≤ ∑ i ∈ I, c i * exp (θ * (Y i ω - q))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hj := convexOn_exp.map_sum_le (t := I) (w := c) (p := fun i => θ * (Y i ω - q)) hc hc1 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    refine le_trans ?_ hj
    rw [← Real.exp_zero]
    refine exp_le_exp.2 ?_
    have : ∑ i ∈ I, c i * (θ * (Y i ω - q)) = θ * (∑ i ∈ I, c i * Y i ω - q) := by
      calc ∑ i ∈ I, c i * (θ * (Y i ω - q)) = ∑ i ∈ I, (θ * (c i * Y i ω) - θ * q * c i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = θ * (∑ i ∈ I, c i * Y i ω) - θ * q * ∑ i ∈ I, c i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by rw [hc1]; ring
    rw [this]
    exact mul_nonneg hθ (by linarith)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P) (Filter.Eventually.of_forall hnn) hs 1
  rw [one_mul] at hm
  calc P.real {ω | q ≤ ∑ i ∈ I, c i * Y i ω}
      ≤ P.real {ω | 1 ≤ ∑ i ∈ I, c i * exp (θ * (Y i ω - q))} := measureReal_mono hsub
    _ ≤ ∫ ω, ∑ i ∈ I, c i * exp (θ * (Y i ω - q)) ∂P := hm
    _ = ∑ i ∈ I, c i * ∫ ω, exp (θ * (Y i ω - q)) ∂P := by
        rw [integral_finsetSum _ fun i hi => (hint i hi).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i ∈ I, c i * B := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (hc i hi)
    _ = B := by rw [← Finset.sum_mul, hc1, one_mul]

/-- The product term of two residual coordinates is absorbed into the squares. -/
theorem cross_absorb (e h z ρ : ℝ) (hρ : 0 < ρ) : 2 * (e * h * z) ≤ |z| * ρ * e ^ 2 + |z| / ρ * h ^ 2 := by
  have h1 : 2 * (e * h * z) ≤ |z| * (2 * |e| * |h|) := by
    have := le_abs_self (e * h * z)
    rw [abs_mul, abs_mul] at this
    nlinarith
  have h2 : 2 * |e| * |h| ≤ ρ * e ^ 2 + 1 / ρ * h ^ 2 := by
    have hk : 0 ≤ (ρ * |e| - |h|) ^ 2 / ρ := by positivity
    have : (ρ * |e| - |h|) ^ 2 / ρ = ρ * |e| ^ 2 + 1 / ρ * |h| ^ 2 - 2 * |e| * |h| := by field_simp; ring
    rw [this, sq_abs, sq_abs] at hk
    linarith
  calc 2 * (e * h * z) ≤ |z| * (2 * |e| * |h|) := h1
    _ ≤ |z| * (ρ * e ^ 2 + 1 / ρ * h ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg z)
    _ = _ := by ring

private lemma integ {f : ℝ → ℝ} (hf : Continuous f) : Integrable f residLaw := integrable_residLaw hf

private lemma integral_four {p q r t : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (ht : Continuous t) :
    ∫ x, (p x - q x - r x + t x) ∂residLaw
      = ∫ x, p x ∂residLaw - ∫ x, q x ∂residLaw - ∫ x, r x ∂residLaw + ∫ x, t x ∂residLaw := by
  have h1 : Integrable (fun x => p x - q x) residLaw := integ (by fun_prop)
  have h2 : Integrable (fun x => p x - q x - r x) residLaw := integ (by fun_prop)
  rw [integral_add h2 (integ ht), integral_sub h1 (integ hr), integral_sub (integ hp) (integ hq)]

/-- Chebyshev's association inequality for two functions that vary together. -/
private lemma chebyshev {f g w : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hfg : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, w x * f x ∂residLaw) * (∫ x, w x * g x ∂residLaw)
      ≤ (∫ x, w x ∂residLaw) * ∫ x, w x * (f x * g x) ∂residLaw := by
  have key : ∀ y, 0 ≤ ∫ x, w y * (w x * ((f x - f y) * (g x - g y))) ∂residLaw := fun y =>
    integral_nonneg fun x => mul_nonneg (hw0 y) (mul_nonneg (hw0 x) (hfg x y))
  set a := ∫ x, w x ∂residLaw
  set b := ∫ x, w x * f x ∂residLaw
  set c := ∫ x, w x * g x ∂residLaw
  set d := ∫ x, w x * (f x * g x) ∂residLaw
  have inner : ∀ y, ∫ x, w y * (w x * ((f x - f y) * (g x - g y))) ∂residLaw
      = w y * d - w y * g y * b - w y * f y * c + w y * (f y * g y) * a := by
    intro y
    have e : ∀ x, w y * (w x * ((f x - f y) * (g x - g y)))
        = w y * (w x * (f x * g x)) - w y * g y * (w x * f x) - w y * f y * (w x * g x) + w y * (f y * g y) * w x := by
      intro x; ring
    simp_rw [e]
    rw [integral_four (p := fun x => w y * (w x * (f x * g x))) (q := fun x => w y * g y * (w x * f x))
      (r := fun x => w y * f y * (w x * g x)) (t := fun x => w y * (f y * g y) * w x)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
    simp only [integral_const_mul]
    rfl
  have h0 : 0 ≤ ∫ y, (w y * d - w y * g y * b - w y * f y * c + w y * (f y * g y) * a) ∂residLaw :=
    integral_nonneg fun y => by rw [← inner y]; exact key y
  rw [integral_four (p := fun y => w y * d) (q := fun y => w y * g y * b) (r := fun y => w y * f y * c)
    (t := fun y => w y * (f y * g y) * a) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)] at h0
  simp only [integral_mul_const] at h0
  change 0 ≤ a * d - c * b - b * c + d * a at h0
  nlinarith

/-- The increment of the tilted log-MGF in `u` grows with the quadratic coefficient. -/
theorem tiltedLogMgf_incr_mono {κ K : ℝ} (hκ : κ ≤ K) (u : ℝ) :
    tiltedLogMgf κ u - tiltedLogMgf κ 0 ≤ tiltedLogMgf K u - tiltedLogMgf K 0 := by
  have hch := chebyshev (f := fun e => exp ((K - κ) * e ^ 2)) (g := fun e => cosh (√u * e)) (w := fun e => exp (κ * e ^ 2))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => (exp_pos _).le) (by
      intro x y
      rcases le_total |x| |y| with h | h
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
        · refine sub_nonpos.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sq_le_sq.2 h) (by linarith)))
        · refine sub_nonpos.2 (Real.cosh_le_cosh.2 ?_)
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      · refine mul_nonneg ?_ ?_
        · refine sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sq_le_sq.2 h) (by linarith)))
        · refine sub_nonneg.2 (Real.cosh_le_cosh.2 ?_)
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have e1 : ∀ e : ℝ, exp (κ * e ^ 2) * exp ((K - κ) * e ^ 2) = exp (K * e ^ 2) := fun e => by
    rw [← exp_add]; congr 1; ring
  have e2 : ∀ e : ℝ, exp (κ * e ^ 2) * (exp ((K - κ) * e ^ 2) * cosh (√u * e)) = exp (K * e ^ 2) * cosh (√u * e) :=
    fun e => by rw [← mul_assoc, e1]
  simp only [e1, e2] at hch
  have h0 : ∀ k : ℝ, ∫ e, exp (k * e ^ 2) * cosh (√0 * e) ∂residLaw = ∫ e, exp (k * e ^ 2) ∂residLaw := fun k => by simp
  have pA := integral_exp_cosh_pos K √0
  have pB := integral_exp_cosh_pos κ √0
  have pC := integral_exp_cosh_pos K √u
  have pD := integral_exp_cosh_pos κ √u
  unfold tiltedLogMgf
  rw [h0] at pA pB
  rw [h0, h0, ← log_div pD.ne' pB.ne', ← log_div pC.ne' pA.ne']
  refine log_le_log (div_pos pD pB) ?_
  rw [div_le_div_iff₀ pB pA]
  nlinarith

/-- Every segment keeps its own quadratic term; the cross terms take the equal split at the largest coefficient. -/
theorem sum_tiltedLogMgf_le (M : ℕ) (hM : 0 < M) (κ u : Fin M → ℝ) (K U : ℝ) (hκ : ∀ s, κ s ≤ K) (hK : 0 ≤ K)
    (hu : ∀ s, 0 ≤ u s) (hU : ∑ s, u s ≤ M * U) :
    ∑ s, tiltedLogMgf (κ s) (u s)
      ≤ ∑ s, tiltedLogMgf (κ s) 0 + M * (tiltedLogMgf K U - tiltedLogMgf K 0) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ∑ s, tiltedLogMgf (κ s) (u s)
      ≤ ∑ s, tiltedLogMgf (κ s) 0 + (∑ s, tiltedLogMgf K (u s) - M * tiltedLogMgf K 0) := by
    have : ∑ s : Fin M, (tiltedLogMgf (κ s) (u s) - tiltedLogMgf (κ s) 0)
        ≤ ∑ s : Fin M, (tiltedLogMgf K (u s) - tiltedLogMgf K 0) :=
      Finset.sum_le_sum fun s _ => tiltedLogMgf_incr_mono (hκ s) (u s)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hw : ∑ _s ∈ (Finset.univ : Finset (Fin M)), (1 / (M : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hj := (concaveOn_tiltedLogMgf K hK).le_map_sum (t := Finset.univ) (w := fun _ : Fin M => (1 / (M : ℝ))) (p := u)
    (fun _ _ => by positivity) hw (fun s _ => hu s)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hav : 1 / (M : ℝ) * ∑ s, u s ≤ U := by
    rw [one_div, inv_mul_le_iff₀ hMr]; exact hU
  have h0 : 0 ≤ 1 / (M : ℝ) * ∑ s, u s := mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hu s)
  have hm := monotoneOn_tiltedLogMgf K (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans hav)) hav
  have h2 : ∑ s, tiltedLogMgf K (u s) ≤ M * tiltedLogMgf K U := by
    have := mul_le_mul_of_nonneg_left (hj.trans hm) hMr.le
    rwa [← mul_assoc, mul_one_div_cancel hMr.ne', one_mul] at this
  rw [mul_sub]
  linarith

end GwReach.IncohAnt

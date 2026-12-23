-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevLinear

/-!
# The best per-label output of a subspace: basis form = supremum form

Source: LEVELSET.md Def 1.1 ("the two expressions agree because v ↦ u_v(θ) is linear").

Statements (`v` null-orthonormal, `V = span (range v)`):
* `lev_alphaSq_nonneg`.
* `lev_shift_sq_le_alphaSq`: every `f ∈ V` with `E₀ f² ≤ 1` has `u_f(θ)² ≤ ‖α_V(θ)‖²`.
* `lev_alphaSq_mem`: `‖α_V(θ)‖²` is attained (`∈ respSet μ V θ`).
* `lev_alphaSq_isGreatest`: `IsGreatest (respSet μ V θ) (alphaSq μ v θ)`, and `lev_alphaSq_eq_sSup`.
* `lev_alphaSq_eq_of_span_eq`: two orthonormal families with the same span have the same `alphaSq`
  (so `alphaSq` is a function of `V` alone; the lengths `R`, `R'` may differ a priori).

Plan. `f ∈ V`: `lev_mem_span_iff` gives `f = ∑ c_r v_r`; `lev_shift_lin`: `u_f = ∑ c_r u_r`;
`lev_normSq_lin`: `E₀ f² = ∑ c_r² ≤ 1`; Cauchy-Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`):
`u_f² ≤ (∑ c_r²)(∑ u_r²) ≤ alphaSq`. Attainment: if `alphaSq = 0` take `f = 0` (`lev_shift_zero`,
`Submodule.zero_mem`); otherwise `c_r := u_r / √alphaSq`, then `∑ c_r² = 1` and
`u_f = ∑ u_r² / √α = √α`, `u_f² = α` (`Real.sq_sqrt`, `div_pow`, `Finset.sum_div`); membership by
`Submodule.sum_mem`/`smul_mem` or `lev_mem_span_iff`. `IsGreatest.csSup_eq`, `IsGreatest.unique`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem lev_alphaSq_nonneg (μ : Θ → ι → ℝ) {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (θ : Θ) :
    0 ≤ alphaSq μ v θ := by
  unfold alphaSq
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

theorem lev_shift_sq_le_alphaSq (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ}
    (hv : NullOrthonormal v) {f : (ι → Bool) → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range v))
    (h1 : mlExt (fun x => f x ^ 2) 0 ≤ 1) (θ : Θ) : shift μ f θ ^ 2 ≤ alphaSq μ v θ := by
  obtain ⟨c, rfl⟩ := (lev_mem_span_iff v _).1 hf
  have hc : ∑ r, c r ^ 2 ≤ 1 := by
    rw [← lev_normSq_lin hv c]
    exact h1
  rw [lev_shift_lin μ c v θ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R)) c (fun r => shift μ (v r) θ)
  unfold alphaSq
  calc (∑ r, c r * shift μ (v r) θ) ^ 2
      ≤ (∑ r, c r ^ 2) * ∑ r, shift μ (v r) θ ^ 2 := hcs
    _ ≤ 1 * ∑ r, shift μ (v r) θ ^ 2 :=
        mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun r _ => sq_nonneg _)
    _ = ∑ r, shift μ (v r) θ ^ 2 := one_mul _

theorem lev_alphaSq_mem (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    (θ : Θ) : alphaSq μ v θ ∈ respSet μ (Submodule.span ℝ (Set.range v)) θ := by
  have hα0 : 0 ≤ alphaSq μ v θ := lev_alphaSq_nonneg μ v θ
  have hA : ∑ r, shift μ (v r) θ ^ 2 = alphaSq μ v θ := rfl
  unfold respSet
  by_cases hα : alphaSq μ v θ = 0
  · refine ⟨fun _ => (0 : ℝ), Submodule.zero_mem _, ?_, ?_⟩
    · simp [mlExt, Streaming.expect]
    · rw [lev_shift_zero, hα]
      norm_num
  · have hpos : 0 < alphaSq μ v θ := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hs0 : 0 < Real.sqrt (alphaSq μ v θ) := Real.sqrt_pos.2 hpos
    have hss : Real.sqrt (alphaSq μ v θ) ^ 2 = alphaSq μ v θ := Real.sq_sqrt hα0
    have hc2 : ∑ r, (shift μ (v r) θ / Real.sqrt (alphaSq μ v θ)) ^ 2 = 1 := by
      simp only [div_pow]
      rw [← Finset.sum_div, hA, hss]
      exact div_self hpos.ne'
    have hdot : ∑ r, (shift μ (v r) θ / Real.sqrt (alphaSq μ v θ)) * shift μ (v r) θ
        = Real.sqrt (alphaSq μ v θ) := by
      have : ∑ r, (shift μ (v r) θ / Real.sqrt (alphaSq μ v θ)) * shift μ (v r) θ
          = (∑ r, shift μ (v r) θ ^ 2) / Real.sqrt (alphaSq μ v θ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [this, hA, div_eq_iff hs0.ne']
      nlinarith [hss]
    refine ⟨fun x => ∑ r, (shift μ (v r) θ / Real.sqrt (alphaSq μ v θ)) * v r x,
      (lev_mem_span_iff v _).2 ⟨_, rfl⟩, ?_, ?_⟩
    · show mlExt (fun x => (∑ r, (shift μ (v r) θ / Real.sqrt (alphaSq μ v θ)) * v r x) ^ 2) 0 ≤ 1
      rw [lev_normSq_lin hv, hc2]
    · rw [lev_shift_lin μ _ v θ, hdot, hss]

theorem lev_alphaSq_isGreatest (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ}
    (hv : NullOrthonormal v) (θ : Θ) :
    IsGreatest (respSet μ (Submodule.span ℝ (Set.range v)) θ) (alphaSq μ v θ) := by
  refine ⟨lev_alphaSq_mem μ hv θ, ?_⟩
  rintro x ⟨f, hf, h1, rfl⟩
  exact lev_shift_sq_le_alphaSq μ hv hf h1 θ

theorem lev_alphaSq_eq_sSup (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ}
    (hv : NullOrthonormal v) (θ : Θ) :
    alphaSq μ v θ = sSup (respSet μ (Submodule.span ℝ (Set.range v)) θ) := by
  exact (lev_alphaSq_isGreatest μ hv θ).csSup_eq.symm

theorem lev_alphaSq_eq_of_span_eq (μ : Θ → ι → ℝ) {R R' : ℕ} {v : Fin R → (ι → Bool) → ℝ}
    {v' : Fin R' → (ι → Bool) → ℝ} (hv : NullOrthonormal v) (hv' : NullOrthonormal v')
    (hspan : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range v')) (θ : Θ) :
    alphaSq μ v θ = alphaSq μ v' θ := by
  have h := lev_alphaSq_isGreatest μ hv' θ
  rw [← hspan] at h
  exact (lev_alphaSq_isGreatest μ hv θ).unique h

end GwExponent.Algebra

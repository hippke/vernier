-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDeg
import GwExponent.Algebra.SpineSpread

/-!
# SPINE2 Thm 2.5 / Thm 5.1, finite form, no multilinearity (package `SpYThm`)

Source: SPINE2.md Thm 2.5 and Thm 5.1 (finite part). Any circuit of size `s` and formal degree `≤ Dmax`, `σ > 0`,
`(c, K)`-spread, window `24 ≤ jlo ≤ jhi` with the tails (L), (U) and (N_X) (`nXSum i0 C Dmax j ≤ N σ/√(j!)`) on the
window. Labels generic (frame `C0 h^{2k}` for `k ≥ 8`, `∑ μ² ≤ h²`). Conclusion (explicit):
`1 < 4 K s C0 ∑_{jlo ≤ j ≤ jhi} tyB Dmax d_j S · d_j / τ_j`, `τ_j = tauJ c (jhi - jlo + 1) N h j d_j`,
i.e. SPINE2's `s ≥ N/(4 K C0 ∑ Ty_j d_j/τ_j)` with `Ty_j ≤ tyB` (the label count `N = |Θ|` is inside `C0`, as in
part Spine; restored in the chirp instance). No multilinearity, no degree window, no colour coding.
Proof plan. Exactly `spine_size_bound` (SpineThm, proved) with `spy_degree` in place of `spine_degree`: per-degree
sets for `W = jhi - jlo + 1`, union over the window (`card_biUnion_le_real`), pointwise split of `|shift|` into the
low tail, the window and the high tail (`mlExt_eq_sum_degPart`), `|f_j| ≤ cσ/(8W)` off the union for `W` degrees,
then `spread_mass_lower` (SpineSpread) and the mass bound (`Finset.mul_sum`, rearrangement as in SpineThm).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `eθ` is monotone in its argument (SpYThm copy of the SpineThm helper, which is private there). -/
private lemma spyThm_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` is additive (SpYThm copy). -/
private lemma spyThm_eθ_add (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

/-- The average of a nonnegative constant is at most that constant (SpYThm copy). -/
private lemma spyThm_eθ_const_le {k : ℝ} (hk : 0 ≤ k) : eθ (fun _ : Θ => k) ≤ k := by
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Θ : ℝ) = 0
  · rw [h, div_zero]; exact hk
  · rw [mul_div_cancel_left₀ _ h]

theorem spy_size_bound (μ : Θ → ι → ℝ) {h C0 c K N : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ k, 8 ≤ k → FrameBound μ k (C0 * h ^ (2 * k))) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (i0 : ι) (C : Circuit ι) {Dmax : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dmax)
    (S : ℕ) (hS : 1 ≤ S) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hNX : ∀ j ∈ Icc jlo jhi,
      nXSum i0 C Dmax j ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
  -- window length and its positivity
  have hjlo_le : (jlo : ℝ) ≤ jhi := by exact_mod_cast hlh
  have hWpos : 0 < (jhi : ℝ) - jlo + 1 := by linarith
  have hσ0 : 0 ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  -- per-degree exceptional sets from `spy_degree`
  have hdeg' : ∀ j ∈ Icc jlo jhi, ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ *
        ((tyB Dmax (dSp j) S : ℝ) * (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j))) ∧
      ∀ θ ∉ E, |degPart (cubeFn C) j (μ θ)| ≤
        c * Real.sqrt (nullVar (cubeFn C)) / (8 * ((jhi : ℝ) - jlo + 1)) := by
    intro j hj
    have hj24 : 24 ≤ j := le_trans hlo (Finset.mem_Icc.1 hj).1
    exact spy_degree μ hh hμ hC0 hF hc hWpos hN i0 C hdeg S hS hj24 (hNX j hj)
  choose! E hEcard hEoff using hdeg'
  -- the union of the degree sets
  have hEcard_all : (((Icc jlo jhi).biUnion E).card : ℝ) ≤ Fintype.card Θ *
      ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) *
        (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) := by
    rw [Finset.mul_sum]
    exact card_biUnion_le_real (Icc jlo jhi) E _ hEcard
  -- the window has exactly `W` integers
  have hcardR : ((Icc jlo jhi).card : ℝ) = (jhi : ℝ) - jlo + 1 := by
    rw [Nat.card_Icc]
    have hle : jlo ≤ jhi + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  -- pointwise bound off the union: the window part is at most `c σ / 8`
  have hpt : ∀ θ, (if θ ∈ (Icc jlo jhi).biUnion E then (0 : ℝ) else |shift μ (cubeFn C) θ|) ≤
      (∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) +
        c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    intro θ
    have hX : 0 ≤ ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hZ : 0 ≤ ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hK' : 0 ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
      have := mul_nonneg hc.le hσ0
      positivity
    split_ifs with hθ
    · linarith
    · have hθE : ∀ j ∈ Icc jlo jhi, θ ∉ E j := fun j hj h =>
        hθ (Finset.mem_biUnion.2 ⟨j, hj, h⟩)
      have hWsum : ∑ j ∈ Icc jlo jhi, |degPart (cubeFn C) j (μ θ)| ≤
          c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
        calc ∑ j ∈ Icc jlo jhi, |degPart (cubeFn C) j (μ θ)|
            ≤ ∑ j ∈ Icc jlo jhi, c * Real.sqrt (nullVar (cubeFn C)) / (8 * ((jhi : ℝ) - jlo + 1)) :=
              Finset.sum_le_sum fun j hj => hEoff j hj θ (hθE j hj)
          _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
              rw [Finset.sum_const, nsmul_eq_mul, hcardR]
              field_simp
      -- cover `Icc 1 |ι|` by the three ranges
      have hcov : Icc 1 (Fintype.card ι) ⊆ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι) := by
        intro j hj
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
        omega
      have hdisj1 : Disjoint (Ico 1 jlo) (Icc jlo jhi) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
        omega
      have hdisj2 : Disjoint (Ico 1 jlo ∪ Icc jlo jhi) (Ioc jhi (Fintype.card ι)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      have hsplit : ∑ j ∈ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| =
          (∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Icc jlo jhi, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hle : ∑ j ∈ Icc 1 (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| ≤
          ∑ j ∈ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun j _ _ => abs_nonneg _
      have habs := Finset.abs_sum_le_sum_abs (fun j => degPart (cubeFn C) j (μ θ)) (Icc 1 (Fintype.card ι))
      rw [shift_eq_sum_degPart]
      linarith
  -- so `E_θ` of the off-union part is at most `3 c σ / 8`
  have hoff : eθ (fun θ => if θ ∈ (Icc jlo jhi).biUnion E then (0 : ℝ) else |shift μ (cubeFn C) θ|)
      ≤ 3 * c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    have e1 : eθ (fun θ => (∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) +
          c * Real.sqrt (nullVar (cubeFn C)) / 8)
        = eθ (fun θ => (∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|)) +
          eθ (fun _ : Θ => c * Real.sqrt (nullVar (cubeFn C)) / 8) :=
      spyThm_eθ_add _ _
    have e2 := spyThm_eθ_const_le (Θ := Θ) (k := c * Real.sqrt (nullVar (cubeFn C)) / 8) (by
      have := mul_nonneg hc.le hσ0
      positivity)
    have e3 := spyThm_eθ_add (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|)
      (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|)
    have e4 := spyThm_eθ_mono hpt
    rw [e1] at e4
    rw [e3] at e4
    have hX := hL
    have hZ := hU
    linarith
  -- Markov-type step: the union carries mass at least `1 / (4K)`
  have hspread := spread_mass_lower μ (cubeFn C) hc hK hσ hsp ((Icc jlo jhi).biUnion E) hoff
  have hΘ : (0 : ℝ) < Fintype.card Θ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · exfalso
      have h00 : (((Icc jlo jhi).biUnion E).card : ℝ) / Fintype.card Θ = 0 := by
        rw [h0]; simp
      rw [h00] at hspread
      linarith
    · exact_mod_cast h0
  have hratio : (((Icc jlo jhi).biUnion E).card : ℝ) / Fintype.card Θ ≤
      ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) *
        (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) := by
    rw [div_le_iff₀ hΘ]
    linarith [hEcard_all]
  -- rewrite the mass sum in the statement's form
  have hsumeq : ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) *
        (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j))
      = (C.size : ℝ) * C0 * ∑ j ∈ Icc jlo jhi,
          (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfin : 4 * K * ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) *
        (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j))
      = 4 * K * C.size * C0 * ∑ j ∈ Icc jlo jhi,
          (tyB Dmax (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
    rw [hsumeq]
    ring
  have h4 : 4 * K * (((Icc jlo jhi).biUnion E).card / Fintype.card Θ : ℝ) ≤
      4 * K * ∑ j ∈ Icc jlo jhi, (tyB Dmax (dSp j) S : ℝ) *
        (dSp j * C.size * C0 / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  linarith

end GwExponent.Algebra

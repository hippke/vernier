-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Erlang

/-!
# The noncentral chi-square law with 4 degrees of freedom and a monotone lower bound of its tail

`ncx2 λ` is the Poisson(λ/2) mixture of the central chi-square laws with `4 + 2j` degrees of freedom
(`= chi2 (j+1)` in the indexing of `Erlang.lean`). This is the standard representation of the
noncentral chi-square law with 4 degrees of freedom and noncentrality `λ` (law of `‖Z + μ‖²`,
`Z ~ N(0, I₄)`, `‖μ‖² = λ`), e.g. Johnson, Kotz & Balakrishnan, Continuous Univariate Distributions
vol. 2, eq. (29.2); here it is the definition.

Tail: `Q t λ = Σ_j p_j(λ/2) S_j(t)`, `p_j(μ) = e^{-μ} μ^j/j!`, `S_j(t) = chiSf (j+1) t`.
Lower bound (truncated Abel form, monotone in `λ` by construction):
`Bnd J t λ = S_0(t) + Σ_{j<J} (S_{j+1}(t) - S_j(t)) (1 - chiSf j λ)`, and
`chiSf j λ = Σ_{i ≤ j} p_i(λ/2) = P(Poisson(λ/2) ≤ j)`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- Poisson weights `p_j(μ) = e^{-μ} μ^j / j!`. -/
def poisW (μ : ℝ) (j : ℕ) : ℝ := exp (-μ) * μ ^ j / (j.factorial : ℝ)

lemma poisW_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) : 0 ≤ poisW μ j := by
  unfold poisW; positivity

lemma hasSum_poisW (μ : ℝ) : HasSum (poisW μ) 1 := by
  have h0 : HasSum (fun n : ℕ => μ ^ n / (n.factorial : ℝ)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp μ
  have h := h0.mul_left (exp (-μ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  convert h using 1
  funext j
  simp only [poisW]
  ring

lemma summable_poisW (μ : ℝ) : Summable (poisW μ) := (hasSum_poisW μ).summable

lemma tsum_poisW (μ : ℝ) : ∑' j, poisW μ j = 1 := (hasSum_poisW μ).tsum_eq

/-- `P(Poisson(λ/2) ≤ j) = chiSf j λ`. -/
lemma chiSf_eq_sum_poisW (j : ℕ) (lam : ℝ) :
    chiSf j lam = ∑ i ∈ Finset.range (j + 1), poisW (lam / 2) i := by
  simp only [chiSf, tailPoly, Finset.mul_sum, poisW]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The noncentral chi-square law with 4 degrees of freedom and noncentrality `λ ≥ 0`. -/
def ncx2 (lam : ℝ≥0) : Measure ℝ :=
  Measure.sum (fun j : ℕ => ENNReal.ofReal (poisW ((lam : ℝ) / 2) j) • chi2 (j + 1))

instance (lam : ℝ≥0) : IsProbabilityMeasure (ncx2 lam) := by
  constructor
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  rw [ncx2, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poisW_nonneg hμ) (summable_poisW _), tsum_poisW,
    ENNReal.ofReal_one]

/-- The tail of `ncx2 λ` as a real series. -/
def Qtail (t : ℝ) (lam : ℝ) : ℝ := ∑' j, poisW (lam / 2) j * chiSf (j + 1) t

lemma summable_tail_terms {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    Summable (fun j => poisW (lam / 2) j * chiSf (j + 1) t) := by
  have hμ : 0 ≤ lam / 2 := by positivity
  refine (summable_poisW (lam / 2)).of_nonneg_of_le
    (fun j => mul_nonneg (poisW_nonneg hμ j) (chiSf_nonneg _ ht)) (fun j => ?_)
  have hS : chiSf (j + 1) t ≤ 1 := by
    have := chiSf_antitoneOn (j + 1) (Set.mem_Ici.2 le_rfl) (show t ∈ Ici 0 from ht) ht
    rwa [chiSf_zero_right] at this
  calc poisW (lam / 2) j * chiSf (j + 1) t ≤ poisW (lam / 2) j * 1 :=
        mul_le_mul_of_nonneg_left hS (poisW_nonneg hμ j)
    _ = poisW (lam / 2) j := mul_one _

/-- **Tail of the noncentral law** as the Poisson series. -/
theorem ncx2_Ioi (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ncx2 lam (Ioi t) = ENNReal.ofReal (Qtail t lam) := by
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  rw [ncx2, Measure.sum_apply _ measurableSet_Ioi, Qtail,
    ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (poisW_nonneg hμ j) (chiSf_nonneg _ ht))
      (summable_tail_terms ht lam.2)]
  refine tsum_congr fun j => ?_
  rw [smul_apply, chi2_Ioi _ ht, smul_eq_mul,
    ENNReal.ofReal_mul (poisW_nonneg hμ j)]

/-- Monotone lower bound (truncated Abel form). -/
def Bnd (J : ℕ) (t lam : ℝ) : ℝ :=
  chiSf 1 t + ∑ j ∈ Finset.range J, (chiSf (j + 2) t - chiSf (j + 1) t) * (1 - chiSf j lam)

/-- Abel identity: `Bnd J = Σ_{j<J} p_j S_j + S_J (1 - Σ_{j<J} p_j)`. -/
lemma Bnd_eq (J : ℕ) (t lam : ℝ) :
    Bnd J t lam = ∑ j ∈ Finset.range J, poisW (lam / 2) j * chiSf (j + 1) t
      + chiSf (J + 1) t * (1 - ∑ j ∈ Finset.range J, poisW (lam / 2) j) := by
  induction J with
  | zero => simp [Bnd]
  | succ J ih =>
    simp only [show J + 1 + 1 = J + 2 from rfl]
    have h1 : Bnd (J + 1) t lam = Bnd J t lam
        + (chiSf (J + 2) t - chiSf (J + 1) t) * (1 - chiSf J lam) := by
      simp only [Bnd]; rw [Finset.sum_range_succ]; ring
    rw [h1, ih, chiSf_eq_sum_poisW J lam]
    simp only [Finset.sum_range_succ]
    ring

/-- **The lower bound**: `Bnd J t λ ≤ Q(t; λ)` for `t, λ ≥ 0`. -/
theorem Bnd_le_Qtail (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    Bnd J t lam ≤ Qtail t lam := by
  have hμ : 0 ≤ lam / 2 := by positivity
  have hSmono : Monotone (fun j : ℕ => chiSf (j + 1) t) :=
    fun a b hab => chiSf_mono_index ht (by omega)
  have hS1 : ∀ k : ℕ, chiSf k t ≤ 1 := by
    intro k
    have := chiSf_antitoneOn k (Set.mem_Ici.2 le_rfl) (show t ∈ Ici 0 from ht) ht
    rwa [chiSf_zero_right] at this
  have hsum1 : Summable (fun j => poisW (lam / 2) j * chiSf (min j J + 1) t) := by
    refine (summable_poisW (lam / 2)).of_nonneg_of_le
      (fun j => mul_nonneg (poisW_nonneg hμ j) (chiSf_nonneg _ ht)) (fun j => ?_)
    calc poisW (lam / 2) j * chiSf (min j J + 1) t ≤ poisW (lam / 2) j * 1 :=
          mul_le_mul_of_nonneg_left (hS1 _) (poisW_nonneg hμ j)
      _ = poisW (lam / 2) j := mul_one _
  have hle : ∑' j, poisW (lam / 2) j * chiSf (min j J + 1) t ≤ Qtail t lam := by
    refine hsum1.tsum_le_tsum (fun j => ?_) (summable_tail_terms ht hlam)
    exact mul_le_mul_of_nonneg_left (hSmono (min_le_left j J)) (poisW_nonneg hμ j)
  have heq : ∑' j, poisW (lam / 2) j * chiSf (min j J + 1) t = Bnd J t lam := by
    rw [Bnd_eq, ← hsum1.sum_add_tsum_nat_add J]
    have h2 : ∑ j ∈ Finset.range J, poisW (lam / 2) j * chiSf (min j J + 1) t =
        ∑ j ∈ Finset.range J, poisW (lam / 2) j * chiSf (j + 1) t := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [min_eq_left (le_of_lt (Finset.mem_range.1 hj))]
    have h3 : ∑' i, poisW (lam / 2) (i + J) * chiSf (min (i + J) J + 1) t =
        chiSf (J + 1) t * ∑' i, poisW (lam / 2) (i + J) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [min_eq_right (Nat.le_add_left J i)]
      ring
    have h4 : ∑' i, poisW (lam / 2) (i + J) = 1 - ∑ j ∈ Finset.range J, poisW (lam / 2) j := by
      have := (summable_poisW (lam / 2)).sum_add_tsum_nat_add J
      rw [tsum_poisW] at this
      linarith
    rw [h2, h3, h4]
  linarith

/-- `Bnd J t` is non-decreasing in `λ` on `[0, ∞)`. -/
theorem Bnd_monotoneOn (J : ℕ) {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (Bnd J t) (Ici 0) := by
  intro a ha b hb hab
  unfold Bnd
  have key : ∀ j ∈ Finset.range J, (chiSf (j + 2) t - chiSf (j + 1) t) * (1 - chiSf j a) ≤
      (chiSf (j + 2) t - chiSf (j + 1) t) * (1 - chiSf j b) := by
    intro j _
    have hd : 0 ≤ chiSf (j + 2) t - chiSf (j + 1) t :=
      sub_nonneg.2 (chiSf_mono_index ht (show j + 1 ≤ j + 2 by omega))
    have h2 : chiSf j b ≤ chiSf j a := chiSf_antitoneOn j ha hb hab
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h2 1) hd
  linarith [Finset.sum_le_sum key]

end GwQ1

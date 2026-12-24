-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcGate

/-!
# Part Lc: cross-correlation with signed weights is a symmetric quadratic threshold test (package `LcCross`)

Paper Appendix C: "threshold tests `xᵀAx ≥ η` with arbitrary real symmetric `A`, as in cross-correlation with signed
weights" (`Algebra.za_twelve_symmetric`); Sect. 3.3: PyStoch's zero-drift inter-detector cross term (folded onto one
sidereal day: a weighted sum of products of the two detectors' data, again of this form).
The cross statistic of the detector coordinate blocks `I₁`, `I₂` with weights `W` is
`lcCrossStat I₁ I₂ W x = ∑_{i ∈ I₁} ∑_{j ∈ I₂} W i j xᵢ xⱼ = xᵀ (lcCrossMat I₁ I₂ W) x`.

Statements:
* `lc_crossMat_isHermitian`: `lcCrossMat I₁ I₂ W` is symmetric.
* `lc_qf_crossMat`: `qf (lcCrossMat I₁ I₂ W) x = lcCrossStat I₁ I₂ W x`.
* `lc_trace_crossMat`: for disjoint blocks, `trace (lcCrossMat I₁ I₂ W) = 0` (the noise mean of a cross term is 0).
* `lc_crossMat_ne_zero`: for disjoint blocks and some `W i j ≠ 0` with `i ∈ I₁`, `j ∈ I₂`, the matrix is nonzero.
* `lc_cross_gate`: then for every threshold `η ∈ ℝ` there is a symmetric gate `g : XqGate d` (the class of
  `za_twelve_symmetric`) with `g.Pass 0 x ↔ η ≤ lcCrossStat I₁ I₂ W x` and `trace g.A = 0`.

Proof plans.
* `lc_crossMat_isHermitian`: `Matrix.IsHermitian.ext` (over `ℝ`, `star` is trivial: `star_trivial`), entries are
  symmetric by swapping the two `if` terms (`add_comm`).
* `lc_qf_crossMat`: unfold `qf`, `lcCrossMat`, `lcCrossStat`; split the sum (`add_div`, `Finset.sum_add_distrib`,
  `Finset.mul_sum`); the second half equals the first after `Finset.sum_comm`; each half is
  `(1/2) ∑_{i ∈ I₁} ∑_{j ∈ I₂} W i j xᵢ xⱼ` (`Finset.sum_ite`, `Finset.sum_filter`, `ite_and`, `Finset.filter_mem_eq_inter`,
  `Finset.univ_inter`); `ring`.
* `lc_trace_crossMat`: diagonal entries: `i ∈ I₁ ∧ i ∈ I₂` is false (`Finset.disjoint_left`), so both `if` are `0`.
* `lc_crossMat_ne_zero`: the entry `(i, j)` equals `W i j / 2 ≠ 0` (the second `if` needs `j ∈ I₁`, false by
  disjointness); `congrFun` on `= 0`.
* `lc_cross_gate`: `σ := √(frob2 A) > 0` (`lc_frob2_pos`); `g := ⟨σ⁻¹ • A, η / σ, symm (IsHermitian.smul or
  `Matrix.IsHermitian` of a real scalar multiple), frob = 1 (as in `lc_gate_of_psd`)⟩`;
  `XqGate.Pass`: `η/σ ≤ σ⁻¹ qf A x - σ⁻¹ · 0 ↔ η ≤ qf A x` (`Matrix.trace_smul`, `lc_trace_crossMat`, `div_le_iff₀`),
  then `lc_qf_crossMat`.
-/

open GwExponent GwExponent.Algebra

namespace GwPaper.Lc

private lemma lcc_S1 {d : ℕ} (I₁ I₂ : Finset (Fin d)) (W : Fin d → Fin d → ℝ) (x : Sp d) :
    ∑ i, ∑ j, x i * (if i ∈ I₁ ∧ j ∈ I₂ then W i j else 0) * x j = lcCrossStat I₁ I₂ W x := by
  classical
  unfold lcCrossStat
  have h1 : ∀ i : Fin d, ∑ j, x i * (if i ∈ I₁ ∧ j ∈ I₂ then W i j else 0) * x j
      = if i ∈ I₁ then ∑ j ∈ I₂, W i j * x i * x j else 0 := by
    intro i
    by_cases hi : i ∈ I₁
    · simp only [hi, true_and, ite_true]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ I₂)]
      have : Finset.univ.filter (fun j => j ∈ I₂) = I₂ := by ext j; simp
      rw [this]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ I₂),
          x i * (if j ∈ I₂ then W i j else 0) * x j = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have := (Finset.mem_filter.mp hj).2; simp [this])
      rw [h0, add_zero]
      exact Finset.sum_congr rfl (fun j hj => by simp only [hj, ite_true]; ring)
    · simp [hi]
  simp only [h1]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ I₁)]
  have : Finset.univ.filter (fun i => i ∈ I₁) = I₁ := by ext j; simp
  rw [this]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ I₁),
      (if i ∈ I₁ then ∑ j ∈ I₂, W i j * x i * x j else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      have := (Finset.mem_filter.mp hi).2; simp [this])
  rw [h0, add_zero]
  exact Finset.sum_congr rfl (fun i hi => by simp [hi])

theorem lc_crossMat_isHermitian {d : ℕ} (I₁ I₂ : Finset (Fin d)) (W : Fin d → Fin d → ℝ) :
    (lcCrossMat I₁ I₂ W).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun i j => ?_)
  simp only [lcCrossMat, star_trivial]
  rw [add_comm]

theorem lc_qf_crossMat {d : ℕ} (I₁ I₂ : Finset (Fin d)) (W : Fin d → Fin d → ℝ) (x : Sp d) :
    qf (lcCrossMat I₁ I₂ W) x = lcCrossStat I₁ I₂ W x := by
  classical
  have hS := lcc_S1 I₁ I₂ W x
  have hS2 : ∑ i, ∑ j, x i * (if j ∈ I₁ ∧ i ∈ I₂ then W j i else 0) * x j = lcCrossStat I₁ I₂ W x := by
    rw [← hS, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  unfold qf lcCrossMat
  have : ∀ i j, x i * (((if i ∈ I₁ ∧ j ∈ I₂ then W i j else 0) + (if j ∈ I₁ ∧ i ∈ I₂ then W j i else 0)) / 2) * x j
      = (x i * (if i ∈ I₁ ∧ j ∈ I₂ then W i j else 0) * x j
        + x i * (if j ∈ I₁ ∧ i ∈ I₂ then W j i else 0) * x j) / 2 := by
    intro i j; ring
  simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hS, hS2]; ring

theorem lc_trace_crossMat {d : ℕ} {I₁ I₂ : Finset (Fin d)} (hdisj : Disjoint I₁ I₂) (W : Fin d → Fin d → ℝ) :
    (lcCrossMat I₁ I₂ W).trace = 0 := by
  unfold Matrix.trace
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h : ¬ (i ∈ I₁ ∧ i ∈ I₂) := fun h => Finset.disjoint_left.mp hdisj h.1 h.2
  simp [Matrix.diag, lcCrossMat, h]

theorem lc_crossMat_ne_zero {d : ℕ} {I₁ I₂ : Finset (Fin d)} (hdisj : Disjoint I₁ I₂) {W : Fin d → Fin d → ℝ}
    (hW : ∃ i ∈ I₁, ∃ j ∈ I₂, W i j ≠ 0) : lcCrossMat I₁ I₂ W ≠ 0 := by
  obtain ⟨i, hi, j, hj, hne⟩ := hW
  intro h0
  have h := congrFun (congrFun h0 i) j
  have h2 : ¬ (j ∈ I₁ ∧ i ∈ I₂) := fun h => Finset.disjoint_left.mp hdisj h.1 hj
  simp [lcCrossMat, hi, hj, h2] at h
  exact hne h

theorem lc_cross_gate {d : ℕ} {I₁ I₂ : Finset (Fin d)} (hdisj : Disjoint I₁ I₂) {W : Fin d → Fin d → ℝ}
    (hW : ∃ i ∈ I₁, ∃ j ∈ I₂, W i j ≠ 0) (η : ℝ) :
    ∃ g : XqGate d, (∀ x, g.Pass 0 x ↔ η ≤ lcCrossStat I₁ I₂ W x) ∧ g.A.trace = 0 := by
  set A := lcCrossMat I₁ I₂ W with hAdef
  have hne : A ≠ 0 := lc_crossMat_ne_zero hdisj hW
  have hf := lc_frob2_pos hne
  set σ := Real.sqrt (frob2 A) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hf
  have hqf : ∀ x, qf (σ⁻¹ • A) x = σ⁻¹ * qf A x := by
    intro x
    unfold qf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Matrix.smul_apply]; ring
  have htr : A.trace = 0 := lc_trace_crossMat hdisj W
  have hsymm : (σ⁻¹ • A).IsHermitian := by
    have := lc_crossMat_isHermitian I₁ I₂ W
    rw [Matrix.IsHermitian] at this ⊢
    rw [Matrix.conjTranspose_smul, this]
    simp [hAdef]
  refine ⟨⟨σ⁻¹ • A, η / σ, hsymm, ?_⟩, ?_, ?_⟩
  · unfold frob2
    have : ∀ i j, (σ⁻¹ • A) i j ^ 2 = σ⁻¹ ^ 2 * A i j ^ 2 := by
      intro i j; simp [Matrix.smul_apply, mul_pow]
    simp only [this, ← Finset.mul_sum]
    have h2 : σ ^ 2 = frob2 A := Real.sq_sqrt hf.le
    unfold frob2 at h2 hf
    rw [inv_pow, h2]
    exact inv_mul_cancel₀ hf.ne'
  · intro x
    simp only [XqGate.Pass, XqGate.score, hqf, Matrix.trace_smul, htr, smul_eq_mul, mul_zero, sub_zero]
    rw [lc_qf_crossMat, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hσpos]
  · simp [Matrix.trace_smul, htr]

end GwPaper.Lc

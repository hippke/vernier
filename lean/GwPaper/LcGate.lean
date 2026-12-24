-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: F-statistic-type statistics with thresholds above the noise mean are gates (package `LcGate`)

Coherent F-statistics (projection of the data on the span of the amplitude-parameter templates), semicoherent sums
of segment F-statistics, StackSlide / PowerFlux sums of powers: all are `x ↦ ∑ᵣ ⟪uᵣ, x⟫² = xᵀ (∑ᵣ uᵣuᵣᵀ) x`
(`lcRank1Sum`), positive semidefinite forms with noise mean `E₀ xᵀAx = tr A = ∑ᵣ ‖uᵣ‖²`.

Statements:
* `lc_rank1Sum_posSemidef`: `(lcRank1Sum u).PosSemidef`.
* `lc_qf_rank1Sum`: `qf (lcRank1Sum u) x = ∑ᵣ ⟪uᵣ, x⟫²`.
* `lc_trace_rank1Sum`: `(lcRank1Sum u).trace = ∑ᵣ ‖uᵣ‖²`.
* `lc_rank1Sum_ne_zero`: `lcRank1Sum u ≠ 0` if some `uᵣ ≠ 0`.
* `lc_frob2_pos`: `A ≠ 0 → 0 < frob2 A`.
* `lc_gate_of_psd`: for `A ⪰ 0`, `A ≠ 0` and a threshold `η ≥ tr A`, there is a gate `g` (normalised `A/‖A‖_F`,
  `b = (η - tr A)/‖A‖_F ≥ 0`) with `g.Pass 0 x ↔ η ≤ xᵀ A x` and response `sᵀ (g.A) s = sᵀ A s / ‖A‖_F`.
* `lc_fstat_gate`: the threshold test `η ≤ ∑ᵣ ⟪uᵣ, x⟫²` with `η ≥ ∑ᵣ ‖uᵣ‖²` (and some `uᵣ ≠ 0`) is a gate.

Proof plans.
* `lc_qf_rank1Sum`: unfold `qf`, `lcRank1Sum`; `Finset.mul_sum`, `Finset.sum_comm`; `⟪u, x⟫ = ∑ᵢ u i * x i`
  (`EuclideanSpace.inner_eq_star_dotProduct` / `PiLp.inner_apply`, `RCLike.inner_apply`, `conj_trivial`); `sq`, `ring`.
* `lc_rank1Sum_posSemidef`: `lcRank1Sum u = Bᵀ * B` with `B : Matrix (Fin m) (Fin d) ℝ := fun r i => u r i`
  (`Matrix.mul_apply`), then `Matrix.posSemidef_conjTranspose_mul_self` (`conjTranspose = transpose` over `ℝ`:
  `Matrix.conjTranspose_eq_transpose_of_trivial`).
* `lc_trace_rank1Sum`: `Matrix.trace`, `Finset.sum_comm`, `EuclideanSpace.norm_eq`, `Real.sq_sqrt` (sum of squares).
* `lc_rank1Sum_ne_zero`: trace `= ∑ ‖uᵣ‖² > 0` (`Finset.sum_pos'`, `norm_pos_iff`), and trace of `0` is `0`.
* `lc_frob2_pos`: some entry `A i j ≠ 0` (`Matrix.ext`/`funext` contrapositive), `Finset.sum_pos'` twice with `sq_nonneg`
  and `pow_pos`/`sq_pos_of_ne_zero`.
* `lc_gate_of_psd`: `σ := √(frob2 A) > 0`; `g.A := σ⁻¹ • A` (`Matrix.PosSemidef.smul` with `0 ≤ σ⁻¹`),
  `frob2 (σ⁻¹ • A) = σ⁻² frob2 A = 1` (`Matrix.smul_apply`, `mul_pow`, `Finset.mul_sum`, `Real.sq_sqrt`),
  `g.b := (η - tr A)/σ ≥ 0` (`div_nonneg`). `qf (σ⁻¹ • A) x = σ⁻¹ qf A x` (unfold, `Finset.mul_sum`, `ring`),
  `trace (σ⁻¹ • A) = σ⁻¹ tr A` (`Matrix.trace_smul`); `Gate.Pass`: `(η - tr A)/σ ≤ σ⁻¹ qf A x - σ⁻¹ tr A ↔ η ≤ qf A x`
  (`div_le_iff₀`, `mul_comm`, `sub_le_sub_iff_right`); `response g s = qf (σ⁻¹ • A) s`.
* `lc_fstat_gate`: `lc_gate_of_psd` with `lc_rank1Sum_posSemidef`, `lc_rank1Sum_ne_zero`, `lc_trace_rank1Sum`,
  `lc_qf_rank1Sum`.
-/

open GwExponent

namespace GwPaper.Lc

private lemma lcg_inner (d : ℕ) (u x : Sp d) : inner ℝ u x = ∑ i, u i * x i := by
  simp [PiLp.inner_apply, mul_comm]

theorem lc_qf_rank1Sum {d m : ℕ} (u : Fin m → Sp d) (x : Sp d) :
    qf (lcRank1Sum u) x = ∑ r, (inner ℝ (u r) x) ^ 2 := by
  unfold qf lcRank1Sum
  simp only [lcg_inner, sq, Finset.sum_mul_sum]
  have : ∀ i j, x i * (∑ r, u r i * u r j) * x j = ∑ r, (u r i * x i) * (u r j * x j) := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  simp only [this]
  calc ∑ i, ∑ j, ∑ r, (u r i * x i) * (u r j * x j)
      = ∑ i, ∑ r, ∑ j, (u r i * x i) * (u r j * x j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem lc_rank1Sum_posSemidef {d m : ℕ} (u : Fin m → Sp d) : (lcRank1Sum u).PosSemidef := by
  have h : lcRank1Sum u = Matrix.conjTranspose (Matrix.of fun (r : Fin m) (i : Fin d) => u r i) *
      (Matrix.of fun (r : Fin m) (i : Fin d) => u r i) := by
    ext i j
    simp [lcRank1Sum, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem lc_trace_rank1Sum {d m : ℕ} (u : Fin m → Sp d) : (lcRank1Sum u).trace = ∑ r, ‖u r‖ ^ 2 := by
  have : (lcRank1Sum u).trace = ∑ i, ∑ r, u r i * u r i := by
    simp [Matrix.trace, Matrix.diag, lcRank1Sum]
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [sq]

theorem lc_rank1Sum_ne_zero {d m : ℕ} (u : Fin m → Sp d) (h : ∃ r, u r ≠ 0) : lcRank1Sum u ≠ 0 := by
  intro h0
  have ht := lc_trace_rank1Sum u
  rw [h0] at ht
  obtain ⟨r, hr⟩ := h
  have hpos : 0 < ∑ r, ‖u r‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨r, Finset.mem_univ _, by positivity⟩
  simp at ht
  linarith

theorem lc_frob2_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ 0) : 0 < frob2 A := by
  have : ∃ i j, A i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA (by ext i j; simpa using hc i j)
  obtain ⟨i, j, hij⟩ := this
  unfold frob2
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩

theorem lc_gate_of_psd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) (hne : A ≠ 0) (η : ℝ)
    (hη : A.trace ≤ η) :
    ∃ g : Gate d, (∀ x, g.Pass 0 x ↔ η ≤ qf A x) ∧ ∀ s, response g s = qf A s / Real.sqrt (frob2 A) := by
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
  refine ⟨⟨σ⁻¹ • A, (η - A.trace) / σ, hA.smul (inv_nonneg.mpr hσpos.le), ?_,
    div_nonneg (sub_nonneg.mpr hη) hσpos.le⟩, ?_, ?_⟩
  · unfold frob2
    have : ∀ i j, (σ⁻¹ • A) i j ^ 2 = σ⁻¹ ^ 2 * A i j ^ 2 := by
      intro i j; simp [Matrix.smul_apply, mul_pow]
    simp only [this, ← Finset.mul_sum]
    have h2 : σ ^ 2 = frob2 A := Real.sq_sqrt hf.le
    unfold frob2 at h2 hf
    rw [inv_pow, h2]
    exact inv_mul_cancel₀ hf.ne'
  · intro x
    simp only [Gate.Pass, Gate.score, hqf, Matrix.trace_smul, smul_eq_mul, sub_zero]
    rw [← mul_sub, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hσpos]
    constructor <;> intro h <;> linarith
  · intro s
    simp only [response, hqf]
    rw [div_eq_inv_mul]

theorem lc_fstat_gate {d m : ℕ} (u : Fin m → Sp d) (h : ∃ r, u r ≠ 0) (η : ℝ) (hη : ∑ r, ‖u r‖ ^ 2 ≤ η) :
    ∃ g : Gate d, ∀ x, g.Pass 0 x ↔ η ≤ ∑ r, (inner ℝ (u r) x) ^ 2 := by
  obtain ⟨g, hg, -⟩ := lc_gate_of_psd (lcRank1Sum u) (lc_rank1Sum_posSemidef u)
    (lc_rank1Sum_ne_zero u h) η (by rw [lc_trace_rank1Sum]; exact hη)
  exact ⟨g, fun x => by rw [hg, lc_qf_rank1Sum]⟩

end GwPaper.Lc

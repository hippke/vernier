-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXMoment
import GwExponent.Algebra.SpXMomCum
import GwExponent.Algebra.SpXPolar
import GwExponent.Algebra.SpXHomog
import GwExponent.Algebra.CircCube
import GwExponent.Algebra.Walsh

/-!
# Cumulant-pattern expansion of the cube response (SPINE2 Lemma 2.2) (package `SpXExpand`)

For any circuit `C` (arbitrary output, reuse, cancellation) with `totalDegree (toPoly C) ≤ Dtop`, every degree `j`
and every `μ : ι → ℝ`:
`f_j(μ) = ∑_{D ≤ Dtop} (1/D!) ∑_{patterns P on [D], deg P = j} κ_P Λ_P(P_D)(μ)`   (`patSum`, SpXDefs),
with `f = cubeFn C`, `f_j = degPart f j`. Tested numerically: `spx_numerics/test_patterns.py` (12 random
non-multilinear polynomials, formal degree 6, error `≤ 6e-15`).

Proof plan.
1. `mlExt_eq_patterns`: `mlExt (cubeFn C) μ = expect (prodLaw μ) (cubeFn C)` (def), `cubeFn_eq_eval` (CircCube),
   `p = ∑_{D ≤ Dtop} homogeneousComponent D p` (`MvPolynomial.sum_homogeneousComponent` plus vanishing above
   `totalDegree`: `homogeneousComponent_eq_zero`), `tEval_polTensor_any` (SpXPolar) to replace each
   `eval (sgn ∘ x) p_D` by `tEval (P_D) (sgn ∘ x) / D!`; expand `tEval`, exchange `expect` with the finite sums
   (`expect` is linear: `Finset.sum_comm`, `Finset.mul_sum`), `expect_prodLaw_word` (SpXMoment), `momcum` (SpXMomCum),
   exchange the sums over words and patterns (`Finset.sum_comm`) to get `patLam`.
2. `degPart_eq_patSum`: `mlExt_eq_sum_degPart` (Walsh) on the left, regroup the right side by `patDeg`
   (`Finset.sum_fiberwise_of_maps_to` with `patDeg P ≤ D ≤ Dtop`: `patDeg ≤` total block size `= D`, by induction
   on `patsN` using `admE ⊆ range (|B|+1)`). Then `homog_parts_eq` with `M = max (card ι) Dtop + 1`, `F = degPart`,
   `G j = patSum C Dtop j` (homogeneity: `spx_degPart_smul`, `patLam_smul`). For `j ≥ M` both sides are `0`
   (`powersetCard_eq_empty`, empty filter).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pattern on a set `s` (with any fuel `n`) has degree at most `|s|`: each block `B` contributes `e ≤ |B|`
(`admE b ⊆ range (b + 1)`), and the blocks partition `s`. -/
private theorem patDeg_le_card_aux : ∀ (n : ℕ) {D : ℕ} (s : Finset (Fin D)) (P : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → patDeg P ≤ s.card
  | 0, D, s, P, hP => by
    simp only [patsN] at hP
    split_ifs at hP with hs
    · rw [Finset.mem_singleton] at hP
      subst hP
      subst hs
      simp [patDeg]
    · simp at hP
  | n + 1, D, s, P, hP => by
    by_cases h : s.Nonempty
    · rw [patsN, dif_pos h] at hP
      obtain ⟨B, hB, hP⟩ := Finset.mem_biUnion.1 hP
      obtain ⟨e, he, hP⟩ := Finset.mem_biUnion.1 hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
      have hBs : B ⊆ s := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
      have he' : e ≤ B.card := by
        simp only [admE, Finset.mem_filter, Finset.mem_range] at he
        omega
      have hQ' := patDeg_le_card_aux n (s \ B) Q hQ
      have hcard : (s \ B).card + B.card = s.card := Finset.card_sdiff_add_card_eq_card hBs
      have hdeg : patDeg ((B, e) :: Q) = e + patDeg Q := by simp [patDeg]
      rw [hdeg]
      omega
    · rw [patsN, dif_neg h] at hP
      rw [Finset.mem_singleton] at hP
      subst hP
      simp [patDeg]

/-- Every pattern of `patsFrom univ` on `Fin D` has degree at most `D`. -/
theorem patDeg_le {D : ℕ} {P : List (Finset (Fin D) × ℕ)} (hP : P ∈ patsFrom (univ : Finset (Fin D))) :
    patDeg P ≤ D := by
  have h := patDeg_le_card_aux _ (univ : Finset (Fin D)) P hP
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- A polynomial of total degree `≤ Dtop` is the sum of its homogeneous components of degrees `≤ Dtop`. -/
private lemma sum_hc_range (p : MvPolynomial ι ℝ) {Dtop : ℕ} (h : p.totalDegree ≤ Dtop) :
    ∑ D ∈ range (Dtop + 1), MvPolynomial.homogeneousComponent D p = p := by
  calc ∑ D ∈ range (Dtop + 1), MvPolynomial.homogeneousComponent D p
      = ∑ D ∈ range (p.totalDegree + 1), MvPolynomial.homogeneousComponent D p := by
        have hle : p.totalDegree + 1 ≤ Dtop + 1 := by omega
        refine (Finset.sum_subset (Finset.range_mono hle) ?_).symm
        intro D _ hD
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range, not_lt] at hD
        omega
    _ = p := MvPolynomial.sum_homogeneousComponent p

theorem mlExt_eq_patterns (C : Circuit ι) {Dtop : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dtop) (μ : ι → ℝ) :
    mlExt (cubeFn C) μ = ∑ D ∈ range (Dtop + 1), (1 / (D.factorial : ℝ)) *
      ∑ P ∈ patsFrom (univ : Finset (Fin D)), patKap P * patLam P (polTensor C D) μ := by
  -- the circuit's real evaluation as a sum over degrees of coefficient tensors
  have hcube : ∀ x : ι → Bool, cubeFn C x = ∑ D ∈ range (Dtop + 1), (1 / (D.factorial : ℝ)) *
      ∑ w : Fin D → ι, polTensor C D w * ∏ a, sgn (x (w a)) := by
    intro x
    rw [cubeFn_eq_eval]
    conv_lhs => rw [← sum_hc_range (toPoly C) hdeg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have h := tEval_polTensor_any C D (fun i => sgn (x i))
    simp only [tEval] at h
    rw [h]
    have hfac : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero D)
    field_simp
  -- the moment of a word, expanded over the patterns
  have hL : ∀ D : ℕ, ∑ w : Fin D → ι, polTensor C D w * momW μ univ w =
      ∑ P ∈ patsFrom (univ : Finset (Fin D)), patKap P * patLam P (polTensor C D) μ := by
    intro D
    simp only [fun w => (momcum μ w univ).symm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold patLam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  unfold mlExt GwExponent.Streaming.expect
  have hswap : ∑ x : ι → Bool, prodLaw μ x * cubeFn C x = ∑ D ∈ range (Dtop + 1), ∑ x : ι → Bool,
      prodLaw μ x * ((1 / (D.factorial : ℝ)) * ∑ w : Fin D → ι, polTensor C D w * ∏ a, sgn (x (w a))) := by
    simp only [hcube, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← hL D, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← expect_prodLaw_word μ w]
  unfold GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Summing the pattern expansion over all degrees: `mlExt` is the sum of `patSum` over `j ≤ Dtop`. -/
private lemma mlExt_eq_sum_patSum (C : Circuit ι) {Dtop : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dtop) (μ : ι → ℝ) :
    mlExt (cubeFn C) μ = ∑ k ∈ range (Dtop + 1), patSum C Dtop k μ := by
  rw [mlExt_eq_patterns C hdeg μ]
  unfold patSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine (Finset.sum_fiberwise_of_maps_to (s := patsFrom (univ : Finset (Fin D)))
    (t := range (Dtop + 1)) (g := patDeg) ?_ _).symm
  intro P hP
  have h1 := patDeg_le hP
  have h2 := Finset.mem_range.1 hD
  exact Finset.mem_range.2 (by omega)

/-- `patSum` vanishes in degrees above `Dtop`: a pattern at formal degree `D ≤ Dtop` has `patDeg ≤ Dtop`. -/
private lemma patSum_eq_zero_of_gt (C : Circuit ι) {Dtop j : ℕ} (hj : Dtop < j) (μ : ι → ℝ) :
    patSum C Dtop j μ = 0 := by
  unfold patSum
  refine Finset.sum_eq_zero fun D hD => ?_
  have hD' : D < Dtop + 1 := Finset.mem_range.1 hD
  rw [Finset.sum_eq_zero (fun P hP => ?_), mul_zero]
  have h1 := patDeg_le (Finset.mem_filter.1 hP).1
  have h2 := (Finset.mem_filter.1 hP).2
  omega

/-- `patSum` is homogeneous of degree `j` in `μ`. -/
private lemma patSum_smul (C : Circuit ι) (Dtop j : ℕ) (t : ℝ) (μ : ι → ℝ) :
    patSum C Dtop j (t • μ) = t ^ j * patSum C Dtop j μ := by
  unfold patSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have hin : ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j),
      patKap P * patLam P (polTensor C D) (t • μ) = t ^ j *
      ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j),
        patKap P * patLam P (polTensor C D) μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [patLam_smul, (Finset.mem_filter.1 hP).2]
    ring
  rw [hin]
  ring

/-- **SPINE2 Lemma 2.2** (pattern expansion), degree by degree. -/
theorem degPart_eq_patSum (C : Circuit ι) {Dtop : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dtop) (j : ℕ)
    (μ : ι → ℝ) : degPart (cubeFn C) j μ = patSum C Dtop j μ := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (Fintype.card ι) Dtop + 1 := ⟨_, rfl⟩
  have hM1 : Fintype.card ι < M := by
    have := le_max_left (Fintype.card ι) Dtop
    omega
  have hM2 : Dtop < M := by
    have := le_max_right (Fintype.card ι) Dtop
    omega
  -- both sides of the degree sum agree at every point
  have hsum : ∀ y : ι → ℝ, ∑ k ∈ range M, degPart (cubeFn C) k y = ∑ k ∈ range M, patSum C Dtop k y := by
    intro y
    have h1 : ∑ k ∈ range M, degPart (cubeFn C) k y = mlExt (cubeFn C) y := by
      rw [mlExt_eq_sum_degPart]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      exact degPart_eq_zero_of_gt _ (by simp only [Finset.mem_range, not_lt] at hk; omega) y
    have h2 : ∑ k ∈ range M, patSum C Dtop k y = mlExt (cubeFn C) y := by
      rw [mlExt_eq_sum_patSum C hdeg y]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      exact patSum_eq_zero_of_gt C (by simp only [Finset.mem_range, not_lt] at hk; omega) y
    rw [h1, h2]
  by_cases hj : j < M
  · exact homog_parts_eq M (fun k y => degPart (cubeFn C) k y) (fun k y => patSum C Dtop k y)
      (fun k t y => spx_degPart_smul _ k t y) (fun k t y => patSum_smul C Dtop k t y) hsum j hj μ
  · rw [degPart_eq_zero_of_gt _ (by omega) μ, patSum_eq_zero_of_gt C (by omega) μ]

end GwExponent.Algebra

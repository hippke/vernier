-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: Gram determinants of the faces and the metric volumes

`det(U_JᵀU_J) = det(V_Jᵀ g V_J)`, `g = Mw Mwᵀ` (`g₀₀ = π²T²/3`, `g₁₁ = π²T⁴/180`, `g₂₂ = π²T⁶/4032`,
`g₀₂ = π²T⁴/120`, `g₀₁ = g₁₂ = 0`). Values: `Σ_{facets} vol·√Gram = 2.88115e18`,
`Σ_{edges} = 3.38692e11`, interior `|det Mw| · vol = volgK` exactly.

## Proof plan
* `ch_g`: `chMw * chMwᵀ` entrywise (`Matrix.mul_apply`, `Fin.sum_univ_three`, `Real.sq_sqrt`, `field_simp`).
* `ch_gram_pos`: `det(UᵀU) > 0` iff the columns of `U = Mwᵀ V` are independent; `Mw` is invertible
  (`det Mw = π³T⁶/(360√105) ≠ 0`) and the face tangents are independent (distinct unit-vector supports); use
  `Matrix.det_conjTranspose_mul_self`-type positivity, or compute the 27 Gram determinants explicitly (they are the
  same closed forms as below) and `positivity`.
* `ch_faceDim_cases`: `faceDim J = card {i | J i = 1} ≤ 3`, and `= 3 ↔ J = chJint` (`Fintype.card_subtype`, `decide` over
  the 27 values of `J`).
* `ch_volg_int`: `|det Mw| = π³T⁶/(360√105)`, `√13608000 = 360√105`; unfold `volgK`, `sqrtDetG`, `chFaceVolR`.
* `ch_facet_sum`, `ch_edge_sum`: enumerate the faces of the given dimension (`Finset.filter` over `Fin 3 → Fin 3`,
  `decide`), Gram determinants of 2×2 / 1×1 matrices from `ch_g` and `faceTan`, square roots bounded with
  `Real.sqrt_le_sqrt`/`Real.sqrt_le'` against rational upper bounds, `norm_num [Tspan, tauSD, fLo, fHi]` with
  `Real.pi_lt_d6`-type bounds for `π`.
* `ch_vertex_count`: eight faces with all `J i ≠ 1`, each `chFaceVolR = 1`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem chgn_Tspan_pos : 0 < Tspan := by unfold Tspan; norm_num




theorem chgn_det_Mw : chMw.det =
    π * Tspan / Real.sqrt 3 * (π * Tspan ^ 2 / (6 * Real.sqrt 5)) * (π * Tspan ^ 3 / (60 * Real.sqrt 7)) := by
  rw [Matrix.det_fin_three]; simp [chMw]

theorem chgn_det_Mw_pos : 0 < chMw.det := by
  rw [chgn_det_Mw]; have := chgn_Tspan_pos; positivity

theorem chgn_tan_free (J : Face) (i j : Fin 3) (hi : J i = 1) :
    faceTan J j i = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [faceTan]

theorem chgn_V_apply (J : Face) (v : FreeIdx J → ℝ) (i : FreeIdx J) : (chV J).mulVec v i.1 = v i := by
  unfold chV Matrix.mulVec dotProduct
  simp only [chgn_tan_free J i.1 _ i.2]
  have : ∀ x : FreeIdx J, ((if x.1 = i.1 then (1:ℝ) else 0) * v x) = if x = i then v i else 0 := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · have : x.1 ≠ i.1 := fun h' => h (Subtype.ext h')
      simp [h, this]
  simp only [this]
  simp

theorem chgn_V_inj (J : Face) : Function.Injective (chV J).mulVec := by
  intro v w h
  funext i
  have := congrFun h i.1
  rw [chgn_V_apply, chgn_V_apply] at this
  exact this

theorem ch_gram_pos (J : Face) : 0 < chGram J := by
  have hinj : Function.Injective (chU J).mulVec := by
    unfold chU
    intro v w h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    exact chgn_V_inj J (Matrix.mulVec_injective_of_det_ne_zero (by
      rw [Matrix.det_transpose]; exact chgn_det_Mw_pos.ne') h)
  have := Matrix.PosDef.conjTranspose_mul_self (chU J) hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_pos

theorem ch_faceDim_le (J : Face) : faceDim J ≤ 3 := by
  revert J; decide +kernel

theorem ch_faceDim_three (J : Face) (h : faceDim J = 3) : J = chJint := by
  revert J; decide +kernel

theorem ch_faceVolR_nonneg (J : Face) : 0 ≤ chFaceVolR J := by
  unfold chFaceVolR
  split_ifs <;> norm_num [fLo, fHi, tauSD]

theorem chgn_sqrt : Real.sqrt 13608000 = 360 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h5 := Real.mul_self_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h7 := Real.mul_self_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  calc (13608000:ℝ) = 360 * 360 * (√3 * √3) * (√5 * √5) * (√7 * √7) := by rw [h3, h5, h7]; norm_num
    _ = _ := by ring

theorem ch_volg_int : |chMw.det| * chFaceVolR chJint = volgK := by
  rw [abs_of_pos chgn_det_Mw_pos, chgn_det_Mw, volgK, sqrtDetG, chgn_sqrt]
  have hJ : chFaceVolR chJint = 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) := by
    simp [chFaceVolR, chJint]
  rw [hJ]
  have := chgn_Tspan_pos
  have h3 : (0:ℝ) < √3 := by positivity
  have h5 : (0:ℝ) < √5 := by positivity
  have h7 : (0:ℝ) < √7 := by positivity
  have : tauSD ≠ 0 := by unfold tauSD; norm_num
  field_simp
  ring



theorem chgn_g : chMw * chMwᵀ = !![π ^ 2 * Tspan ^ 2 / 3, 0, π ^ 2 * Tspan ^ 4 / 120;
    0, π ^ 2 * Tspan ^ 4 / 180, 0; π ^ 2 * Tspan ^ 4 / 120, 0, π ^ 2 * Tspan ^ 6 / 4032] := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h7 := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have h3p : (0:ℝ) < √3 := by positivity
  have h5p : (0:ℝ) < √5 := by positivity
  have h7p : (0:ℝ) < √7 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, chMw] <;> field_simp <;> (try rw [h3]) <;> (try rw [h5]) <;> (try rw [h7]) <;> ring_nf <;> (try simp [h3, h5, h7]) <;> ring

theorem chgn_gram_eq (J : Face) : (chU J)ᵀ * chU J = (chV J)ᵀ * (chMw * chMwᵀ) * chV J := by
  simp [chU, Matrix.transpose_mul, Matrix.mul_assoc]

def chgnE (J : Face) (a b : Fin 3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, faceTan J a k * (chMw * chMwᵀ) k l * faceTan J b l

theorem chgn_entry (J : Face) (x y : FreeIdx J) : ((chU J)ᵀ * chU J) x y = chgnE J x.1 y.1 := by
  rw [chgn_gram_eq]
  simp [Matrix.mul_apply, chgnE, chV, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]


theorem chgn_det2 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (a b : ι) (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) : A.det = A a a * A b b - A a b * A b a := by
  let e : Fin 2 ≃ ι := Equiv.ofBijective ![a, b] (by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro c
      rcases hall c with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩)
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  rfl

theorem chgn_det1 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (a : ι)
    (hall : ∀ c, c = a) : A.det = A a a := by
  let e : Fin 1 ≃ ι := Equiv.ofBijective ![a] (by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro c
      exact ⟨0, by simp [hall c]⟩)
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  simp only [Matrix.submatrix_apply]
  rfl

theorem chgn_gram2 (J : Face) (a b : Fin 3) (ha : J a = 1) (hb : J b = 1) (hab : a ≠ b)
    (hall : ∀ c, J c = 1 → c = a ∨ c = b) :
    chGram J = chgnE J a a * chgnE J b b - chgnE J a b * chgnE J b a := by
  unfold chGram
  rw [chgn_det2 _ ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab) (fun c => by simpa [Subtype.ext_iff] using hall c.1 c.2)]
  simp only [chgn_entry]

theorem chgn_gram1 (J : Face) (a : Fin 3) (ha : J a = 1) (hall : ∀ c, J c = 1 → c = a) :
    chGram J = chgnE J a a := by
  unfold chGram
  rw [chgn_det1 _ ⟨a, ha⟩ (fun c => by simpa [Subtype.ext_iff] using hall c.1 c.2)]
  simp only [chgn_entry]


theorem chgn_sqrt_le {G q y : ℝ} (k : ℕ) (hG : G = π ^ (2 * k) * q) (hq : 0 ≤ q)
    (hy : q * (3141593 / 1000000 : ℝ) ^ (2 * k) ≤ y ^ 2) (hy0 : 0 ≤ y) : Real.sqrt G ≤ y := by
  refine Real.sqrt_le_iff.2 ⟨hy0, ?_⟩
  rw [hG]
  refine le_trans ?_ hy
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le ?_ _) hq
  have := Real.pi_lt_d6
  norm_num at this ⊢
  linarith

theorem chgn_gram_011 : chGram ![0, 1, 1] = π ^ 4 * (9383634446080339683416419049423664001843200000000000000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram2 _ 1 2 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_011 : chFaceVolR ![0, 1, 1] * Real.sqrt (chGram ![0, 1, 1]) ≤ 639900776 := by
  have h := chgn_sqrt_le 2 chgn_gram_011 (by norm_num) (by norm_num) (by norm_num) (y := 361356908084450081128556249206612667)
  calc _ ≤ chFaceVolR ![0, 1, 1] * 361356908084450081128556249206612667 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 639900776 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_101 : chGram ![1, 0, 1] = π ^ 4 * (2599398162438267245589965697817298998394880000000000000000000000 / 200882143 : ℝ) := by
  rw [chgn_gram2 _ 0 2 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_101 : chFaceVolR ![1, 0, 1] * Real.sqrt (chGram ![1, 0, 1]) ≤ 1841090243985194 := by
  have h := chgn_sqrt_le 2 chgn_gram_101 (by norm_num) (by norm_num) (by norm_num) (y := 35503043010688749369522831136)
  calc _ ≤ chFaceVolR ![1, 0, 1] * 35503043010688749369522831136 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1841090243985194 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_110 : chGram ![1, 1, 0] = π ^ 4 * (1821570069849967583192678400000000000000000 : ℝ) := by
  rw [chgn_gram2 _ 0 1 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_110 : chFaceVolR ![1, 1, 0] * Real.sqrt (chGram ![1, 1, 0]) ≤ 1438732926143439027 := by
  have h := chgn_sqrt_le 2 chgn_gram_110 (by norm_num) (by norm_num) (by norm_num) (y := 13320569170271322160773)
  calc _ ≤ chFaceVolR ![1, 1, 0] * 13320569170271322160773 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1438732926143439027 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_112 : chGram ![1, 1, 2] = π ^ 4 * (10501020418434238664666108761461630802329600000000000000000 / 5764805053753207 : ℝ) := by
  rw [chgn_gram2 _ 0 1 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_112 : chFaceVolR ![1, 1, 2] * Real.sqrt (chGram ![1, 1, 2]) ≤ 1438734575321858433 := by
  have h := chgn_sqrt_le 2 chgn_gram_112 (by norm_num) (by norm_num) (by norm_num) (y := 13320584439258922731748)
  calc _ ≤ chFaceVolR ![1, 1, 2] * 13320584439258922731748 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1438734575321858433 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_121 : chGram ![1, 2, 1] = π ^ 4 * (90579329174093029322980197736120320000000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram2 _ 0 2 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_121 : chFaceVolR ![1, 2, 1] * Real.sqrt (chGram ![1, 2, 1]) ≤ 1841089364657125 := by
  have h := chgn_sqrt_le 2 chgn_gram_121 (by norm_num) (by norm_num) (by norm_num) (y := 35503026053984765349876559654)
  calc _ ≤ chFaceVolR ![1, 2, 1] * 35503026053984765349876559654 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1841089364657125 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_211 : chGram ![2, 1, 1] = π ^ 4 * (9383634446080339683416419049423664001843200000000000000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram2 _ 1 2 (by decide) (by decide) (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_211 : chFaceVolR ![2, 1, 1] * Real.sqrt (chGram ![2, 1, 1]) ≤ 3599441860955 := by
  have h := chgn_sqrt_le 2 chgn_gram_211 (by norm_num) (by norm_num) (by norm_num) (y := 361356908084450081128556249206612667)
  calc _ ≤ chFaceVolR ![2, 1, 1] * 361356908084450081128556249206612667 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 3599441860955 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_001 : chGram ![0, 0, 1] = π ^ 2 * (1707721940484344609243136000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram1 _ 2 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_001 : chFaceVolR ![0, 0, 1] * Real.sqrt (chGram ![0, 0, 1]) ≤ 1431 := by
  have h := chgn_sqrt_le 1 chgn_gram_001 (by norm_num) (by norm_num) (by norm_num) (y := 1551706143784033138060)
  calc _ ≤ chFaceVolR ![0, 0, 1] * 1551706143784033138060 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1431 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_010 : chGram ![0, 1, 0] = π ^ 2 * (5494825722868531200000000000 : ℝ) := by
  rw [chgn_gram1 _ 1 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_010 : chFaceVolR ![0, 1, 0] * Real.sqrt (chGram ![0, 1, 0]) ≤ 447239 := by
  have h := chgn_sqrt_le 1 chgn_gram_010 (by norm_num) (by norm_num) (by norm_num) (y := 232877152373217)
  calc _ ≤ chFaceVolR ![0, 1, 0] * 232877152373217 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 447239 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_012 : chGram ![0, 1, 2] = π ^ 2 * (5494825722868531200000000000 : ℝ) := by
  rw [chgn_gram1 _ 1 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_012 : chFaceVolR ![0, 1, 2] * Real.sqrt (chGram ![0, 1, 2]) ≤ 447239 := by
  have h := chgn_sqrt_le 1 chgn_gram_012 (by norm_num) (by norm_num) (by norm_num) (y := 232877152373217)
  calc _ ≤ chFaceVolR ![0, 1, 2] * 232877152373217 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 447239 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_021 : chGram ![0, 2, 1] = π ^ 2 * (1707721940484344609243136000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram1 _ 2 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_021 : chFaceVolR ![0, 2, 1] * Real.sqrt (chGram ![0, 2, 1]) ≤ 1431 := by
  have h := chgn_sqrt_le 1 chgn_gram_021 (by norm_num) (by norm_num) (by norm_num) (y := 1551706143784033138060)
  calc _ ≤ chFaceVolR ![0, 2, 1] * 1551706143784033138060 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 1431 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_100 : chGram ![1, 0, 0] = π ^ 2 * (9513390379481907200000 / 28697449 : ℝ) := by
  rw [chgn_gram1 _ 0 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_100 : chFaceVolR ![1, 0, 0] * Real.sqrt (chGram ![1, 0, 0]) ≤ 84655982240 := by
  have h := chgn_sqrt_le 1 chgn_gram_100 (by norm_num) (by norm_num) (by norm_num) (y := 57199988)
  calc _ ≤ chFaceVolR ![1, 0, 0] * 57199988 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 84655982240 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_102 : chGram ![1, 0, 2] = π ^ 2 * (154797044854887830982058201600000 / 466949209354009767 : ℝ) := by
  rw [chgn_gram1 _ 0 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_102 : chFaceVolR ![1, 0, 2] * Real.sqrt (chGram ![1, 0, 2]) ≤ 84656078440 := by
  have h := chgn_sqrt_le 1 chgn_gram_102 (by norm_num) (by norm_num) (by norm_num) (y := 57200053)
  calc _ ≤ chFaceVolR ![1, 0, 2] * 57200053 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 84656078440 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_120 : chGram ![1, 2, 0] = π ^ 2 * (331506432000000 : ℝ) := by
  rw [chgn_gram1 _ 0 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_120 : chFaceVolR ![1, 2, 0] * Real.sqrt (chGram ![1, 2, 0]) ≤ 84655976320 := by
  have h := chgn_sqrt_le 1 chgn_gram_120 (by norm_num) (by norm_num) (by norm_num) (y := 57199984)
  calc _ ≤ chFaceVolR ![1, 2, 0] * 57199984 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 84655976320 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_122 : chGram ![1, 2, 2] = π ^ 2 * (154797021196358025140266048000000 / 466949209354009767 : ℝ) := by
  rw [chgn_gram1 _ 0 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_122 : chFaceVolR ![1, 2, 2] * Real.sqrt (chGram ![1, 2, 2]) ≤ 84656072520 := by
  have h := chgn_sqrt_le 1 chgn_gram_122 (by norm_num) (by norm_num) (by norm_num) (y := 57200049)
  calc _ ≤ chFaceVolR ![1, 2, 2] * 57200049 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 84656072520 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_201 : chGram ![2, 0, 1] = π ^ 2 * (1707721940484344609243136000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram1 _ 2 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_201 : chFaceVolR ![2, 0, 1] * Real.sqrt (chGram ![2, 0, 1]) ≤ 107309 := by
  have h := chgn_sqrt_le 1 chgn_gram_201 (by norm_num) (by norm_num) (by norm_num) (y := 1551706143784033138060)
  calc _ ≤ chFaceVolR ![2, 0, 1] * 1551706143784033138060 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 107309 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_210 : chGram ![2, 1, 0] = π ^ 2 * (5494825722868531200000000000 : ℝ) := by
  rw [chgn_gram1 _ 1 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_210 : chFaceVolR ![2, 1, 0] * Real.sqrt (chGram ![2, 1, 0]) ≤ 33542872 := by
  have h := chgn_sqrt_le 1 chgn_gram_210 (by norm_num) (by norm_num) (by norm_num) (y := 232877152373217)
  calc _ ≤ chFaceVolR ![2, 1, 0] * 232877152373217 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 33542872 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_212 : chGram ![2, 1, 2] = π ^ 2 * (5494825722868531200000000000 : ℝ) := by
  rw [chgn_gram1 _ 1 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_212 : chFaceVolR ![2, 1, 2] * Real.sqrt (chGram ![2, 1, 2]) ≤ 33542872 := by
  have h := chgn_sqrt_le 1 chgn_gram_212 (by norm_num) (by norm_num) (by norm_num) (y := 232877152373217)
  calc _ ≤ chFaceVolR ![2, 1, 2] * 232877152373217 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 33542872 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem chgn_gram_221 : chGram ![2, 2, 1] = π ^ 2 * (1707721940484344609243136000000000000000000 / 7 : ℝ) := by
  rw [chgn_gram1 _ 2 (by decide) (by decide)]
  simp [chgnE, Fin.sum_univ_three, faceTan, chgn_g]
  norm_num [Tspan, tauSD]
  ring

theorem chgn_term_221 : chFaceVolR ![2, 2, 1] * Real.sqrt (chGram ![2, 2, 1]) ≤ 107309 := by
  have h := chgn_sqrt_le 1 chgn_gram_221 (by norm_num) (by norm_num) (by norm_num) (y := 1551706143784033138060)
  calc _ ≤ chFaceVolR ![2, 2, 1] * 1551706143784033138060 := mul_le_mul_of_nonneg_left h (ch_faceVolR_nonneg _)
    _ ≤ 107309 := by simp [chFaceVolR, fLo, fHi, tauSD]; norm_num

theorem ch_facet_sum :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 2), chFaceVolR J * Real.sqrt (chGram J) ≤
      28812 / 10000 * 10 ^ 18 := by
  rw [show Finset.univ.filter (fun J : Face => faceDim J = 2) = ({![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]} : Finset Face) by decide +kernel]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith [chgn_term_011, chgn_term_101, chgn_term_110, chgn_term_112, chgn_term_121, chgn_term_211]

theorem ch_edge_sum :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 1), chFaceVolR J * Real.sqrt (chGram J) ≤
      3387 / 10 * 10 ^ 9 := by
  rw [show Finset.univ.filter (fun J : Face => faceDim J = 1) = ({![0, 0, 1], ![0, 1, 0], ![0, 1, 2], ![0, 2, 1], ![1, 0, 0], ![1, 0, 2], ![1, 2, 0], ![1, 2, 2], ![2, 0, 1], ![2, 1, 0], ![2, 1, 2], ![2, 2, 1]} : Finset Face) by decide +kernel]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith [chgn_term_001, chgn_term_010, chgn_term_012, chgn_term_021, chgn_term_100, chgn_term_102, chgn_term_120, chgn_term_122, chgn_term_201, chgn_term_210, chgn_term_212, chgn_term_221]

theorem ch_vertex_count : ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 0), chFaceVolR J = 8 := by
  rw [show Finset.univ.filter (fun J : Face => faceDim J = 0) = ({![0, 0, 0], ![0, 0, 2], ![0, 2, 0], ![0, 2, 2], ![2, 0, 0], ![2, 0, 2], ![2, 2, 0], ![2, 2, 2]} : Finset Face) by decide +kernel]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [chFaceVolR]
  norm_num

end GwPaper.Cr

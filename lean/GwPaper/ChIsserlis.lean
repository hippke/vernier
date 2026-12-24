-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChGaussMom
import GwPaper.ChIntHad

/-!
# Ch: the exact Gaussian moment `E Π e_i` (U7 Lemma T3(i))

`E Π_i (r - a_i - R_i/r) = r³ + K₁ r + K₂/r - 27/r³` with `K₁ = κ - 9`, `K₂ = 27 - 3κ - 2 Σ B_{ik}B_{jk}`
(`κ = Σ_{i<j} Cov(a_i,a_j)`, `B = Cov(a, q)`; numerically `-11.031768`, `33.083291`, U7).

## Proof plan
Write `R_i = Q_i + C_i`, `Q_i = q_i²`, `C_i = c_i² + d_i²` (`c_i = Σ_a p_{ai} c_a`). The `C_i` depend on components
2, 3 of `ξ'` only, `(a, q)` on component 0: independent blocks (product measure). The `C_i` are iid with `E C_i = 2`
(`chRot` orthogonal ⇒ `(c_i)`, `(d_i)` are iid `N(0,1)`: `ch_gm2`, `ch_gm4`, `ch_gm6_orth` with `ch_rot_orth`).
1. `E Π_i (f_i - C_i/r) = Σ_{S ⊆ {0,1,2}} (-2/r)^{|S|} E Π_{i ∉ S} f_i`, `f_i = r - a_i - Q_i/r`.
2. With `A = chCa`, `B = chCaq`, `E q_i q_j = δ_ij` (orthonormal columns of `chRot`):
   `E f_i = r - 1/r`; `E f_i f_j = r² - 2 + A_ij + 1/r²` (`i ≠ j`); `E f_0 f_1 f_2 = r³ + (κ - 3) r +
   (3 - κ - 2ΣBB)/r - 1/r³`, from `E a_i = E a_i a_j a_k = E a_i Q_j = E a_i Q_j Q_k = 0` (odd: `ch_gm_neg`),
   `E a_i a_j = A_ij` (`ch_gm2`), `E a_i a_j Q_k = A_ij + 2 B_ik B_jk` (`ch_gm4`), `E Q_i Q_j = 1` (`i ≠ j`),
   `E Q_0 Q_1 Q_2 = 1` (`ch_gm6_orth`).
3. Sum: `r³ + (κ - 9) r + (27 - 3κ - 2ΣBB)/r - 27/r³` (`field_simp`, `ring`).
`a_i = Σ_j chAlpha i j ξ'(0,j)` and `q_i = Σ_a chRot a i ξ'(0, chI3 a)` are linear forms in the six coordinates
`ξ'(0, ·)`, so `ch_gm*` apply after pushing `chStd Noise'` to `chStd (Fin 6)` (marginal of a product measure).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private instance chisProb (ι : Type*) [Fintype ι] : IsProbabilityMeasure (chStd ι) := by
  unfold chStd; infer_instance

/-- polynomial-growth closure: all finite Lp norms. -/
private def chisGP (F : (Noise' → ℝ) → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp F q (chStd Noise')

private lemma chisGP_const (c : ℝ) : chisGP (fun _ => c) := fun _ _ => memLp_const c

private lemma chisGP_coord (p : Noise') : chisGP (fun ξ => ξ p) := by
  intro q hq
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (p := q.toNNReal))
  have hmp : MeasurePreserving (fun ξ : Noise' → ℝ => ξ p) (chStd Noise') (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Noise' => gaussianReal 0 1) p
  have := h.comp_measurePreserving hmp
  simpa [ENNReal.coe_toNNReal hq] using this

private lemma chisGP_add {F G : (Noise' → ℝ) → ℝ} (hF : chisGP F) (hG : chisGP G) :
    chisGP (fun ξ => F ξ + G ξ) := fun q hq => (hF q hq).add (hG q hq)

private lemma chisGP_neg {F : (Noise' → ℝ) → ℝ} (hF : chisGP F) : chisGP (fun ξ => -F ξ) :=
  fun q hq => (hF q hq).neg

private lemma chisGP_sub {F G : (Noise' → ℝ) → ℝ} (hF : chisGP F) (hG : chisGP G) :
    chisGP (fun ξ => F ξ - G ξ) := fun q hq => (hF q hq).sub (hG q hq)

private lemma chisGP_mul {F G : (Noise' → ℝ) → ℝ} (hF : chisGP F) (hG : chisGP G) :
    chisGP (fun ξ => F ξ * G ξ) := by
  intro q hq
  have h2 : (2 : ℝ≥0∞) * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hq
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := ⟨by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact (hF _ h2).fun_mul (hG _ h2)

private lemma chisGP_sum {κ : Type*} {s : Finset κ} {F : κ → (Noise' → ℝ) → ℝ}
    (hF : ∀ k ∈ s, chisGP (F k)) : chisGP (fun ξ => ∑ k ∈ s, F k ξ) := by
  intro q hq
  exact memLp_finsetSum s (fun k hk => hF k hk q hq)

private lemma chisGP.integrable {F : (Noise' → ℝ) → ℝ} (hF : chisGP F) : Integrable F (chStd Noise') :=
  memLp_one_iff_integrable.1 (hF 1 (by simp))


private def chisL (v : Noise' → ℝ) (ξ : Noise' → ℝ) : ℝ := ∑ p, v p * ξ p
private def chisBlk (m : Fin 4) (w : Fin 6 → ℝ) : Noise' → ℝ := fun p => if p.1 = m then w p.2 else 0
private def chisWq (i : Fin 3) : Fin 6 → ℝ := ![chRot 0 i, chRot 1 i, chRot 2 i, 0, 0, 0]
private def chisBm : Fin 3 → Fin 4 := ![0, 3, 2]
private def chisVA (i : Fin 3) : Noise' → ℝ := chisBlk 0 (chAlpha i)
private def chisVW (i m : Fin 3) : Noise' → ℝ := chisBlk (chisBm m) (chisWq i)

private lemma chisL_blk (m : Fin 4) (w : Fin 6 → ℝ) (ξ : Noise' → ℝ) :
    chisL (chisBlk m w) ξ = ∑ j, w j * ξ (m, j) := by
  unfold chisL chisBlk
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private lemma chisBlk_inner (m m' : Fin 4) (w w' : Fin 6 → ℝ) :
    ∑ p, chisBlk m w p * chisBlk m' w' p = if m = m' then ∑ j, w j * w' j else 0 := by
  unfold chisBlk
  rw [Fintype.sum_prod_type]
  by_cases h : m = m'
  · subst h
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
    by_cases ha : a = m <;> by_cases ha' : a = m' <;> simp_all

private lemma chisWq_orth (i k : Fin 3) : ∑ j, chisWq i j * chisWq k j = if i = k then 1 else 0 := by
  have h := congrFun (congrFun ch_rot_orth i) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
  simp only [chisWq, Fin.sum_univ_six]
  simp [h]

private lemma chisL_chAi (i : Fin 3) (ξ : Noise' → ℝ) : chAi i ξ = chisL (chisVA i) ξ := by
  simp [chAi, chXr, chisVA, chisL_blk]

private lemma chisL_chQi (i : Fin 3) (ξ : Noise' → ℝ) : chQi i ξ = chisL (chisVW i 0) ξ := by
  simp [chQi, chQ, chisVW, chisBm, chisL_blk, chisWq, Fin.sum_univ_six, Fin.sum_univ_three, chI3]

private lemma chisL_chCi (i : Fin 3) (ξ : Noise' → ℝ) : chCi i ξ = chisL (chisVW i 1) ξ := by
  simp [chCi, chCc, chisVW, chisBm, chisL_blk, chisWq, Fin.sum_univ_six, Fin.sum_univ_three, chI3]

private lemma chisL_chDi (i : Fin 3) (ξ : Noise' → ℝ) : chDi i ξ = chisL (chisVW i 2) ξ := by
  simp [chDi, chDd, chisVW, chisBm, chisL_blk, chisWq, Fin.sum_univ_six, Fin.sum_univ_three, chI3]


private lemma chI3_0 : chI3 0 = 0 := rfl
private lemma chI3_1 : chI3 1 = 1 := rfl
private lemma chI3_2 : chI3 2 = 2 := rfl

private abbrev chisX (i : Fin 3) (ξ : Noise' → ℝ) : ℝ := chisL (chisVA i) ξ
private abbrev chisT (i m : Fin 3) (ξ : Noise' → ℝ) : ℝ := chisL (chisVW i m) ξ
private def chisR (i : Fin 3) (ξ : Noise' → ℝ) : ℝ := ∑ m, chisT i m ξ ^ 2

private lemma chis_AA (i j : Fin 3) : ∑ p, chisVA i p * chisVA j p = chCa i j := by
  unfold chisVA; rw [chisBlk_inner]; simp [chCa]

private lemma chis_AW (i k m : Fin 3) :
    ∑ p, chisVA i p * chisVW k m p = if m = 0 then chCaq i k else 0 := by
  unfold chisVA chisVW; rw [chisBlk_inner]
  fin_cases m <;> simp [chisBm, chCaq, chisWq, Fin.sum_univ_six, Fin.sum_univ_three, chI3_0, chI3_1, chI3_2]

private lemma chis_WW (i j m m' : Fin 3) :
    ∑ p, chisVW i m p * chisVW j m' p = if (i = j ∧ m = m') then 1 else 0 := by
  unfold chisVW; rw [chisBlk_inner, chisWq_orth]
  fin_cases m <;> fin_cases m' <;> simp [chisBm]

private lemma chisL_neg (v : Noise' → ℝ) (ξ : Noise' → ℝ) : chisL v (-ξ) = - chisL v ξ := by
  simp [chisL, Finset.sum_neg_distrib]

private lemma chisGP_L (v : Noise' → ℝ) : chisGP (chisL v) :=
  chisGP_sum (fun p _ => chisGP_mul (chisGP_const _) (chisGP_coord p))

private lemma chisGP_pow2 {F : (Noise' → ℝ) → ℝ} (hF : chisGP F) : chisGP (fun ξ => F ξ ^ 2) := by
  simpa [sq] using chisGP_mul hF hF

private lemma chisGP_R (i : Fin 3) : chisGP (chisR i) :=
  chisGP_sum (fun _ _ => chisGP_pow2 (chisGP_L _))

local macro "chis_gp" : tactic => `(tactic| repeat (first
  | with_reducible apply chisGP_L | with_reducible apply chisGP_R | with_reducible apply chisGP_mul
  | with_reducible apply chisGP_add
  | with_reducible apply chisGP_sub | with_reducible apply chisGP_neg | with_reducible apply chisGP_pow2
  | (with_reducible apply chisGP_sum; intro _ _) | with_reducible apply chisGP_const))

local macro "chis_int" : tactic => `(tactic| (apply chisGP.integrable; chis_gp))

private lemma chis_m2 (u v : Noise' → ℝ) :
    ∫ ξ, chisL u ξ * chisL v ξ ∂(chStd Noise') = ∑ p, u p * v p := ch_gm2 u v

private lemma chis_m4 (u v w z : Noise' → ℝ) :
    ∫ ξ, chisL u ξ * chisL v ξ * chisL w ξ * chisL z ξ ∂(chStd Noise') =
      (∑ p, u p * v p) * (∑ p, w p * z p) + (∑ p, u p * w p) * (∑ p, v p * z p) +
        (∑ p, u p * z p) * (∑ p, v p * w p) := ch_gm4 u v w z

private lemma chis_E_T2 (i m : Fin 3) : ∫ ξ, chisT i m ξ ^ 2 ∂(chStd Noise') = 1 := by
  simp only [sq]
  rw [chis_m2, chis_WW]; simp

private lemma chis_E_R (i : Fin 3) : ∫ ξ, chisR i ξ ∂(chStd Noise') = 3 := by
  unfold chisR
  rw [integral_finsetSum]
  · simp [chis_E_T2]
  · intro m _; chis_int

private lemma chis_E_T22 (i j m m' : Fin 3) (hij : i ≠ j) :
    ∫ ξ, chisT i m ξ ^ 2 * chisT j m' ξ ^ 2 ∂(chStd Noise') = 1 := by
  have e : ∀ ξ : Noise' → ℝ, chisT i m ξ ^ 2 * chisT j m' ξ ^ 2 =
      chisL (chisVW i m) ξ * chisL (chisVW i m) ξ * chisL (chisVW j m') ξ * chisL (chisVW j m') ξ :=
    fun ξ => by ring
  simp_rw [e]
  rw [chis_m4]
  simp [chis_WW, hij]

private lemma chis_E_RR (i j : Fin 3) (hij : i ≠ j) :
    ∫ ξ, chisR i ξ * chisR j ξ ∂(chStd Noise') = 9 := by
  have e : ∀ ξ : Noise' → ℝ, chisR i ξ * chisR j ξ =
      ∑ m, ∑ m', chisT i m ξ ^ 2 * chisT j m' ξ ^ 2 := by
    intro ξ; simp only [chisR, Finset.sum_mul_sum]
  have h1 : ∀ m : Fin 3, ∫ ξ, ∑ m', chisT i m ξ ^ 2 * chisT j m' ξ ^ 2 ∂(chStd Noise') = 3 := by
    intro m
    rw [integral_finsetSum]
    · simp [chis_E_T22 i j m _ hij]
    · intro m' _; chis_int
  simp_rw [e]
  rw [integral_finsetSum]
  · simp [h1]; norm_num
  · intro m _; chis_int

private lemma chis_E_RRR :
    ∫ ξ, chisR 0 ξ * chisR 1 ξ * chisR 2 ξ ∂(chStd Noise') = 27 := by
  have e : ∀ ξ : Noise' → ℝ, chisR 0 ξ * chisR 1 ξ * chisR 2 ξ =
      ∑ m0, ∑ m1, ∑ m2, chisL (chisVW 0 m0) ξ ^ 2 * chisL (chisVW 1 m1) ξ ^ 2 * chisL (chisVW 2 m2) ξ ^ 2 := by
    intro ξ; simp only [chisR, Fin.sum_univ_three]; ring
  have h6 : ∀ m0 m1 m2 : Fin 3, ∫ ξ, chisL (chisVW 0 m0) ξ ^ 2 * chisL (chisVW 1 m1) ξ ^ 2 *
      chisL (chisVW 2 m2) ξ ^ 2 ∂(chStd Noise') = 1 := by
    intro m0 m1 m2
    refine ch_gm6_orth _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [chis_WW]
  have h2 : ∀ m0 m1 : Fin 3, ∫ ξ, ∑ m2, chisL (chisVW 0 m0) ξ ^ 2 * chisL (chisVW 1 m1) ξ ^ 2 *
      chisL (chisVW 2 m2) ξ ^ 2 ∂(chStd Noise') = 3 := by
    intro m0 m1
    rw [integral_finsetSum]
    · simp [h6]
    · intro m _; chis_int
  have h1 : ∀ m0 : Fin 3, ∫ ξ, ∑ m1, ∑ m2, chisL (chisVW 0 m0) ξ ^ 2 * chisL (chisVW 1 m1) ξ ^ 2 *
      chisL (chisVW 2 m2) ξ ^ 2 ∂(chStd Noise') = 9 := by
    intro m0
    rw [integral_finsetSum]
    · simp [h2]; norm_num
    · intro m _; chis_int
  simp_rw [e]
  rw [integral_finsetSum]
  · simp [h1]; norm_num
  · intro m _; chis_int

private lemma chis_E_XX (i j : Fin 3) :
    ∫ ξ, chisX i ξ * chisX j ξ ∂(chStd Noise') = chCa i j := by
  rw [chis_m2, chis_AA]

private lemma chis_E_XXR (i j k : Fin 3) :
    ∫ ξ, chisX i ξ * chisX j ξ * chisR k ξ ∂(chStd Noise') =
      3 * chCa i j + 2 * (chCaq i k * chCaq j k) := by
  have e : ∀ ξ : Noise' → ℝ, chisX i ξ * chisX j ξ * chisR k ξ =
      ∑ m, chisL (chisVA i) ξ * chisL (chisVA j) ξ * chisL (chisVW k m) ξ * chisL (chisVW k m) ξ := by
    intro ξ; simp only [chisR, Finset.mul_sum, sq, ← mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum]
  · simp only [chis_m4, chis_AA, chis_AW, chis_WW, Fin.sum_univ_three]
    simp
    ring
  · intro m _; chis_int


private lemma chis_Ei (i : Fin 3) (r : ℝ) (ξ : Noise' → ℝ) :
    chEi i r ξ = r - chisX i ξ - chisR i ξ * r⁻¹ := by
  simp [chEi, chRi, chisR, chisL_chAi, chisL_chQi, chisL_chCi, chisL_chDi, Fin.sum_univ_three,
    div_eq_mul_inv]

private lemma chis_X_neg (i : Fin 3) (ξ : Noise' → ℝ) : chisX i (-ξ) = - chisX i ξ := chisL_neg _ _

private lemma chis_R_neg (i : Fin 3) (ξ : Noise' → ℝ) : chisR i (-ξ) = chisR i ξ := by
  simp [chisR, chisL_neg]

theorem ch_isserlis_integrable (r : ℝ) : Integrable (fun ξ' => ∏ i, chEi i r ξ') (chStd Noise') := by
  have e : (fun ξ' : Noise' → ℝ => ∏ i, chEi i r ξ') = fun ξ =>
      (r - chisX 0 ξ - chisR 0 ξ * r⁻¹) * (r - chisX 1 ξ - chisR 1 ξ * r⁻¹) *
        (r - chisX 2 ξ - chisR 2 ξ * r⁻¹) := by
    ext ξ; simp only [Fin.prod_univ_three, chis_Ei]
  rw [e]; chis_int

theorem ch_isserlis {r : ℝ} (hr : 0 < r) :
    ∫ ξ', ∏ i, chEi i r ξ' ∂(chStd Noise') = r ^ 3 + chK1 * r + chK2 / r - 27 / r ^ 3 := by
  generalize hs : r⁻¹ = s
  have hrs : r * s = 1 := by rw [← hs]; exact mul_inv_cancel₀ hr.ne'
  set F : (Noise' → ℝ) → ℝ := fun ξ => ∏ i, chEi i r ξ with hFdef
  set G : (Noise' → ℝ) → ℝ := fun ξ =>
    (r - chisR 0 ξ * s) * (r - chisR 1 ξ * s) * (r - chisR 2 ξ * s) +
      chisX 0 ξ * chisX 1 ξ * (r - chisR 2 ξ * s) + chisX 0 ξ * chisX 2 ξ * (r - chisR 1 ξ * s) +
      chisX 1 ξ * chisX 2 ξ * (r - chisR 0 ξ * s) with hGdef
  have hF : ∀ ξ, F ξ = (r - chisX 0 ξ - chisR 0 ξ * s) * (r - chisX 1 ξ - chisR 1 ξ * s) *
      (r - chisX 2 ξ - chisR 2 ξ * s) := by
    intro ξ; simp only [hFdef, Fin.prod_univ_three, chis_Ei, hs]
  have hFn : ∀ ξ, F (-ξ) = (r + chisX 0 ξ - chisR 0 ξ * s) * (r + chisX 1 ξ - chisR 1 ξ * s) *
      (r + chisX 2 ξ - chisR 2 ξ * s) := by
    intro ξ; rw [hF]; simp only [chis_X_neg, chis_R_neg]; ring
  have hsum : ∀ ξ, F ξ + F (-ξ) = 2 * G ξ := by
    intro ξ; rw [hF, hFn]; simp only [hGdef]; ring
  have hFi : Integrable F (chStd Noise') := by
    have e : F = fun ξ => (r - chisX 0 ξ - chisR 0 ξ * s) * (r - chisX 1 ξ - chisR 1 ξ * s) *
      (r - chisX 2 ξ - chisR 2 ξ * s) := funext hF
    rw [e]; chis_int
  have hGi : Integrable G (chStd Noise') := by
    simp only [hGdef]; chis_int
  have hFni : Integrable (fun ξ => F (-ξ)) (chStd Noise') := by
    have : (fun ξ => F (-ξ)) = fun ξ => 2 * G ξ - F ξ := by ext ξ; linarith [hsum ξ]
    rw [this]; exact (hGi.const_mul 2).sub hFi
  have h1 : ∫ ξ, F ξ ∂(chStd Noise') = ∫ ξ, G ξ ∂(chStd Noise') := by
    have hneg := ch_gm_neg F
    have h2 : ∫ ξ, (F ξ + F (-ξ)) ∂(chStd Noise') = ∫ ξ, 2 * G ξ ∂(chStd Noise') := by
      congr 1; ext ξ; exact hsum ξ
    rw [integral_add hFi hFni, integral_const_mul, hneg] at h2
    linarith
  show ∫ ξ, F ξ ∂(chStd Noise') = _
  rw [h1]
  have hG : ∀ ξ, G ξ = r ^ 3 + (-(r ^ 2 * s)) * chisR 0 ξ + (-(r ^ 2 * s)) * chisR 1 ξ +
      (-(r ^ 2 * s)) * chisR 2 ξ + (r * s ^ 2) * (chisR 0 ξ * chisR 1 ξ) +
      (r * s ^ 2) * (chisR 0 ξ * chisR 2 ξ) + (r * s ^ 2) * (chisR 1 ξ * chisR 2 ξ) +
      (-(s ^ 3)) * (chisR 0 ξ * chisR 1 ξ * chisR 2 ξ) +
      r * (chisX 0 ξ * chisX 1 ξ) + (-s) * (chisX 0 ξ * chisX 1 ξ * chisR 2 ξ) +
      r * (chisX 0 ξ * chisX 2 ξ) + (-s) * (chisX 0 ξ * chisX 2 ξ * chisR 1 ξ) +
      r * (chisX 1 ξ * chisX 2 ξ) + (-s) * (chisX 1 ξ * chisX 2 ξ * chisR 0 ξ) := by
    intro ξ; simp only [hGdef]; ring
  simp_rw [hG]
  simp (disch := chis_int) only [integral_add, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  rw [chis_E_R, chis_E_R, chis_E_R, chis_E_RR 0 1 (by decide), chis_E_RR 0 2 (by decide),
    chis_E_RR 1 2 (by decide), chis_E_RRR, chis_E_XX, chis_E_XX, chis_E_XX, chis_E_XXR,
    chis_E_XXR, chis_E_XXR]
  have hK1 : chK1 = chCa 0 1 + chCa 0 2 + chCa 1 2 - 9 := by simp [chK1, chKappa]
  have hK2 : chK2 = 27 - 3 * (chCa 0 1 + chCa 0 2 + chCa 1 2) -
      2 * (chCaq 0 2 * chCaq 1 2 + chCaq 0 1 * chCaq 2 1 + chCaq 1 0 * chCaq 2 0) := by
    simp [chK2, chKappa]
  rw [hK1, hK2, ← hs]
  field_simp
  ring

end GwPaper.Cr

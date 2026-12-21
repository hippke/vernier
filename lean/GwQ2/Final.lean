-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q2 : assembly. The independent-cell model with the population likelihood ratio, the
certificate tables as hypotheses, and the conclusion "no test of size ≤ α has power ≥ β".
-/
import Mathlib
import GwQ2.Chain

noncomputable section

namespace GwQ2

open MeasureTheory ProbabilityTheory Real Finset TauCeti

/-- The low part of the likelihood ratio: `Λ y` below the cut `y*`, `0` above. -/
def lowPart (Λ : ℝ → ℝ) (ystar y : ℝ) : ℝ := if y < ystar then Λ y else 0

lemma measurable_lowPart {Λ : ℝ → ℝ} (hΛ : Measurable Λ) (ystar : ℝ) :
    Measurable (lowPart Λ ystar) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) hΛ measurable_const

/-! ### Algebra: second Abel rearrangement -/

/-- `G 0 + ∑_{i<K} Q (i+1) (G (i+1) - G i) = ∑_{k<K} G k (Q k - Q (k+1)) + G K Q K` when `Q 0 = 1`. -/
lemma abel_swap (K : ℕ) (G Q : ℕ → ℝ) (hQ0 : Q 0 = 1) :
    G 0 + ∑ i ∈ range K, Q (i + 1) * (G (i + 1) - G i) =
      ∑ k ∈ range K, G k * (Q k - Q (k + 1)) + G K * Q K := by
  induction K with
  | zero => simp [hQ0]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, ← add_assoc, ih]
    ring

/-- The bound used for the planted cell: from `G k ≤ b k` (`k < K`), `G K = b K`, `Q` non-increasing
on `0..K` with `Q 0 = 1`, `b` non-decreasing and `Q k ≤ SF k`. -/
lemma abel_swap_le (K : ℕ) (G Q b SF : ℕ → ℝ) (hQ0 : Q 0 = 1) (hQm : ∀ k < K, Q (k + 1) ≤ Q k)
    (hG : ∀ k < K, G k ≤ b k) (hGK : G K = b K)
    (hb : ∀ i < K, b i ≤ b (i + 1)) (hSF : ∀ i < K, Q (i + 1) ≤ SF (i + 1)) :
    G 0 + ∑ i ∈ range K, Q (i + 1) * (G (i + 1) - G i) ≤
      b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
  rw [abel_swap K G Q hQ0]
  calc ∑ k ∈ range K, G k * (Q k - Q (k + 1)) + G K * Q K
      ≤ ∑ k ∈ range K, b k * (Q k - Q (k + 1)) + b K * Q K := by
        rw [hGK]
        gcongr with k hk
        · exact sub_nonneg.2 (hQm k (mem_range.1 hk))
        · exact hG k (mem_range.1 hk)
    _ = b 0 + ∑ i ∈ range K, Q (i + 1) * (b (i + 1) - b i) := (abel_swap K b Q hQ0).symm
    _ ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hSF i (mem_range.1 hi))
          (sub_nonneg.2 (hb i (mem_range.1 hi)))

/-! ### Independence of one cell from a function of the others -/

section Indep
variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

lemma indep_others (hYm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P₀) (G : ℝ → ℝ)
    (hG : Measurable G) (u : Fin n) :
    IndepFun (fun ω => ∑ j ∈ univ.erase u, G (Y j ω)) (Y u) P₀ := by
  classical
  let g : Fin n → ℝ → ℝ := fun j => if j = u then id else G
  have hg : ∀ j, Measurable (g j) := fun j => by
    by_cases h : j = u
    · simp only [g, h, ite_true]; exact measurable_id
    · simp only [g, h, ite_false]; exact hG
  have hZ := hind.comp g hg
  have hZm : ∀ j, Measurable (g j ∘ Y j) := fun j => (hg j).comp (hYm j)
  have h1 := hZ.indepFun_finsetSum_of_notMem hZm (s := univ.erase u) (i := u)
    (Finset.notMem_erase u univ)
  have e1 : (∑ j ∈ univ.erase u, g j ∘ Y j) = fun ω => ∑ j ∈ univ.erase u, G (Y j ω) := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≠ u := Finset.ne_of_mem_erase hj
    simp [g, this]
  have e2 : g u ∘ Y u = Y u := by funext ω; simp [g]
  rw [e1, e2] at h1
  exact h1

/-- `E[φ(S_{-u}) ψ(Y_u)] = E φ(S_{-u}) · E ψ(Y_u)`. -/
lemma integral_mul_others (hYm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P₀) (G : ℝ → ℝ)
    (hG : Measurable G) (u : Fin n) (φ ψ : ℝ → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫ ω, φ (∑ j ∈ univ.erase u, G (Y j ω)) * ψ (Y u ω) ∂P₀ =
      (∫ ω, φ (∑ j ∈ univ.erase u, G (Y j ω)) ∂P₀) * ∫ ω, ψ (Y u ω) ∂P₀ := by
  have hS : Measurable fun ω => ∑ j ∈ univ.erase u, G (Y j ω) :=
    Finset.measurable_sum _ fun j _ => hG.comp (hYm j)
  have h := (indep_others hYm hind G hG u).comp hφ hψ
  exact h.integral_fun_mul_eq_mul_integral (hφ.comp hS).aestronglyMeasurable
    (hψ.comp (hYm u)).aestronglyMeasurable

end Indep

/-! ### The planted cell: Abel bound with independence -/

lemma integrable_bdd_mul' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Measurable f) (hg : Integrable g μ) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω => f ω * g ω) μ :=
  hg.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)

section Planted
variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {n : ℕ} {Y : Fin n → Ω → ℝ}


/-- **Planted cell.** `E₀[Λ(Y_u) 1{z ≤ S_{-u} + Λ(Y_u)}] ≤ b 0 + ∑ (b (i+1) - b i) SF (i+1)` where
`S_{-u} = ∑_{j ≠ u} G(Y_j)`, `P₀(z - Vup k ≤ S_{-u}) ≤ b k` (compound-law certificate), `Λ ≤ Vup k`
below `yg (k+1)`, and `SF` bounds the planted survival function `∫ 1{y ≥ yg k} Λ dν`. -/
lemma planted_bound (hYm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P₀)
    {ν : Measure ℝ} (hlaw : ∀ i, P₀.map (Y i) = ν)
    {Λ : ℝ → ℝ} (hΛm : Measurable Λ) (hΛ0 : ∀ y, 0 ≤ Λ y) (hΛi : Integrable Λ ν)
    (hΛ1 : ∫ y, Λ y ∂ν = 1)
    (u : Fin n) (G : ℝ → ℝ) (hGm : Measurable G) (z : ℝ)
    (K : ℕ) (yg Vup b SF : ℕ → ℝ) (hyg : Monotone yg) (hVup : Monotone Vup)
    (hΛV : ∀ k < K, ∀ y, y < yg (k + 1) → Λ y ≤ Vup k)
    (hG : ∀ k < K, P₀.real {ω | z - Vup k ≤ ∑ j ∈ univ.erase u, G (Y j ω)} ≤ b k)
    (hbK : b K = 1) (hbm : ∀ i < K, b i ≤ b (i + 1))
    (hSF : ∀ i < K, ∫ y, (if yg (i + 1) ≤ y then (1 : ℝ) else 0) * Λ y ∂ν ≤ SF (i + 1)) :
    ∫ ω, Λ (Y u ω) *
        (if z ≤ (∑ j ∈ univ.erase u, G (Y j ω)) + Λ (Y u ω) then (1 : ℝ) else 0) ∂P₀ ≤
      b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
  classical
  have hSm : Measurable fun ω => ∑ j ∈ univ.erase u, G (Y j ω) :=
    Finset.measurable_sum _ fun j _ => hGm.comp (hYm j)
  have hmap : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (Y u ω) ∂P₀ = ∫ y, f y ∂ν := fun f hf => by
    rw [← hlaw u, integral_map (hYm u).aemeasurable hf.aestronglyMeasurable]
  have hVi : Integrable (fun ω => Λ (Y u ω)) P₀ := by
    have : Integrable Λ (P₀.map (Y u)) := by rw [hlaw u]; exact hΛi
    exact this.comp_measurable (hYm u)
  -- the step functions of the other cells' sum
  let bt : ℕ → ℝ → ℝ := fun k s => if k < K then (if z - Vup k ≤ s then 1 else 0) else 1
  have hbtm : ∀ k, Measurable (bt k) := fun k => by
    by_cases hk : k < K
    · simp only [bt, hk, ite_true]
      exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const
    · simp only [bt, hk, ite_false]; exact measurable_const
  have hbt01 : ∀ k s, 0 ≤ bt k s ∧ bt k s ≤ 1 := fun k s => by
    simp only [bt]; split_ifs <;> norm_num
  let ind : ℕ → ℝ → ℝ := fun i y => if yg (i + 1) ≤ y then 1 else 0
  have hindm : ∀ i, Measurable (ind i) := fun i =>
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  have hind01 : ∀ i y, 0 ≤ ind i y ∧ ind i y ≤ 1 := fun i y => by
    simp only [ind]; split_ifs <;> norm_num
  -- pointwise Abel bound
  have hpt : ∀ ω, Λ (Y u ω) *
      (if z ≤ (∑ j ∈ univ.erase u, G (Y j ω)) + Λ (Y u ω) then (1 : ℝ) else 0) ≤
      bt 0 (∑ j ∈ univ.erase u, G (Y j ω)) * Λ (Y u ω) +
        ∑ i ∈ range K, (bt (i + 1) (∑ j ∈ univ.erase u, G (Y j ω)) -
          bt i (∑ j ∈ univ.erase u, G (Y j ω))) * (ind i (Y u ω) * Λ (Y u ω)) := by
    intro ω
    set s := ∑ j ∈ univ.erase u, G (Y j ω)
    have hab := abel_pointwise K yg (fun k => bt k s) (fun i hi => by
        by_cases hi1 : i + 1 < K
        · simp only [bt, hi, hi1, ite_true]
          split_ifs with h1 h2 h2 <;> try norm_num
          exact absurd (le_trans (by linarith [hVup (Nat.le_succ i)]) h1) h2
        · simp only [bt, hi, hi1, ite_true, ite_false]; split_ifs <;> norm_num)
      (fun y => if z ≤ s + Λ y then 1 else 0)
      (fun k hk y hy => by
        simp only [bt, hk, ite_true]
        split_ifs with h1 h2 <;> try norm_num
        exact h2 (by linarith [hΛV k hk y hy]))
      (fun y => by simp only [bt, lt_irrefl, ite_false]; split_ifs <;> norm_num) (Y u ω)
    have := mul_le_mul_of_nonneg_left hab (hΛ0 (Y u ω))
    refine this.trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> ring
  -- integrability
  have hLi : Integrable (fun ω => Λ (Y u ω) *
      (if z ≤ (∑ j ∈ univ.erase u, G (Y j ω)) + Λ (Y u ω) then (1 : ℝ) else 0)) P₀ := by
    have := integrable_bdd_mul' (f := fun ω =>
        if z ≤ (∑ j ∈ univ.erase u, G (Y j ω)) + Λ (Y u ω) then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_le measurable_const (hSm.add (hΛm.comp (hYm u))))
        measurable_const measurable_const) hVi (C := 1) (fun ω => by (try dsimp only); split_ifs <;> norm_num)
    refine this.congr (ae_of_all _ fun ω => ?_); simp only; ring
  have hT0 : Integrable (fun ω => bt 0 (∑ j ∈ univ.erase u, G (Y j ω)) * Λ (Y u ω)) P₀ :=
    integrable_bdd_mul' ((hbtm 0).comp hSm) hVi (C := 1) fun ω => by
      rw [abs_of_nonneg (hbt01 _ _).1]; exact (hbt01 _ _).2
  have hTi : ∀ i, Integrable (fun ω => (bt (i + 1) (∑ j ∈ univ.erase u, G (Y j ω)) -
      bt i (∑ j ∈ univ.erase u, G (Y j ω))) * (ind i (Y u ω) * Λ (Y u ω))) P₀ := fun i =>
    integrable_bdd_mul' (((hbtm (i + 1)).comp hSm).sub ((hbtm i).comp hSm))
      (integrable_bdd_mul' ((hindm i).comp (hYm u)) hVi (C := 1) fun ω => by
        rw [abs_of_nonneg (hind01 _ _).1]; exact (hind01 _ _).2) (C := 1) fun ω => by
      have h1 := hbt01 (i + 1) (∑ j ∈ univ.erase u, G (Y j ω))
      have h2 := hbt01 i (∑ j ∈ univ.erase u, G (Y j ω))
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the quantities G k and Q k
  let Gq : ℕ → ℝ := fun k => ∫ ω, bt k (∑ j ∈ univ.erase u, G (Y j ω)) ∂P₀
  let Q : ℕ → ℝ := fun k => if k = 0 then 1 else ∫ y, (if yg k ≤ y then (1 : ℝ) else 0) * Λ y ∂ν
  have hbti : ∀ k, Integrable (fun ω => bt k (∑ j ∈ univ.erase u, G (Y j ω))) P₀ := fun k =>
    integrable_of_bdd ((hbtm k).comp hSm) (B := 1) fun ω => by
      rw [abs_of_nonneg (hbt01 _ _).1]; exact (hbt01 _ _).2
  have hint : ∫ ω, (bt 0 (∑ j ∈ univ.erase u, G (Y j ω)) * Λ (Y u ω) +
        ∑ i ∈ range K, (bt (i + 1) (∑ j ∈ univ.erase u, G (Y j ω)) -
          bt i (∑ j ∈ univ.erase u, G (Y j ω))) * (ind i (Y u ω) * Λ (Y u ω))) ∂P₀ =
      Gq 0 + ∑ i ∈ range K, Q (i + 1) * (Gq (i + 1) - Gq i) := by
    rw [integral_add hT0 (integrable_finsetSum (range K) fun i _ => hTi i),
      integral_finsetSum (range K) fun i _ => hTi i]
    congr 1
    · rw [integral_mul_others hYm hind G hGm u (bt 0) Λ (hbtm 0) hΛm, hmap Λ hΛm, hΛ1, mul_one]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_others hYm hind G hGm u (fun s => bt (i + 1) s - bt i s)
        (fun y => ind i y * Λ y) ((hbtm (i + 1)).sub (hbtm i)) ((hindm i).mul hΛm),
        hmap (fun y => ind i y * Λ y) ((hindm i).mul hΛm), integral_sub (hbti _) (hbti _)]
      simp only [Q, Nat.succ_ne_zero, ite_false, ind, Gq]
      ring
  calc _ ≤ _ := integral_mono hLi (hT0.add (integrable_finsetSum (range K) fun i _ => hTi i)) hpt
    _ = Gq 0 + ∑ i ∈ range K, Q (i + 1) * (Gq (i + 1) - Gq i) := hint
    _ ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
      refine abel_swap_le K Gq Q b SF (by simp [Q]) ?_ ?_ ?_ hbm ?_
      · intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Q, Nat.one_ne_zero, ite_false, ite_true, zero_add]
          refine le_trans (integral_mono (integrable_bdd_mul' (μ := ν) ?_ hΛi (C := 1) ?_) hΛi ?_)
            hΛ1.le
          · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const
          · intro y; split_ifs <;> norm_num
          · intro y; (try dsimp only); split_ifs <;> linarith [hΛ0 y]
        · simp only [Q, hk0, Nat.succ_ne_zero, ite_false]
          refine integral_mono (integrable_bdd_mul' (μ := ν) ?_ hΛi (C := 1) ?_)
            (integrable_bdd_mul' (μ := ν) ?_ hΛi (C := 1) ?_) ?_
          · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const
          · intro y; split_ifs <;> norm_num
          · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const
          · intro y; split_ifs <;> norm_num
          · intro y
            dsimp only
            have hmono := hyg (Nat.le_succ k)
            split_ifs with h1 h2 h2 <;>
              first | linarith [hΛ0 y] | exact absurd (le_trans hmono h1) h2
      · intro k hk
        have : Gq k = P₀.real {ω | z - Vup k ≤ ∑ j ∈ univ.erase u, G (Y j ω)} := by
          simp only [Gq, bt, hk, ite_true]
          rw [← integral_indicator_one (measurableSet_le measurable_const hSm)]
          congr 1
        rw [this]; exact hG k hk
      · simp only [Gq, bt, lt_irrefl, ite_false, integral_const, probReal_univ, smul_eq_mul,
          one_mul, hbK]
      · intro i hi
        simp only [Q, Nat.succ_ne_zero, ite_false]
        exact hSF i hi

end Planted

/-! ### Main theorem -/

section Main
variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

/-- Pointwise event inclusion of the power side. -/
lemma event_split {Λ lowF hW : ℝ → ℝ} (u : Fin n) (y : Fin n → ℝ) (hΛ0 : ∀ t, 0 ≤ Λ t)
    (hW0 : ∀ t, 0 ≤ hW t) {m x e : ℝ} (hm0 : 0 ≤ m)
    (hWor : ∀ t, Λ t - lowF t ≤ hW t ∨ x - e ≤ hW t)
    (hS : (n : ℝ) * m + x ≤ ∑ i, Λ (y i)) :
    ((n : ℝ) - 1) * m + e < ∑ j ∈ univ.erase u, lowF (y j) ∨
      x - e ≤ (∑ j ∈ univ.erase u, hW (y j)) + Λ (y u) := by
  classical
  by_cases hA : ((n : ℝ) - 1) * m + e < ∑ j ∈ univ.erase u, lowF (y j)
  · exact Or.inl hA
  right
  push_neg at hA
  have hsplit : ∑ i, Λ (y i) = Λ (y u) + ∑ j ∈ univ.erase u, Λ (y j) :=
    (Finset.add_sum_erase _ _ (mem_univ u)).symm
  by_cases hall : ∀ j ∈ univ.erase u, Λ (y j) - lowF (y j) ≤ hW (y j)
  · have h1 : ∑ j ∈ univ.erase u, (Λ (y j) - lowF (y j)) ≤ ∑ j ∈ univ.erase u, hW (y j) :=
      Finset.sum_le_sum hall
    rw [Finset.sum_sub_distrib] at h1
    linarith
  · push_neg at hall
    obtain ⟨j, hj, hjlt⟩ := hall
    have hcap : x - e ≤ hW (y j) := (hWor (y j)).resolve_left (not_le.2 hjlt)
    have h1 : hW (y j) ≤ ∑ j ∈ univ.erase u, hW (y j) :=
      Finset.single_le_sum (f := fun j => hW (y j)) (fun i _ => hW0 _) hj
    linarith [hΛ0 (y u)]

/-- **Q2, assembled.** Independent cells `Y i` with common law `ν` under `P₀`; the alternative
`P₁ = P₀.withDensity (n⁻¹ ∑ Λ(Y i))` (the planted mixture, `Λ` = population likelihood ratio of one
cell); the certificate tables (`sLo`, `b`, `SF`, `Elo`, `Eup`, rounding functions `Wlo`, `Wup`) as
hypotheses. Then every test of size at most `α` has power below `β`. -/
theorem q2_main (hYm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P₀)
    (ν : Measure ℝ) (hlaw : ∀ i, P₀.map (Y i) = ν)
    (Λ : ℝ → ℝ) (hΛm : Measurable Λ) (hΛ0 : ∀ y, 0 ≤ Λ y) (hΛi : Integrable Λ ν)
    (hΛ1 : ∫ y, Λ y ∂ν = 1) (hn : 1 ≤ n)
    (P₁ : Measure Ω) [IsFiniteMeasure P₁]
    (hP₁ : P₁ = P₀.withDensity fun ω => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, Λ (Y i ω)))
    (ystar bΛ : ℝ) (hbΛ0 : 0 ≤ bΛ) (hbΛ : ∀ y, y < ystar → Λ y ≤ bΛ)
    (θlo θup Elo Eup : ℝ) (hθlo : 0 ≤ θlo) (hθup : 0 ≤ θup)
    (hElo : ∫ y, (exp (-θlo * lowPart Λ ystar y) - 1 - (-θlo) * lowPart Λ ystar y) ∂ν ≤ Elo)
    (hEup : ∫ y, (exp (θup * lowPart Λ ystar y) - 1 - θup * lowPart Λ ystar y) ∂ν ≤ Eup)
    (h x elo eup : ℝ) (hx : 0 ≤ x) (Wlo Wup : ℝ → ℝ) (hWlom : Measurable Wlo)
    (hWupm : Measurable Wup)
    (hWlo : ∀ y, h * Wlo y ≤ Λ y - lowPart Λ ystar y)
    (hWup0 : ∀ y, 0 ≤ h * Wup y)
    (hWup : ∀ y, Λ y - lowPart Λ ystar y ≤ h * Wup y ∨ x - eup ≤ h * Wup y)
    (sLo : ℝ) (hsLo : sLo ≤ P₀.real {ω | x + elo ≤ ∑ i, h * Wlo (Y i ω)})
    (K : ℕ) (yg Vup b SF : ℕ → ℝ) (hyg : Monotone yg) (hVup : Monotone Vup)
    (hΛV : ∀ k < K, ∀ y, y < yg (k + 1) → Λ y ≤ Vup k)
    (hb : ∀ u : Fin n, ∀ k < K,
      P₀.real {ω | x - eup - Vup k ≤ ∑ j ∈ univ.erase u, h * Wup (Y j ω)} ≤ b k)
    (hbK : b K = 1) (hbm : ∀ i < K, b i ≤ b (i + 1))
    (hSF : ∀ i < K, ∫ y, (if yg (i + 1) ≤ y then (1 : ℝ) else 0) * Λ y ∂ν ≤ SF (i + 1))
    (α β : ℝ) (hsize : α ≤ sLo - exp (-θlo * elo + n * Elo))
    (hpow : b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) +
      exp (-θup * eup + ((n : ℝ) - 1) * Eup) < β) :
    ∀ ψ : Ω → ℝ, IsStatisticalTest ψ → ∫ ω, ψ ω ∂P₀ ≤ α → ∫ ω, ψ ω ∂P₁ < β := by
  classical
  intro ψ hψ hψα
  set m := ∫ y, lowPart Λ ystar y ∂ν with hmdef
  have hlow0 : ∀ y, 0 ≤ lowPart Λ ystar y := fun y => by
    unfold lowPart; split_ifs
    · exact hΛ0 y
    · exact le_rfl
  have hlowb : ∀ y, lowPart Λ ystar y ≤ bΛ := fun y => by
    unfold lowPart; split_ifs with h'
    · exact hbΛ y h'
    · exact hbΛ0
  have hlowm := measurable_lowPart hΛm ystar
  have hm0 : 0 ≤ m := integral_nonneg hlow0
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hmap : ∀ (u : Fin n) (f : ℝ → ℝ), Measurable f → ∫ ω, f (Y u ω) ∂P₀ = ∫ y, f y ∂ν :=
    fun u f hf => by rw [← hlaw u, integral_map (hYm u).aemeasurable hf.aestronglyMeasurable]
  have hXind : iIndepFun (fun i ω => lowPart Λ ystar (Y i ω)) P₀ :=
    hind.comp (fun _ => lowPart Λ ystar) (fun _ => hlowm)
  have hXm : ∀ i, Measurable fun ω => lowPart Λ ystar (Y i ω) := fun i => hlowm.comp (hYm i)
  set L : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i, Λ (Y i ω) with hLdef
  have hSm : Measurable fun ω => ∑ i, Λ (Y i ω) :=
    Finset.measurable_sum _ fun i _ => hΛm.comp (hYm i)
  have hLm : Measurable L := measurable_const.mul hSm
  have hL0 : ∀ ω, 0 ≤ L ω := fun ω =>
    mul_nonneg (inv_nonneg.2 hnpos.le) (Finset.sum_nonneg fun i _ => hΛ0 _)
  have hc0 : 0 ≤ m + x / n := add_nonneg hm0 (div_nonneg hx hnpos.le)
  have hE : {ω | m + x / n ≤ L ω} = {ω | (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hLdef]
    rw [← mul_le_mul_iff_of_pos_left hnpos, mul_add, mul_div_cancel₀ _ hnpos.ne',
      ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
  have hEm : MeasurableSet {ω | (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω)} :=
    measurableSet_le measurable_const hSm
  refine np_impossible P₀ P₁ L hLm hL0 hP₁ hc0 ?_ ?_ ψ hψ hψα
  · -- size side
    rw [hE]
    have hsplit := size_split P₀ (fun ω => ∑ i, Λ (Y i ω))
      (fun ω => ∑ i, lowPart Λ ystar (Y i ω))
      (fun ω => ∑ i, (Λ (Y i ω) - lowPart Λ ystar (Y i ω))) (fun ω => ∑ i, h * Wlo (Y i ω))
      (fun ω => by rw [← Finset.sum_add_distrib]; congr 1; funext i; ring)
      (fun ω => Finset.sum_le_sum fun i _ => hWlo _) ((n : ℝ) * m) x elo
    have hch := chernoff_lower (P := P₀) univ (fun i ω => lowPart Λ ystar (Y i ω)) hXind hXm
      (b := bΛ) (fun i ω => ⟨hlow0 _, hlowb _⟩) (m := m) (θ := θlo) (E := Elo) (ε := elo) hθlo
      (fun i _ => hmap i _ hlowm)
      (fun i _ => by
        rw [hmap i (fun y => exp (-θlo * lowPart Λ ystar y) - 1 - (-θlo) * lowPart Λ ystar y)
          (by fun_prop)]
        exact hElo)
    simp only [card_univ, Fintype.card_fin] at hch
    have hsub : P₀.real {ω | ∑ i, lowPart Λ ystar (Y i ω) < (n : ℝ) * m - elo} ≤
        P₀.real {ω | ∑ i, lowPart Λ ystar (Y i ω) ≤ (n : ℝ) * m - elo} :=
      measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω => le_of_lt hω) (measure_ne_top _ _)
    linarith
  · -- power side
    rw [hE]
    have h₁ : HasDensity P₁ P₀ L := ⟨hLm, ae_of_all _ hL0, hP₁⟩
    set δ := exp (-θup * eup + ((n : ℝ) - 1) * Eup)
    set AB := b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1)
    have hVi : ∀ u, Integrable (fun ω => Λ (Y u ω)) P₀ := fun u => by
      have : Integrable Λ (P₀.map (Y u)) := by rw [hlaw u]; exact hΛi
      exact this.comp_measurable (hYm u)
    -- per planted cell u
    have hu : ∀ u : Fin n, ∫ ω, Λ (Y u ω) *
        (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0) ∂P₀ ≤ δ + AB := by
      intro u
      let A : Ω → ℝ := fun ω => ∑ j ∈ univ.erase u, lowPart Λ ystar (Y j ω)
      have hAm : Measurable A := Finset.measurable_sum _ fun j _ => hXm j
      let i1 : Ω → ℝ := fun ω => if ((n : ℝ) - 1) * m + eup < A ω then 1 else 0
      let i2 : Ω → ℝ := fun ω =>
        if x - eup ≤ (∑ j ∈ univ.erase u, h * Wup (Y j ω)) + Λ (Y u ω) then 1 else 0
      have hBm : Measurable fun ω => ∑ j ∈ univ.erase u, h * Wup (Y j ω) :=
        Finset.measurable_sum _ fun j _ => (measurable_const.mul hWupm).comp (hYm j)
      have hi1m : Measurable i1 :=
        Measurable.ite (measurableSet_lt measurable_const hAm) measurable_const measurable_const
      have hi2m : Measurable i2 :=
        Measurable.ite (measurableSet_le measurable_const (hBm.add (hΛm.comp (hYm u))))
          measurable_const measurable_const
      have hpt : ∀ ω, Λ (Y u ω) * (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0) ≤
          Λ (Y u ω) * i1 ω + Λ (Y u ω) * i2 ω := by
        intro ω
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hΛ0 _)
        split_ifs with hS
        · rcases event_split (Λ := Λ) (lowF := lowPart Λ ystar) (hW := fun t => h * Wup t) u
            (fun i => Y i ω) hΛ0 hWup0 hm0 hWup hS with h' | h'
          · simp only [i1, i2, h', ite_true]; split_ifs <;> norm_num
          · simp only [i1, i2, h', ite_true]; split_ifs <;> norm_num
        · simp only [i1, i2]; split_ifs <;> norm_num
      have hint1 : Integrable (fun ω => Λ (Y u ω) * i1 ω) P₀ :=
        (integrable_bdd_mul' hi1m (hVi u) (C := 1) fun ω => by
          simp only [i1]; split_ifs <;> norm_num).congr (ae_of_all _ fun ω => by ring)
      have hint2 : Integrable (fun ω => Λ (Y u ω) * i2 ω) P₀ :=
        (integrable_bdd_mul' hi2m (hVi u) (C := 1) fun ω => by
          simp only [i2]; split_ifs <;> norm_num).congr (ae_of_all _ fun ω => by ring)
      have hint0 : Integrable (fun ω => Λ (Y u ω) *
          (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0)) P₀ :=
        (integrable_bdd_mul' (f := fun ω => if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0)
          (Measurable.ite (measurableSet_le measurable_const hSm)
          measurable_const measurable_const) (hVi u) (C := 1) fun ω => by
            (try dsimp only); split_ifs <;> norm_num).congr (ae_of_all _ fun ω => by ring)
      -- term 1: Chernoff on the n - 1 null cells
      have ht1 : ∫ ω, Λ (Y u ω) * i1 ω ∂P₀ ≤ δ := by
        have heq : ∫ ω, Λ (Y u ω) * i1 ω ∂P₀ =
            ∫ ω, (fun s => if ((n : ℝ) - 1) * m + eup < s then (1 : ℝ) else 0)
              (∑ j ∈ univ.erase u, lowPart Λ ystar (Y j ω)) * Λ (Y u ω) ∂P₀ := by
          congr 1; funext ω; simp only [i1, A]; ring
        rw [heq, integral_mul_others hYm hind (lowPart Λ ystar) hlowm u
          (fun s => if ((n : ℝ) - 1) * m + eup < s then (1 : ℝ) else 0) Λ
          (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
            measurable_const) hΛm, hmap u Λ hΛm, hΛ1, mul_one]
        have hset : ∫ ω, (fun s => if ((n : ℝ) - 1) * m + eup < s then (1 : ℝ) else 0)
            (∑ j ∈ univ.erase u, lowPart Λ ystar (Y j ω)) ∂P₀ =
            P₀.real {ω | ((n : ℝ) - 1) * m + eup < ∑ j ∈ univ.erase u, lowPart Λ ystar (Y j ω)} := by
          rw [← integral_indicator_one (measurableSet_lt measurable_const hAm)]
          congr 1
        rw [hset]
        have hch := chernoff_upper (P := P₀) (univ.erase u) (fun i ω => lowPart Λ ystar (Y i ω))
          hXind hXm (b := bΛ) (fun i ω => ⟨hlow0 _, hlowb _⟩) (m := m) (θ := θup) (E := Eup)
          (ε := eup) hθup (fun i _ => hmap i _ hlowm)
          (fun i _ => by
            rw [hmap i (fun y => exp (θup * lowPart Λ ystar y) - 1 - θup * lowPart Λ ystar y)
              (by fun_prop)]
            exact hEup)
        have hcard : ((univ.erase u).card : ℝ) = (n : ℝ) - 1 := by
          rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, Nat.cast_sub hn,
            Nat.cast_one]
        rw [hcard] at hch
        refine le_trans (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω => le_of_lt hω) (measure_ne_top _ _)) hch
      -- term 2: the planted cell (Abel + compound-law certificate)
      have ht2 : ∫ ω, Λ (Y u ω) * i2 ω ∂P₀ ≤ AB :=
        planted_bound hYm hind hlaw hΛm hΛ0 hΛi hΛ1 u (fun t => h * Wup t)
          (measurable_const.mul hWupm) (x - eup) K yg Vup b SF hyg hVup hΛV
          (fun k hk => by simpa [sub_sub] using hb u k hk) hbK hbm hSF
      calc _ ≤ ∫ ω, (Λ (Y u ω) * i1 ω + Λ (Y u ω) * i2 ω) ∂P₀ :=
            integral_mono hint0 (hint1.add hint2) hpt
        _ = _ := integral_add hint1 hint2
        _ ≤ δ + AB := add_le_add ht1 ht2
    -- average over u
    have hP1E : P₁.real {ω | (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω)} =
        (n : ℝ)⁻¹ * ∑ u, ∫ ω, Λ (Y u ω) *
          (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0) ∂P₀ := by
      rw [← integral_indicator_one hEm, h₁.integral_eq]
      have hfi : ∀ u ∈ (univ : Finset (Fin n)), Integrable (fun ω => Λ (Y u ω) *
          (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0)) P₀ := fun u _ =>
        (integrable_bdd_mul' (f := fun ω => if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0)
          (Measurable.ite (measurableSet_le measurable_const hSm)
          measurable_const measurable_const) (hVi u) (C := 1) fun ω => by
            (try dsimp only); split_ifs <;> norm_num).congr (ae_of_all _ fun ω => by ring)
      have h2 : ∫ ω, L ω • ({ω | (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω)}.indicator 1 ω) ∂P₀ =
          ∫ ω, (n : ℝ)⁻¹ * ∑ u, Λ (Y u ω) *
            (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0) ∂P₀ := by
        congr 1; funext ω
        simp only [smul_eq_mul, hLdef, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [h2, integral_const_mul, integral_finsetSum _ hfi]
    rw [hP1E]
    have : (n : ℝ)⁻¹ * ∑ u : Fin n, ∫ ω, Λ (Y u ω) *
        (if (n : ℝ) * m + x ≤ ∑ i, Λ (Y i ω) then (1 : ℝ) else 0) ∂P₀ ≤ δ + AB := by
      calc _ ≤ (n : ℝ)⁻¹ * ∑ _u : Fin n, (δ + AB) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu u)
              (inv_nonneg.2 hnpos.le)
        _ = δ + AB := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hnpos.ne', one_mul]
    linarith

end Main

end GwQ2

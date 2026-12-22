-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Stability.SmallWindow

/-!
# Near gradients are nearly flat

* `greedy_gram` (deterministic): if a finite family is not within `η` of any subspace of dimension
  `≤ r-1`, pick greedily `v_{f 0}, …, v_{f (r-1)}` each at distance `> η` from the span of the
  previous ones (that span has dimension `≤ r-1`); the Gram volume is the product of these
  distances (Gram–Schmidt / `Matrix.det` of a Gram matrix), hence `≥ ηʳ`.
* `nearFlat_fail_prob`: if some clause's near set is not flat, some ordered `r`-tuple from that
  clause has all gates near and Gram volume `≥ ηʳ`. Union over clauses (`≤ #Cl`) and maps
  `Fin r → c` (`≤ wʳ`), Markov with `small_window` (applied to `Aᵢ` and centres `bᵢ + tr Aᵢ`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

open Matrix in
/-- Schur step: appending a vector `x` to a family `w` with nonsingular Gram matrix multiplies
the Gram determinant by the squared distance of `x` from the span of `w`, realised as
`‖x - p‖²` for some `p` in that span. Proof: block Gram matrix and `det_fromBlocks₁₁`. -/
private lemma flat_gram_snoc_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w : Fin m → E) (x : E) (hw : (Matrix.gram ℝ w).det ≠ 0) :
    ∃ p ∈ Submodule.span ℝ (Set.range w),
      (Matrix.gram ℝ (Fin.snoc w x : Fin (m + 1) → E)).det
        = (Matrix.gram ℝ w).det * ‖x - p‖ ^ 2 := by
  set G : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ w with hGdef
  set u : Fin m → ℝ := fun i => inner ℝ (w i) x with hu
  have hGij : ∀ i j, G i j = inner ℝ (w i) (w j) := fun i j => rfl
  have : Invertible G.det := invertibleOfNonzero hw
  have : Invertible G := Matrix.invertibleOfDetInvertible G
  set a : Fin m → ℝ := (⅟G).mulVec u with ha
  set p : E := ∑ j, a j • w j with hp
  have hpmem : p ∈ Submodule.span ℝ (Set.range w) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨p, hpmem, ?_⟩
  have hGa : G.mulVec a = u := by
    rw [ha, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
  have hGa' : ∀ i, ∑ j, G i j * a j = u i := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hGa i
  set B : Matrix (Fin m) (Fin 1) ℝ := fun i _ => u i with hB
  have hBij : ∀ i k, B i k = u i := fun _ _ => rfl
  set N : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks G B Bᵀ (Matrix.of fun _ _ => inner ℝ x x) with hN
  set e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
  have hM : Matrix.gram ℝ (Fin.snoc w x : Fin (m + 1) → E) = N.submatrix e e := by
    ext i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => simp [e, N, Matrix.gram, Matrix.fromBlocks]
      | cast j =>
        simp [e, N, B, Matrix.gram, Matrix.fromBlocks, u]
        exact real_inner_comm (w j) x
    | cast i => induction j using Fin.lastCases with
      | last => simp [e, N, B, Matrix.gram, Matrix.fromBlocks, u]
      | cast j => simp [e, N, hGij, Matrix.gram, Matrix.fromBlocks]
  rw [hM, Matrix.det_submatrix_equiv_self, hN, Matrix.det_fromBlocks₁₁,
    Matrix.det_unique (n := Fin 1)]
  congr 1
  have hS : (Bᵀ * ⅟G * B) default default = ∑ i, u i * a i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, hBij, ha]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hxp : inner ℝ x p = ∑ j, a j * u j := by
    simp only [hp, inner_sum, real_inner_smul_right, hu]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (w j) x]
  have hpp : inner ℝ p p = ∑ i, a i * u i := by
    simp only [hp, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hGa' i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hGij, real_inner_comm (w i) (w j)]
    ring
  have hcomm : ∑ i, u i * a i = ∑ i, a i * u i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.sub_apply, Matrix.of_apply, hS]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq p, hxp, hpp,
    hcomm]
  ring

/-- Greedy induction: if every subspace of dimension `≤ r - 1` misses some point of `T` by more
than `η`, then for each `m ≤ r` there are `m` points of `T` with Gram determinant `≥ η^(2m)`. -/
private lemma flat_greedy_aux {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (T : Finset κ) (v : κ → E) {η : ℝ} (hη : 0 < η)
    (hnot : ∀ V : Submodule ℝ E, Module.finrank ℝ V ≤ r - 1 →
      ∃ i ∈ T, η < Metric.infDist (v i) (V : Set E)) :
    ∀ m, m ≤ r → ∃ f : Fin m → κ, (∀ k, f k ∈ T) ∧
      η ^ (2 * m) ≤ (Matrix.gram ℝ (v ∘ f)).det := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun k => Fin.elim0 k, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨f, hfT, hdet⟩ := ih (by omega)
    have hpos : 0 < η ^ (2 * m) := pow_pos hη _
    have hw : (Matrix.gram ℝ (v ∘ f)).det ≠ 0 := by
      intro h0; rw [h0] at hdet; linarith
    set V : Submodule ℝ E := Submodule.span ℝ (Set.range (v ∘ f)) with hV
    have hfin : Module.finrank ℝ V ≤ r - 1 := by
      have h1 : Module.finrank ℝ V ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := ℝ) (v ∘ f)
      rw [Fintype.card_fin] at h1
      omega
    obtain ⟨i, hiT, hfar⟩ := hnot V hfin
    obtain ⟨p, hpV, hsnoc⟩ := flat_gram_snoc_det (v ∘ f) (v i) hw
    refine ⟨Fin.snoc f i, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa using hiT
      · simpa using hfT k
    · rw [show v ∘ Fin.snoc f i = Fin.snoc (v ∘ f) (v i) from Fin.comp_snoc v f i, hsnoc]
      have hdist : η ≤ ‖v i - p‖ := by
        have h1 : Metric.infDist (v i) (V : Set E) ≤ dist (v i) p :=
          Metric.infDist_le_dist_of_mem (by exact hpV)
        rw [dist_eq_norm] at h1
        linarith
      have hsq : η ^ 2 ≤ ‖v i - p‖ ^ 2 := pow_le_pow_left₀ hη.le hdist 2
      have hdet0 : 0 ≤ (Matrix.gram ℝ (v ∘ f)).det := le_trans hpos.le hdet
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      exact mul_le_mul hdet hsq (by positivity) hdet0


theorem greedy_gram {d r : ℕ} {κ : Type*} (hr : 1 ≤ r) (T : Finset κ) (v : κ → Sp d) {η : ℝ}
    (hη : 0 < η)
    (hnot : ¬ ∃ V : Submodule ℝ (Sp d), Module.finrank ℝ V ≤ r - 1 ∧
      ∀ i ∈ T, Metric.infDist (v i) (V : Set (Sp d)) ≤ η) :
    ∃ f : Fin r → κ, (∀ k, f k ∈ T) ∧ η ^ r ≤ gramVol (v ∘ f) := by
  have hnot' : ∀ V : Submodule ℝ (Sp d), Module.finrank ℝ V ≤ r - 1 →
      ∃ i ∈ T, η < Metric.infDist (v i) (V : Set (Sp d)) := by
    intro V hV
    by_contra hcon
    push_neg at hcon
    exact hnot ⟨V, hV, hcon⟩
  obtain ⟨f, hfT, hdet⟩ := flat_greedy_aux T v hη hnot' r le_rfl
  refine ⟨f, hfT, ?_⟩
  have hsq : η ^ r = Real.sqrt (η ^ (2 * r)) := by
    rw [show η ^ (2 * r) = (η ^ r) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  unfold gramVol
  rw [hsq]
  exact Real.sqrt_le_sqrt hdet

/-- The Gram volume of the half gradients of a finite family of gates is continuous. -/
private lemma flat_continuous_gramVol {d r : ℕ} (g : Fin r → Gate d) :
    Continuous fun x : Sp d => gramVol (fun k => Gate.grad (g k) x) := by
  unfold gramVol
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  unfold Gate.grad mulVecE
  fun_prop

/-- The score of a gate is continuous. -/
private lemma flat_continuous_score {d : ℕ} (g : Gate d) :
    Continuous fun x : Sp d => g.score x := by
  unfold Gate.score qf
  fun_prop

/-- The points where all gates of the tuple `f` are within `h` of their thresholds and the half
gradients of the tuple span Gram volume at least `η^r`. -/
private def flatTupleSet {d r : ℕ} {ι : Type*} (bank : ι → Gate d) (h η : ℝ)
    (f : Fin r → ι) : Set (Sp d) :=
  {x | (∀ k, |(bank (f k)).score x - (bank (f k)).b| ≤ h) ∧
    η ^ r ≤ gramVol (fun k => Gate.grad (bank (f k)) x)}

/-- `flatTupleSet` is measurable. -/
private lemma flatTupleSet_measurable {d r : ℕ} {ι : Type*} (bank : ι → Gate d) (h η : ℝ)
    (f : Fin r → ι) : MeasurableSet (flatTupleSet bank h η f) := by
  unfold flatTupleSet
  have h1 : MeasurableSet {x : Sp d | ∀ k, |(bank (f k)).score x - (bank (f k)).b| ≤ h} := by
    have hset : {x : Sp d | ∀ k, |(bank (f k)).score x - (bank (f k)).b| ≤ h} =
        ⋂ k, {x : Sp d | |(bank (f k)).score x - (bank (f k)).b| ≤ h} := by
      ext x; simp
    rw [hset]
    refine MeasurableSet.iInter fun k => ?_
    exact measurableSet_le
      (Continuous.measurable (((flat_continuous_score _).sub continuous_const).abs))
      measurable_const
  have h2 : MeasurableSet {x : Sp d | η ^ r ≤ gramVol (fun k => Gate.grad (bank (f k)) x)} :=
    measurableSet_le measurable_const (flat_continuous_gramVol (fun k => bank (f k))).measurable
  exact h1.inter h2

/-- Markov's inequality for one tuple: the window estimate `small_window` bounds the measure of
`flatTupleSet` by `C (h/η)^r`. -/
private lemma flatTupleSet_bound {d r : ℕ} {ι : Type*} (bank : ι → Gate d) {C : ℝ}
    (hC : ∀ (A : Fin r → Matrix (Fin d) (Fin d) ℝ), (∀ i, (A i).IsSymm) →
      ∀ (b : Fin r → ℝ) {h : ℝ}, 0 < h →
      ∫⁻ x, ENNReal.ofReal (gramVol (fun i => mulVecE (A i) x)) *
          Set.indicator {x : Sp d | ∀ i, |qf (A i) x - b i| ≤ h} 1 x ∂(γ d) ≤
        ENNReal.ofReal (C * h ^ r))
    {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (f : Fin r → ι) :
    γ d (flatTupleSet bank h η f) ≤ ENNReal.ofReal (C * (h / η) ^ r) := by
  set E := flatTupleSet bank h η f with hE
  set A : Fin r → Matrix (Fin d) (Fin d) ℝ := fun k => (bank (f k)).A with hA
  set bb : Fin r → ℝ := fun k => (bank (f k)).b + (bank (f k)).A.trace with hbb
  have hsym : ∀ i, (A i).IsSymm := fun i => (bank (f i)).psd.isHermitian.isSymm
  have hW := hC A hsym bb hh
  have hpt : ∀ x, E.indicator (fun _ => ENNReal.ofReal (η ^ r)) x ≤
      ENNReal.ofReal (gramVol (fun i => mulVecE (A i) x)) *
        Set.indicator {x : Sp d | ∀ i, |qf (A i) x - bb i| ≤ h} 1 x := by
    intro x
    by_cases hx : x ∈ E
    · have hxW : x ∈ {x : Sp d | ∀ i, |qf (A i) x - bb i| ≤ h} := by
        intro i
        have hsc : qf (A i) x - bb i = (bank (f i)).score x - (bank (f i)).b := by
          simp only [hA, hbb, Gate.score]; ring
        rw [hsc]; exact hx.1 i
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxW, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal hx.2
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hmeas := flatTupleSet_measurable bank h η f
  have hint : ENNReal.ofReal (η ^ r) * γ d E ≤ ENNReal.ofReal (C * h ^ r) := by
    rw [← lintegral_indicator_const hmeas (ENNReal.ofReal (η ^ r))]
    exact le_trans (lintegral_mono hpt) hW
  have hηr : 0 < η ^ r := pow_pos hη r
  have hkey : η ^ r * (C * (h / η) ^ r) = C * h ^ r := by
    rw [div_pow]; field_simp
  have hle : ENNReal.ofReal (η ^ r) * γ d E ≤
      ENNReal.ofReal (η ^ r) * ENNReal.ofReal (C * (h / η) ^ r) := by
    rw [← ENNReal.ofReal_mul hηr.le, hkey]; exact hint
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hηr).ne' ENNReal.ofReal_ne_top).1 hle

theorem nearFlat_fail_prob (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d : ℕ) {ι : Type*} (bank : ι → Gate d) (Cl : Finset (Finset ι)) (w : ℕ) {h η : ℝ},
      (∀ c ∈ Cl, c.card ≤ w) → 0 < h → 0 < η →
      γ d {x | ∃ c ∈ Cl, ¬ NearFlat bank c x h r η} ≤
        ENNReal.ofReal (Cl.card * w ^ r * C * (h / η) ^ r) := by
  obtain ⟨C, hC0, hC⟩ := small_window r
  refine ⟨C, hC0, fun d {ι} bank Cl w {h η} hwCl hh hη => ?_⟩
  classical
  -- every bad point lies in some tuple set, by the greedy selection lemma
  have hcover : {x | ∃ c ∈ Cl, ¬ NearFlat bank c x h r η} ⊆
      ⋃ c ∈ Cl, ⋃ f ∈ Fintype.piFinset (fun _ : Fin r => c), flatTupleSet bank h η f := by
    intro x hx
    obtain ⟨c, hc, hnot⟩ := hx
    set T : Finset ι := c.filter (fun i => |(bank i).score x - (bank i).b| ≤ h) with hT
    have hnot' : ¬ ∃ V : Submodule ℝ (Sp d), Module.finrank ℝ V ≤ r - 1 ∧
        ∀ i ∈ T, Metric.infDist ((fun i => Gate.grad (bank i) x) i) (V : Set (Sp d)) ≤ η := by
      rintro ⟨V, hV, hall⟩
      exact hnot (show NearFlat bank c x h r η from ⟨V, hV, fun i hi hnear =>
        hall i (Finset.mem_filter.2 ⟨hi, hnear⟩)⟩)
    obtain ⟨f, hfT, hgram⟩ := greedy_gram hr T (fun i => Gate.grad (bank i) x) hη hnot'
    refine Set.mem_iUnion₂.2 ⟨c, hc, Set.mem_iUnion₂.2 ⟨f,
      Fintype.mem_piFinset.2 fun k => (Finset.mem_filter.1 (hfT k)).1, ?_⟩⟩
    exact ⟨fun k => (Finset.mem_filter.1 (hfT k)).2, hgram⟩
  calc γ d {x | ∃ c ∈ Cl, ¬ NearFlat bank c x h r η}
      ≤ γ d (⋃ c ∈ Cl, ⋃ f ∈ Fintype.piFinset (fun _ : Fin r => c), flatTupleSet bank h η f) :=
        measure_mono hcover
    _ ≤ ∑ c ∈ Cl, γ d (⋃ f ∈ Fintype.piFinset (fun _ : Fin r => c),
          flatTupleSet bank h η f) := measure_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ Cl, ∑ f ∈ Fintype.piFinset (fun _ : Fin r => c), γ d (flatTupleSet bank h η f) :=
        Finset.sum_le_sum fun c _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ Cl, ∑ f ∈ Fintype.piFinset (fun _ : Fin r => c),
          ENNReal.ofReal (C * (h / η) ^ r) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun f _ =>
          flatTupleSet_bound bank (hC d) hh hη f
    _ = ∑ c ∈ Cl, ((c.card ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * (h / η) ^ r) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ Cl, ((w ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * (h / η) ^ r) :=
        Finset.sum_le_sum fun c hc => by
          gcongr
          exact hwCl c hc
    _ = ENNReal.ofReal (Cl.card * w ^ r * C * (h / η) ^ r) := by
        have hconv : ENNReal.ofReal (Cl.card * w ^ r * C * (h / η) ^ r) =
            ((Cl.card : ℕ) : ℝ≥0∞) * ((w ^ r : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (C * (h / η) ^ r) := by
          rw [show (Cl.card : ℝ) * w ^ r * C * (h / η) ^ r =
              ((Cl.card : ℝ) * ((w ^ r : ℕ) : ℝ)) * (C * (h / η) ^ r) by push_cast; ring]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [hconv, Finset.sum_const, nsmul_eq_mul, mul_assoc]

end GwExponent

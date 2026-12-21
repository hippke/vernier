-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Noncentral

/-!
# The independent-cell model and the maximum-statistic test

* Cells `Fin N`. Null law: `nullLaw N = ⊗_i chi2 1` (iid chi-square with 4 degrees of freedom).
* Alternative with planted cell `u` and noncentrality `λ`: `altLaw N u λ = ⊗_i (ncx2 λ if i = u else chi2 1)`.
* Population: `λ = R(D) g(c)`, `R(D) = 0.16·2·0.75·T/D²`, `T = 365·86400`, `g(c) = ((1+c²)²/4 + c²)/0.8`,
 `c ~ U(0,1)`, `u` uniform on the cells. Population-averaged power of a rejection region `A`:
 `popPower N D A = (1/N) Σ_u ∫_0^1 altLaw N u (R(D) g(c)) (A) dc`.
* Maximum-statistic test with threshold `t`: reject iff `max_i Y_i > t`, region `maxTest N t`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- Null law: `N` iid chi-square(4) cells. -/
def nullLaw (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ => chi2 1)

/-- Coordinate laws under the alternative with planted cell `u`. -/
def altFam (N : ℕ) (u : Fin N) (lam : ℝ≥0) (i : Fin N) : Measure ℝ :=
  if i = u then ncx2 lam else chi2 1

instance (N : ℕ) (u : Fin N) (lam : ℝ≥0) (i : Fin N) : IsProbabilityMeasure (altFam N u lam i) := by
  unfold altFam; split_ifs <;> infer_instance

/-- Alternative: cell `u` noncentral chi-square(4, λ), all other cells chi-square(4), independent. -/
def altLaw (N : ℕ) (u : Fin N) (lam : ℝ≥0) : Measure (Fin N → ℝ) := Measure.pi (altFam N u lam)

/-- Rejection region of the maximum-statistic test: `max_i Y_i > t`. -/
def maxTest (N : ℕ) (t : ℝ) : Set (Fin N → ℝ) := {y | ∃ i, t < y i}

/-- Orientation factor `g(c) = ((1+c²)²/4 + c²)/0.8` (mean 1 over `c ~ U(0,1)`). -/
def gOrient (c : ℝ) : ℝ := ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / (8 / 10)

/-- Mean noncentrality at depth `D`: `R(D) = 0.16 · 2 · 0.75 · T / D²`, `T = 365 · 86400 s`. -/
def Rdepth (D : ℝ) : ℝ := (16 / 100) * 2 * (75 / 100) * (365 * 86400) / D ^ 2

/-- Noncentrality of a source at depth `D` with orientation parameter `c`. -/
def lamOf (D c : ℝ) : ℝ := Rdepth D * gOrient c

lemma gOrient_nonneg (c : ℝ) : 0 ≤ gOrient c := by unfold gOrient; positivity

lemma Rdepth_nonneg (D : ℝ) : 0 ≤ Rdepth D := by unfold Rdepth; positivity

lemma lamOf_nonneg (D c : ℝ) : 0 ≤ lamOf D c := mul_nonneg (Rdepth_nonneg D) (gOrient_nonneg c)

lemma gOrient_monotoneOn : MonotoneOn gOrient (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha' hab 2
  have h4 : (1 + a ^ 2) ^ 2 ≤ (1 + b ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold gOrient
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

lemma lamOf_monotoneOn (D : ℝ) : MonotoneOn (lamOf D) (Ici 0) := fun a ha b hb hab =>
  mul_le_mul_of_nonneg_left (gOrient_monotoneOn ha hb hab) (Rdepth_nonneg D)

/-- Population-averaged probability of a region `A`: `(1/N) Σ_u ∫_0^1 altLaw N u (λ(D,c)) A dc`. -/
def popPower (N : ℕ) (D : ℝ) (A : Set (Fin N → ℝ)) : ℝ≥0∞ :=
  ∑ u : Fin N, (N : ℝ≥0∞)⁻¹ * ∫⁻ c in Icc (0 : ℝ) 1, altLaw N u (lamOf D c).toNNReal A

/-! ## Size: union bound -/

/-- **Size of the max test** (union bound): `P₀(max_i Y_i > t) ≤ N · e^{-t/2}(1 + t/2)`. -/
theorem maxTest_size_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    nullLaw N (maxTest N t) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (chiSf 1 t) := by
  have hset : maxTest N t = ⋃ i, Function.eval i ⁻¹' Ioi t := by
    ext y; simp [maxTest, Pi.le_def]
  rw [hset]
  calc nullLaw N (⋃ i, Function.eval i ⁻¹' Ioi t)
      ≤ ∑ i, nullLaw N (Function.eval i ⁻¹' Ioi t) := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin N, ENNReal.ofReal (chiSf 1 t) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [nullLaw, (measurePreserving_eval (fun _ : Fin N => chi2 1) i).measure_preimage
          measurableSet_Ioi.nullMeasurableSet, chi2_Ioi 1 ht]
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (chiSf 1 t) := by simp

/-! ## Size: exact law of the maximum -/

instance (N : ℕ) : IsProbabilityMeasure (nullLaw N) := by unfold nullLaw; infer_instance

lemma chiSf_le_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : chiSf n t ≤ 1 := by
  have := chiSf_antitoneOn n (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rwa [chiSf_zero_right] at this

lemma maxTest_compl (N : ℕ) (t : ℝ) : (maxTest N t)ᶜ = Set.pi univ (fun _ => Iic t) := by
  ext y; simp [maxTest, Pi.le_def]

lemma measurableSet_maxTest (N : ℕ) (t : ℝ) : MeasurableSet (maxTest N t) := by
  have : maxTest N t = ⋃ i, Function.eval i ⁻¹' Ioi t := by ext y; simp [maxTest]
  rw [this]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i measurableSet_Ioi

/-- **Exact size of the max test**: `P₀(max_i Y_i > t) = 1 - (1 - e^{-t/2}(1 + t/2))^N`. -/
theorem maxTest_size_exact (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    nullLaw N (maxTest N t) = 1 - ENNReal.ofReal ((1 - chiSf 1 t) ^ N) := by
  have hS1 := chiSf_le_one 1 ht
  have hc : nullLaw N (maxTest N t)ᶜ = ENNReal.ofReal ((1 - chiSf 1 t) ^ N) := by
    rw [maxTest_compl, nullLaw, Measure.pi_pi]
    have hI : chi2 1 (Iic t) = ENNReal.ofReal (1 - chiSf 1 t) := by
      rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, chi2_Ioi 1 ht,
        ENNReal.ofReal_sub _ (chiSf_nonneg 1 ht), ENNReal.ofReal_one]
    simp only [hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by linarith)]
  rw [← hc, prob_compl_eq_one_sub (measurableSet_maxTest N t),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- Size `≤ α` from `(1 - S)^N ≥ 1 - α`. -/
theorem maxTest_size_le_of_pow (N : ℕ) {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α)
    (h : 1 - α ≤ (1 - chiSf 1 t) ^ N) : nullLaw N (maxTest N t) ≤ ENNReal.ofReal α := by
  rw [maxTest_size_exact N ht, tsub_le_iff_right]
  have hq : 0 ≤ (1 - chiSf 1 t) ^ N := pow_nonneg (by linarith [chiSf_le_one 1 ht]) N
  rw [← ENNReal.ofReal_add hα hq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Logarithmic criterion: `N S/(1-S) ≤ c` and `log(1-α) ≤ -c` give `(1-S)^N ≥ 1-α`. -/
lemma pow_ge_of_log (N : ℕ) {S c α : ℝ} (hS1 : S < 1) (hα1 : α < 1)
    (hc : N * S / (1 - S) ≤ c) (hlog : Real.log (1 - α) ≤ -c) : 1 - α ≤ (1 - S) ^ N := by
  have h1 : 0 < 1 - S := by linarith
  have hl : -(S / (1 - S)) ≤ Real.log (1 - S) := by
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : 1 - (1 - S)⁻¹ = -(S / (1 - S)) := by field_simp; ring
    linarith
  have key : -(N * S / (1 - S)) ≤ N * Real.log (1 - S) := by
    have h4 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    calc -(N * S / (1 - S)) = N * (-(S / (1 - S))) := by ring
      _ ≤ _ := h4
  have hlogpow : Real.log (1 - α) ≤ Real.log ((1 - S) ^ N) := by
    rw [Real.log_pow]
    linarith
  exact (Real.log_le_log_iff (by linarith) (pow_pos h1 N)).1 hlogpow

/-- `log(1 - 1/100) ≤ -(1/100 + (1/100)²/2 - (1/100)³/(1 - 1/100))`. -/
lemma log_one_sub_hundredth :
    Real.log (1 - 1 / 100) ≤ -(1 / 100 + (1 / 100) ^ 2 / 2 - (1 / 100) ^ 3 / (1 - 1 / 100)) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 100)
    (by rw [abs_of_pos (by norm_num)]; norm_num) 2
  rw [abs_of_pos (show (0 : ℝ) < 1 / 100 by norm_num)] at h
  have h2 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2 ⊢
  linarith

/-! ## Power: the planted cell alone -/

/-- Under the alternative, `P(max_i Y_i > t) ≥ P(Y_u > t) = Q(t; λ)`. -/
theorem maxTest_power_ge (N : ℕ) (u : Fin N) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Qtail t lam) ≤ altLaw N u lam (maxTest N t) := by
  calc ENNReal.ofReal (Qtail t lam) = ncx2 lam (Ioi t) := (ncx2_Ioi lam ht).symm
    _ = altLaw N u lam (Function.eval u ⁻¹' Ioi t) := by
        rw [altLaw, (measurePreserving_eval (altFam N u lam) u).measure_preimage
          measurableSet_Ioi.nullMeasurableSet]
        simp [altFam]
    _ ≤ altLaw N u lam (maxTest N t) := measure_mono (fun y hy => ⟨u, hy⟩)

/-! ## Monotone Riemann bracket over the orientation variable -/

/-- Left Riemann sums of a monotone minorant bound a lower integral from below. -/
theorem riemann_lower (f : ℝ → ℝ≥0∞) (b : ℝ → ℝ) (hb : MonotoneOn b (Icc 0 1))
    (hf : ∀ c ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ≤ f c) (M : ℕ) (hM : 0 < M) :
    ENNReal.ofReal ((∑ k ∈ Finset.range M, b (k / M)) / M) ≤ ∫⁻ c in Icc (0 : ℝ) 1, f c := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ K : ℕ, K ≤ M →
      ENNReal.ofReal ((∑ k ∈ Finset.range K, b (k / M)) / M) ≤
        ∫⁻ c in Ico (0 : ℝ) (K / M), f c := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hK' : K < M := hK
      have hKle : (K : ℝ) / M ≤ ((K + 1 : ℕ) : ℝ) / M := by
        apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
      have h0 : (0 : ℝ) ≤ (K : ℝ) / M := by positivity
      have hunion : Ico (0 : ℝ) (((K + 1 : ℕ) : ℝ) / M) =
          Ico (0 : ℝ) (K / M) ∪ Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M) :=
        (Ico_union_Ico_eq_Ico h0 hKle).symm
      rw [hunion, lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      -- the new piece
      have hpiece : ENNReal.ofReal (b (K / M) / M) ≤
          ∫⁻ c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), f c := by
        have hconst : ∫⁻ _c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), ENNReal.ofReal (b (K / M))
            ≤ ∫⁻ c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), f c := by
          refine setLIntegral_mono' measurableSet_Ico fun c hc => ?_
          have hc1 : c ∈ Icc (0 : ℝ) 1 := by
            refine ⟨le_trans h0 hc.1, le_trans (le_of_lt hc.2) ?_⟩
            rw [div_le_one hMpos]; exact_mod_cast hK
          have hK0 : (K : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
            refine ⟨h0, ?_⟩
            rw [div_le_one hMpos]; exact_mod_cast hK'.le
          exact le_trans (ENNReal.ofReal_le_ofReal (hb hK0 hc1 hc.1)) (hf c hc1)
        refine le_trans (le_of_eq ?_) hconst
        rw [setLIntegral_const, Real.volume_Ico]
        have : ((K + 1 : ℕ) : ℝ) / M - K / M = 1 / M := by push_cast; ring
        rw [this, ← ENNReal.ofReal_mul' (show (0 : ℝ) ≤ 1 / M by positivity)]
        congr 1
        ring
      calc ENNReal.ofReal ((∑ k ∈ Finset.range (K + 1), b (k / M)) / M)
          = ENNReal.ofReal ((∑ k ∈ Finset.range K, b (k / M)) / M + b (K / M) / M) := by
            rw [Finset.sum_range_succ, add_div]
        _ ≤ ENNReal.ofReal ((∑ k ∈ Finset.range K, b (k / M)) / M) +
              ENNReal.ofReal (b (K / M) / M) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add (ih (Nat.le_of_succ_le hK)) hpiece
  calc ENNReal.ofReal ((∑ k ∈ Finset.range M, b (k / M)) / M)
      ≤ ∫⁻ c in Ico (0 : ℝ) (M / M), f c := key M le_rfl
    _ ≤ ∫⁻ c in Icc (0 : ℝ) 1, f c := by
        rw [div_self hMpos.ne']
        exact lintegral_mono_set Ico_subset_Icc_self

/-! ## Main reduction -/

/-- **Q1 reduction.** If `N · e^{-t/2}(1+t/2) ≤ α` and the certified left Riemann sum of the monotone
lower bound `Bnd J t` over `M` orientation points is at least `p`, then the maximum-statistic test
with threshold `t` has size `≤ α` and population-averaged power `≥ p` at depth `D`. -/
theorem maxTest_achieves (N : ℕ) [NeZero N] (J M : ℕ) (hM : 0 < M) (D t α p : ℝ) (ht : 0 ≤ t)
    (hsize : (N : ℝ) * chiSf 1 t ≤ α)
    (hpow : p ≤ (∑ k ∈ Finset.range M, Bnd J t (lamOf D (k / M))) / M) :
    nullLaw N (maxTest N t) ≤ ENNReal.ofReal α ∧ ENNReal.ofReal p ≤ popPower N D (maxTest N t) := by
  constructor
  · calc nullLaw N (maxTest N t) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (chiSf 1 t) := maxTest_size_le N ht
      _ = ENNReal.ofReal ((N : ℝ) * chiSf 1 t) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hsize
  · -- each planted cell contributes at least the Riemann bound
    have hcell : ∀ u : Fin N, ENNReal.ofReal p ≤
        ∫⁻ c in Icc (0 : ℝ) 1, altLaw N u (lamOf D c).toNNReal (maxTest N t) := by
      intro u
      refine le_trans (ENNReal.ofReal_le_ofReal hpow) ?_
      refine riemann_lower _ (fun c => Bnd J t (lamOf D c)) ?_ ?_ M hM
      · intro a ha b hb hab
        exact Bnd_monotoneOn J ht (lamOf_nonneg D a) (lamOf_nonneg D b)
          (lamOf_monotoneOn D ha.1 hb.1 hab)
      · intro c _
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (maxTest_power_ge N u _ ht)
        rw [Real.coe_toNNReal _ (lamOf_nonneg D c)]
        exact Bnd_le_Qtail J ht (lamOf_nonneg D c)
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne N]
    calc ENNReal.ofReal p = ∑ _u : Fin N, (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
      _ ≤ popPower N D (maxTest N t) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hcell u) bot_le

/-- **Q1 reduction, exact max law.** Same as `maxTest_achieves` with the size condition
`(1 - e^{-t/2}(1+t/2))^N ≥ 1 - α` (exact law of the maximum instead of the union bound). -/
theorem maxTest_achieves_exact (N : ℕ) [NeZero N] (J M : ℕ) (hM : 0 < M) (D t α p : ℝ) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (hsize : 1 - α ≤ (1 - chiSf 1 t) ^ N)
    (hpow : p ≤ (∑ k ∈ Finset.range M, Bnd J t (lamOf D (k / M))) / M) :
    nullLaw N (maxTest N t) ≤ ENNReal.ofReal α ∧ ENNReal.ofReal p ≤ popPower N D (maxTest N t) :=
  ⟨maxTest_size_le_of_pow N ht hα hsize,
    (maxTest_achieves N J M hM D t ((N : ℝ) * chiSf 1 t) p ht le_rfl hpow).2⟩

end GwQ1

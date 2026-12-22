-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Simulation

/-!
# Robust power is bounded by the jet moment

For each noise input `x` that is `Regular` up to `M`
and whose run halts with `false` within `M` steps, `simulate` shows
`RobustAlarm (x + s λ) ⇒ jetSum P x (s λ) M > θ`; by Markov over `λ` (the map `λ ↦ jetSum` is
measurable: for fixed `x` the trace is fixed and `jetCoeff` is a continuous function of `s`, a
polynomial of degree `l`),
`μ{λ : RobustAlarm} ≤ E_λ[jetSum] / θ`. Each term:
`E_λ |a_{w,l}|^{12/l} = E_λ |T(s,…,s)|^{12/l} / (l!)^{12/l} ≤ Φ · (mfrob2 T)^{6/l} / (l!)^{12/l}
 ≤ Φ · K^{12/l}` (with `T = ∇ˡ f_w(x)`, `√(mfrob2 T) ≤ K l!` from `Regular`), and `K^{12/l} ≤ K¹²`
(`K ≥ 1`). At most `M` steps with at most `m` arguments and 5 orders: `E_λ jetSum ≤ 5 M m Φ K¹²`.
Then integrate over `x` (lintegral of the pointwise bound; no measurability of `RobustAlarm`
needed).

`hext` is the k-linear footprint of the signal family: for `k = 2` it is the sixth-moment footprint.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d m : ℕ}

/-- One step of the fault-free run, unfolded (definitional). -/
private lemma run0_succ' (P : Prog m) (x : Sp d) (k : ℕ) :
    run0 P x (k + 1) = pstep P x (fun _ _ => 0) (fun _ => 0) k (run0 P x k) := rfl

/-- Halting is permanent: once the fault-free run has output, it keeps that output. -/
private lemma out_some_mono (P : Prog m) (x : Sp d) {n : ℕ} {b : Bool}
    (h : (run0 P x n).out = some b) (j : ℕ) : (run0 P x (n + j)).out = some b := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    show (run0 P x (n + j + 1)).out = some b
    simp [run0_succ', pstep, ih]

/-- The not-halted events of the fault-free run decrease in the step count, so
`P₀(not halted after M steps) ≤ expWork / M`. -/
private lemma out_none_le (P : Prog m) {M : ℕ} (hM : 1 ≤ M) :
    γ d {x | (run0 P x M).out = none} ≤ expWork (d := d) P / (M : ℝ≥0∞) := by
  have hmono : ∀ n ≤ M, {x : Sp d | (run0 P x M).out = none} ⊆
      {x | (run0 P x n).out = none} := by
    intro n hn x hx
    by_contra h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    have h2 := out_some_mono P x hb (M - n)
    rw [show n + (M - n) = M by omega, hx] at h2
    simp at h2
  have hsum : (M : ℝ≥0∞) * γ d {x | (run0 P x M).out = none} ≤ expWork (d := d) P := by
    calc (M : ℝ≥0∞) * γ d {x | (run0 P x M).out = none}
        = ∑ n ∈ Finset.range M, γ d {x : Sp d | (run0 P x M).out = none} := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range M, γ d {x | (run0 P x n).out = none} :=
          Finset.sum_le_sum fun n hn => measure_mono (hmono n (by simp at hn; omega))
      _ ≤ ∑' n, γ d {x | (run0 P x n).out = none} := sum_le_tsum _
      _ = expWork (d := d) P := rfl
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl (ENNReal.natCast_ne_top M))).2
    (by rw [mul_comm]; exact hsum)

/-- The stepwise argument set has at most `m` elements. -/
private lemma card_stepArgs_le (P : Prog m) (x : Sp d) (k : ℕ) : (stepArgs P x k).card ≤ m := by
  unfold stepArgs
  split
  · simp
  · split
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
    · simp

/-- The jet coefficient is continuous in the signal (a continuous multilinear form on the
diagonal). -/
private lemma continuous_jetCoeff (P : Prog m) (x : Sp d) (M w l : ℕ) :
    Continuous fun s : Sp d => jetCoeff P x M w l s := by
  unfold jetCoeff
  have hT : Continuous fun s : Sp d =>
      iteratedFDeriv ℝ l (wireFun P x M w) x (fun _ => s) :=
    (map_continuous (iteratedFDeriv ℝ l (wireFun P x M w) x)).comp (continuous_pi fun _ => continuous_id)
  exact hT.div_const _

/-- The summed twelfth-power jet size is continuous in the signal. -/
private lemma continuous_jetSum (P : Prog m) (x : Sp d) (M : ℕ) :
    Continuous fun s : Sp d => jetSum P x s M := by
  unfold jetSum
  refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun w _ =>
    continuous_finsetSum _ fun l _ => ?_
  exact ((continuous_jetCoeff P x M w l).abs).rpow_const fun _ => Or.inr (by positivity)

/-- Real inequality behind one term: `a^{6/l} / L^{12/l} ≤ K^{12}` when `√a ≤ K L`, `K ≥ 1`. -/
private lemma rpow_term_le {K : ℝ} (hK : 1 ≤ K) {l : ℕ} (hl1 : 1 ≤ l) {a L : ℝ}
    (ha : 0 ≤ a) (hL : 0 < L) (hsq : Real.sqrt a ≤ K * L) :
    a ^ ((6 : ℝ) / l) * (L ^ ((12 : ℝ) / l))⁻¹ ≤ K ^ 12 := by
  have hK0 : 0 ≤ K := by linarith
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : a ≤ (K * L) ^ 2 := (Real.sqrt_le_iff.1 hsq).2
  have h2 : a ^ ((6 : ℝ) / l) ≤ ((K * L) ^ 2) ^ ((6 : ℝ) / l) :=
    Real.rpow_le_rpow ha h1 (by positivity)
  have h3 : ((K * L) ^ 2) ^ ((6 : ℝ) / l) = K ^ ((12 : ℝ) / l) * L ^ ((12 : ℝ) / l) := by
    rw [← Real.mul_rpow hK0 hL.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hLp : 0 < L ^ ((12 : ℝ) / l) := Real.rpow_pos_of_pos hL _
  have h4 : a ^ ((6 : ℝ) / l) * (L ^ ((12 : ℝ) / l))⁻¹ ≤ K ^ ((12 : ℝ) / l) := by
    calc a ^ ((6 : ℝ) / l) * (L ^ ((12 : ℝ) / l))⁻¹
        ≤ (K ^ ((12 : ℝ) / l) * L ^ ((12 : ℝ) / l)) * (L ^ ((12 : ℝ) / l))⁻¹ :=
          mul_le_mul_of_nonneg_right (h2.trans h3.le) (inv_nonneg.2 hLp.le)
      _ = K ^ ((12 : ℝ) / l) := mul_inv_cancel_right₀ hLp.ne' _
  have h5 : K ^ ((12 : ℝ) / l) ≤ K ^ (12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK (div_le_self (by norm_num) hl1')
  have h6 : K ^ (12 : ℝ) = K ^ 12 := by
    exact_mod_cast Real.rpow_natCast K 12
  exact h4.trans (h5.trans h6.le)

/-- One jet term: the lintegral of the twelfth power of the `l`-th jet coefficient is at most
`Φ K¹²`, from the footprint bound `hext` and the Regular bound `√(mfrob2 T) ≤ K l!`. -/
private lemma term_bound {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (s : Λ → Sp d)
    {K : ℝ} (hK : 1 ≤ K) {l : ℕ} (hl1 : 1 ≤ l) {Φ : ℝ≥0∞}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ)
    (hsq : Real.sqrt (mfrob2 T) ≤ K * (Nat.factorial l : ℝ))
    (hext : ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
      Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l))) :
    ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q) / (Nat.factorial l : ℝ)| ^ ((12 : ℝ) / l)) ∂μ ≤
      Φ * ENNReal.ofReal (K ^ 12) := by
  have hL : 0 < (Nat.factorial l : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos l)
  have hpt : ∀ q, ENNReal.ofReal (|T (fun _ => s q) / (Nat.factorial l : ℝ)| ^ ((12 : ℝ) / l)) =
      ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) *
        ENNReal.ofReal (((Nat.factorial l : ℝ) ^ ((12 : ℝ) / l))⁻¹) := by
    intro q
    rw [← ENNReal.ofReal_mul (by positivity), abs_div, abs_of_pos hL,
      Real.div_rpow (abs_nonneg _) hL.le, div_eq_mul_inv]
  have hfrob : 0 ≤ mfrob2 T := by unfold mfrob2; positivity
  calc ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q) / (Nat.factorial l : ℝ)| ^ ((12 : ℝ) / l)) ∂μ
      = ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) *
          ENNReal.ofReal (((Nat.factorial l : ℝ) ^ ((12 : ℝ) / l))⁻¹) ∂μ :=
        lintegral_congr fun q => hpt q
    _ = (∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ) *
          ENNReal.ofReal (((Nat.factorial l : ℝ) ^ ((12 : ℝ) / l))⁻¹) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l))) *
          ENNReal.ofReal (((Nat.factorial l : ℝ) ^ ((12 : ℝ) / l))⁻¹) :=
        by gcongr
    _ = Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l) *
          ((Nat.factorial l : ℝ) ^ ((12 : ℝ) / l))⁻¹) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hfrob _)]
    _ ≤ Φ * ENNReal.ofReal (K ^ 12) :=
        by
          gcongr
          exact rpow_term_le hK hl1 hfrob hL hsq

/-- The expected jet size of one fixed noise input, integrated over the signal prior:
`∫⁻ ∑ jet terms ≤ M m · 5 · Φ K¹²` whenever the trace of `x` is `Regular` up to `M`. -/
private lemma jet_lintegral_le {Λ : Type*} [MeasurableSpace Λ] (P : Prog m) (μ : Measure Λ)
    (s : Λ → Sp d) (hs : Measurable s) (M : ℕ) {K : ℝ} (hK : 1 ≤ K) (x : Sp d)
    (hreg : Regular P x M K) {Φ : ℝ≥0∞}
    (hext : ∀ l, 1 ≤ l → l ≤ 5 →
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
        ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
          Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l))) :
    ∫⁻ q, ENNReal.ofReal (jetSum P x (s q) M) ∂μ ≤
      (M : ℝ≥0∞) * ((m : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12)))) := by
  have hcont : ∀ w l, Continuous fun z : Sp d => |jetCoeff P x M w l z| ^ ((12 : ℝ) / l) :=
    fun w l => ((continuous_jetCoeff P x M w l).abs).rpow_const fun _ => Or.inr (by positivity)
  have hterm : ∀ w l, Measurable fun q =>
      ENNReal.ofReal (|jetCoeff P x M w l (s q)| ^ ((12 : ℝ) / l)) :=
    fun w l => ((hcont w l).measurable.comp hs).ennreal_ofReal
  have hdec : ∀ q, ENNReal.ofReal (jetSum P x (s q) M) =
      ∑ k ∈ Finset.range M, ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5,
        ENNReal.ofReal (|jetCoeff P x M w l (s q)| ^ ((12 : ℝ) / l)) := by
    intro q
    unfold jetSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => by positivity)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
  have hbound : ∀ k ∈ Finset.range M, ∀ w ∈ stepArgs P x k, ∀ l ∈ Finset.Icc 1 5,
      ∫⁻ q, ENNReal.ofReal (|jetCoeff P x M w l (s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
        Φ * ENNReal.ofReal (K ^ 12) := by
    intro k hk w hw l hl
    rw [Finset.mem_Icc] at hl
    have hkM : k < M := Finset.mem_range.1 hk
    unfold jetCoeff
    exact term_bound μ s hK hl.1 _ (hreg.2 k hkM w hw l hl.1 hl.2)
      (hext l hl.1 hl.2 _)
  simp_rw [hdec]
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun w _ =>
    Finset.measurable_sum _ fun l _ => hterm w l]
  calc ∑ k ∈ Finset.range M, ∫⁻ q, ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5,
        ENNReal.ofReal (|jetCoeff P x M w l (s q)| ^ ((12 : ℝ) / l)) ∂μ
      = ∑ k ∈ Finset.range M, ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5,
          ∫⁻ q, ENNReal.ofReal (|jetCoeff P x M w l (s q)| ^ ((12 : ℝ) / l)) ∂μ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_finsetSum _ fun w _ => Finset.measurable_sum _ fun l _ => hterm w l]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [lintegral_finsetSum _ fun l _ => hterm w l]
    _ ≤ ∑ k ∈ Finset.range M, ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5,
          Φ * ENNReal.ofReal (K ^ 12) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun w hw =>
          Finset.sum_le_sum fun l hl => hbound k hk w hw l hl
    _ ≤ ∑ k ∈ Finset.range M, ((m : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12)))) :=
        Finset.sum_le_sum fun k _ => by
          have hc : ((stepArgs P x k).card : ℝ≥0∞) ≤ m := by
            exact_mod_cast card_stepArgs_le P x k
          have h5 : ((Finset.Icc 1 5).card : ℝ≥0∞) = 5 := by simp
          calc ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5, Φ * ENNReal.ofReal (K ^ 12)
              = ((stepArgs P x k).card : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12))) := by
                simp only [Finset.sum_const, nsmul_eq_mul, h5]
            _ ≤ (m : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12))) := by gcongr
    _ = (M : ℝ≥0∞) * ((m : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12)))) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem robust_power_le {Λ : Type*} [MeasurableSpace Λ] (P : Prog m) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s) (M : ℕ) {K τ θ : ℝ}
    (hK : 1 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (h1 : 5 * θ ^ ((1 : ℝ) / 12) ≤ τ) (h2 : 5 * θ ^ ((1 : ℝ) / 12) * K < 1)
    (h3 : jetC * K * Real.sqrt θ ≤ τ) (Φ : ℝ≥0∞)
    (hext : ∀ l, 1 ≤ l → l ≤ 5 →
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
        ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
          Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l))) :
    ∫⁻ x, μ {q | RobustAlarm P (x + s q) τ} ∂(γ d) ≤
      γ d {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} +
        5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ := by
  set B : ℝ≥0∞ := 5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ
    with hB
  -- Markov on the good inputs: the alarm needs a large jet sum, which is unlikely in the signal prior
  have hgood : ∀ x, Regular P x M K → (run0 P x M).out = some false →
      μ {q | RobustAlarm P (x + s q) τ} ≤ B := by
    intro x hreg hhalt
    have hsub : {q | RobustAlarm P (x + s q) τ} ⊆
        {q | ENNReal.ofReal θ ≤ ENNReal.ofReal (jetSum P x (s q) M)} := by
      intro q hq
      apply ENNReal.ofReal_le_ofReal
      by_contra hle
      exact simulate P x (s q) M hK hreg hhalt (le_of_lt (not_le.1 hle)) hθ0.le hθ1 h1 h2 h3 hq
    have hmeas : AEMeasurable (fun q => ENNReal.ofReal (jetSum P x (s q) M)) μ :=
      (ENNReal.measurable_ofReal.comp ((continuous_jetSum P x M).measurable.comp hs)).aemeasurable
    calc μ {q | RobustAlarm P (x + s q) τ}
        ≤ μ {q | ENNReal.ofReal θ ≤ ENNReal.ofReal (jetSum P x (s q) M)} := measure_mono hsub
      _ ≤ (∫⁻ q, ENNReal.ofReal (jetSum P x (s q) M) ∂μ) / ENNReal.ofReal θ :=
          meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 hθ0).ne' ENNReal.ofReal_ne_top
      _ ≤ ((M : ℝ≥0∞) * ((m : ℝ≥0∞) * (5 * (Φ * ENNReal.ofReal (K ^ 12))))) /
            ENNReal.ofReal θ :=
          ENNReal.div_le_div_right (jet_lintegral_le P μ s hs M hK x hreg hext) _
      _ = B := by rw [hB]; congr 1; ring
  -- pointwise bound by the indicator of a measurable superset of the bad set, plus `B`
  set S := toMeasurable (γ d) {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} with hS
  have hpt : ∀ x, μ {q | RobustAlarm P (x + s q) τ} ≤ S.indicator 1 x + B := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (prob_le_one).trans le_self_add
    · rw [Set.indicator_of_notMem hx, zero_add]
      have hRO : Regular P x M K ∧ (run0 P x M).out = some false := by
        by_contra h
        exact hx (subset_toMeasurable _ _ h)
      exact hgood x hRO.1 hRO.2
  calc ∫⁻ x, μ {q | RobustAlarm P (x + s q) τ} ∂(γ d)
      ≤ ∫⁻ x, (S.indicator 1 x + B) ∂(γ d) := lintegral_mono hpt
    _ = γ d S + B := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), lintegral_const, measure_univ,
          mul_one]
    _ = γ d {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} + B := by
        rw [hS, measure_toMeasurable]

/-- The work form: `π ≤ α + ρ + E₀[W]/M + 5 M m Φ K¹² / θ` for every cutoff `M ≥ 1`, where
`α` bounds the null alarm probability, `ρ` the probability of an irregular trace, and
`E₀[W] = expWork P`. (`P₀(not halted after M steps) ≤ expWork / M` since the not-halted sets
decrease in `n`.) -/
theorem robust_power_work {Λ : Type*} [MeasurableSpace Λ] (P : Prog m) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s) (M : ℕ) (hM : 1 ≤ M)
    {K τ θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (h1 : 5 * θ ^ ((1 : ℝ) / 12) ≤ τ) (h2 : 5 * θ ^ ((1 : ℝ) / 12) * K < 1)
    (h3 : jetC * K * Real.sqrt θ ≤ τ) (Φ π α ρ : ℝ≥0∞)
    (hext : ∀ l, 1 ≤ l → l ≤ 5 →
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
        ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
          Φ * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l)))
    (hpow : π ≤ ∫⁻ x, μ {q | RobustAlarm P (x + s q) τ} ∂(γ d))
    (hα : γ d {x | ∃ n, (run0 P x n).out = some true} ≤ α)
    (hirr : γ d {x | ¬ Regular P x M K} ≤ ρ) :
    π ≤ α + ρ + expWork (d := d) P / (M : ℝ≥0∞) +
      5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ := by
  have hsub : {x : Sp d | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} ⊆
      {x | ¬ Regular P x M K} ∪
        ({x | ∃ n, (run0 P x n).out = some true} ∪ {x | (run0 P x M).out = none}) := by
    intro x hx
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_cases hR : Regular P x M K
    · right
      rcases hc : (run0 P x M).out with _ | b
      · exact Or.inr rfl
      · cases b
        · exact absurd ⟨hR, hc⟩ hx
        · exact Or.inl ⟨M, hc⟩
    · exact Or.inl hR
  have hev : γ d {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} ≤
      ρ + (α + expWork (d := d) P / (M : ℝ≥0∞)) := by
    calc γ d {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)}
        ≤ γ d ({x | ¬ Regular P x M K} ∪
            ({x | ∃ n, (run0 P x n).out = some true} ∪ {x | (run0 P x M).out = none})) :=
          measure_mono hsub
      _ ≤ γ d {x | ¬ Regular P x M K} +
            (γ d {x | ∃ n, (run0 P x n).out = some true} + γ d {x | (run0 P x M).out = none}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ρ + (α + expWork (d := d) P / (M : ℝ≥0∞)) :=
          add_le_add hirr (add_le_add hα (out_none_le P hM))
  calc π ≤ ∫⁻ x, μ {q | RobustAlarm P (x + s q) τ} ∂(γ d) := hpow
    _ ≤ γ d {x | ¬ (Regular P x M K ∧ (run0 P x M).out = some false)} +
          5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ :=
        robust_power_le P μ s hs M hK hθ0 hθ1 h1 h2 h3 Φ hext
    _ ≤ (ρ + (α + expWork (d := d) P / (M : ℝ≥0∞))) +
          5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ :=
        add_le_add hev le_rfl
    _ = α + ρ + expWork (d := d) P / (M : ℝ≥0∞) +
          5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * Φ * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal θ := by
        ac_rfl

end GwExponent

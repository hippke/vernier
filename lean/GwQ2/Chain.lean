-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q2 : the logical chain of the impossibility certificate for D90 = 145.6.
Every lemma here is model-agnostic; `GwQ2/Final.lean` assembles them with the certified numbers.
-/
import Mathlib
import GwQ2.NeymanPearson

noncomputable section

namespace GwQ2

open MeasureTheory ProbabilityTheory Real Finset TauCeti

/-! ### 1. Neyman–Pearson step -/

section NP
variable {X : Type*} [MeasurableSpace X]

/-- If the likelihood-ratio event `{c p₀ ≤ p₁}` has probability at least `α` under `P₀`, then every
test of size at most `α` has power at most `P₁ {c p₀ ≤ p₁}`. -/
theorem power_le_of_lr_size {μ P₀ P₁ : Measure X} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁)
    {c α : ℝ} (hc : 0 ≤ c) {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) (hsize : ∫ x, ψ x ∂P₀ ≤ α)
    (hlr : α ≤ P₀.real {x | c * p₀ x ≤ p₁ x}) :
    ∫ x, ψ x ∂P₁ ≤ P₁.real {x | c * p₀ x ≤ p₁ x} := by
  set E := {x | c * p₀ x ≤ p₁ x} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le (measurable_const.mul h₀.measurable) h₁.measurable
  have hφ : IsStatisticalTest (E.indicator (1 : X → ℝ)) :=
    isStatisticalTest_indicator_one_iff.2 hEm
  have key := GwTradeoff.np_fundamental h₀ h₁ hφ hψ (c := c)
    (ae_of_all _ fun x hx => by
      have : x ∈ E := le_of_lt hx
      simp [this])
    (ae_of_all _ fun x hx => by
      have : x ∉ E := fun h => absurd h (not_le.2 hx)
      simp [this])
  rw [integral_indicator_one hEm, integral_indicator_one hEm] at key
  nlinarith [mul_nonneg hc (sub_nonneg.2 (hsize.trans hlr))]

/-- **NP impossibility.** `P₁ = P₀.withDensity L` (`L` the likelihood ratio). If the LR threshold event
`{c ≤ L}` has `P₀`-probability at least `α` and `P₁`-probability below `β`, then no test of size at
most `α` has power `β` or more. -/
theorem np_impossible (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsFiniteMeasure P₁]
    (L : X → ℝ) (hL : Measurable L) (hL0 : ∀ x, 0 ≤ L x)
    (hP₁ : P₁ = P₀.withDensity fun x => ENNReal.ofReal (L x))
    {c α β : ℝ} (hc : 0 ≤ c) (hsize : α ≤ P₀.real {x | c ≤ L x})
    (hpow : P₁.real {x | c ≤ L x} < β) :
    ∀ ψ : X → ℝ, IsStatisticalTest ψ → ∫ x, ψ x ∂P₀ ≤ α → ∫ x, ψ x ∂P₁ < β := by
  intro ψ hψ hψα
  have h₀ : HasDensity P₀ P₀ (fun _ => (1 : ℝ)) :=
    ⟨measurable_const, ae_of_all _ fun _ => zero_le_one, by simp⟩
  have h₁ : HasDensity P₁ P₀ L := ⟨hL, ae_of_all _ hL0, hP₁⟩
  have := power_le_of_lr_size h₀ h₁ hc hψ hψα (by simpa using hsize)
  simp only [mul_one] at this
  linarith

end NP

/-! ### 2. Splitting the statistic: low part + rounded high part -/

section Split
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]

/-- Size side: `S = A + B`, `B ≥ Blo`. Then
`P(S ≥ a + x) ≥ P(Blo ≥ x + e) - P(A < a - e)`. -/
theorem size_split (S A B Blo : Ω → ℝ) (hS : ∀ ω, S ω = A ω + B ω) (hB : ∀ ω, Blo ω ≤ B ω)
    (a x e : ℝ) :
    P.real {ω | x + e ≤ Blo ω} - P.real {ω | A ω < a - e} ≤ P.real {ω | a + x ≤ S ω} := by
  have hsub : {ω | x + e ≤ Blo ω} ⊆ {ω | a + x ≤ S ω} ∪ {ω | A ω < a - e} := by
    intro ω hω
    by_cases h : A ω < a - e
    · exact Or.inr h
    · left
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hS]; linarith [hB ω, not_lt.1 h]
  have := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)
  linarith

/-- Power side: `S = A + B + V`, `B ≤ Bup`. Then
`P(S ≥ a + x) ≤ P(Bup + V ≥ x - e) + P(A > a + e)`. -/
theorem power_split (S A B Bup V : Ω → ℝ) (hS : ∀ ω, S ω = A ω + B ω + V ω)
    (hB : ∀ ω, B ω ≤ Bup ω) (a x e : ℝ) :
    P.real {ω | a + x ≤ S ω} ≤ P.real {ω | x - e ≤ Bup ω + V ω} + P.real {ω | a + e < A ω} := by
  have hsub : {ω | a + x ≤ S ω} ⊆ {ω | x - e ≤ Bup ω + V ω} ∪ {ω | a + e < A ω} := by
    intro ω hω
    by_cases h : a + e < A ω
    · exact Or.inr h
    · left
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hS] at hω; linarith [hB ω, not_lt.1 h]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)

/-- Monotone rounding on one grid cell: if `Λ` is monotone on `[y₀, y₁]`, `a ≤ Λ y₀` and
`Λ y₁ ≤ c`, then `a ≤ Λ y ≤ c` for `y ∈ [y₀, y₁]`. -/
theorem round_bracket (Λ : ℝ → ℝ) {y₀ y₁ a c : ℝ} (hΛ : MonotoneOn Λ (Set.Icc y₀ y₁))
    (ha : a ≤ Λ y₀) (hc : Λ y₁ ≤ c) {y : ℝ} (hy : y ∈ Set.Icc y₀ y₁) : a ≤ Λ y ∧ Λ y ≤ c :=
  ⟨ha.trans (hΛ ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1),
   (hΛ hy ⟨hy.1.trans hy.2, le_rfl⟩ hy.2).trans hc⟩

end Split

/-! ### 3. Chernoff bounds for the low cells with the exact log-MGF bound -/

section Chernoff
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hB ω)

/-- `E e^{t X} = 1 + t E X + E (e^{tX} - 1 - tX)` for bounded measurable `X`. -/
lemma mgf_eq_split {Xf : Ω → ℝ} (hX : Measurable Xf) {b : ℝ} (hb : ∀ ω, 0 ≤ Xf ω ∧ Xf ω ≤ b)
    (t : ℝ) :
    mgf Xf P t = 1 + t * ∫ ω, Xf ω ∂P + ∫ ω, (exp (t * Xf ω) - 1 - t * Xf ω) ∂P := by
  have hXi : Integrable Xf P := integrable_of_bdd hX (B := b) fun ω => by
    rw [abs_of_nonneg (hb ω).1]; exact (hb ω).2
  have hEi : Integrable (fun ω => exp (t * Xf ω)) P :=
    integrable_of_bdd ((hX.const_mul t).exp) (B := exp (|t| * b)) fun ω => by
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_exp.2
      calc t * Xf ω ≤ |t * Xf ω| := le_abs_self _
        _ = |t| * Xf ω := by rw [abs_mul, abs_of_nonneg (hb ω).1]
        _ ≤ |t| * b := mul_le_mul_of_nonneg_left (hb ω).2 (abs_nonneg t)
  have hφi : Integrable (fun ω => exp (t * Xf ω) - 1 - t * Xf ω) P :=
    (hEi.sub (integrable_const 1)).sub (hXi.const_mul t)
  have : (fun ω => exp (t * Xf ω)) =
      fun ω => (exp (t * Xf ω) - 1 - t * Xf ω) + (1 + t * Xf ω) := by
    funext ω; ring
  have h2 : Integrable (fun ω => 1 + t * Xf ω) P := (integrable_const 1).add (hXi.const_mul t)
  have h3 : Integrable (fun ω => t * Xf ω) P := hXi.const_mul t
  rw [mgf, this, integral_add hφi h2, integral_add (integrable_const 1) h3, integral_const_mul]
  simp
  ring

/-- **Chernoff, upper tail.** `X i` independent, `0 ≤ X i ≤ b`, mean `m`, and
`E(e^{θX} - 1 - θX) ≤ E`. Then `P(∑ X ≥ n m + ε) ≤ exp(-θ ε + n E)`. -/
theorem chernoff_upper (s : Finset ι) (X : ι → Ω → ℝ) (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) {b : ℝ} (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ b)
    {m θ E ε : ℝ} (hθ : 0 ≤ θ) (hm : ∀ i ∈ s, ∫ ω, X i ω ∂P = m)
    (hE : ∀ i ∈ s, ∫ ω, (exp (θ * X i ω) - 1 - θ * X i ω) ∂P ≤ E) :
    P.real {ω | (s.card : ℝ) * m + ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-θ * ε + s.card * E) := by
  classical
  have hsm : Measurable (∑ i ∈ s, X i) := by
    have := Finset.measurable_sum s fun i _ => hmeas i
    convert this using 1; funext ω; simp [Finset.sum_apply]
  have hint : Integrable (fun ω => exp (θ * (∑ i ∈ s, X i) ω)) P := by
    refine integrable_of_bdd ((hsm.const_mul θ).exp) (B := exp (θ * (s.card * b))) fun ω => ?_
    rw [abs_of_pos (exp_pos _)]
    apply exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hθ
    rw [Finset.sum_apply]
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, b := Finset.sum_le_sum fun i _ => (hb i ω).2
      _ = s.card * b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) ((s.card : ℝ) * m + ε) hθ hint
  rw [hind.mgf_sum hmeas] at h1
  have hmgf : ∀ i ∈ s, mgf (X i) P θ ≤ exp (θ * m + E) := by
    intro i hi
    rw [mgf_eq_split (hmeas i) (hb i) θ, hm i hi]
    calc 1 + θ * m + ∫ ω, (exp (θ * X i ω) - 1 - θ * X i ω) ∂P ≤ (θ * m + E) + 1 := by
          linarith [hE i hi]
      _ ≤ exp (θ * m + E) := add_one_le_exp _
  have hprod : ∏ i ∈ s, mgf (X i) P θ ≤ exp (s.card * (θ * m + E)) := by
    calc ∏ i ∈ s, mgf (X i) P θ ≤ ∏ _i ∈ s, exp (θ * m + E) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) hmgf
      _ = exp (s.card * (θ * m + E)) := by rw [Finset.prod_const, ← Real.exp_natCast_mul]
  have hset : {ω | (s.card : ℝ) * m + ε ≤ ∑ i ∈ s, X i ω} =
      {ω | (s.card : ℝ) * m + ε ≤ (∑ i ∈ s, X i) ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  calc _ ≤ exp (-θ * ((s.card : ℝ) * m + ε)) * ∏ i ∈ s, mgf (X i) P θ := h1
    _ ≤ exp (-θ * ((s.card : ℝ) * m + ε)) * exp (s.card * (θ * m + E)) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-θ * ε + s.card * E) := by rw [← exp_add]; congr 1; ring

/-- **Chernoff, lower tail.** Same setting, with `E(e^{-θX} - 1 + θX) ≤ E`:
`P(∑ X ≤ n m - ε) ≤ exp(-θ ε + n E)`. -/
theorem chernoff_lower (s : Finset ι) (X : ι → Ω → ℝ) (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) {b : ℝ} (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ b)
    {m θ E ε : ℝ} (hθ : 0 ≤ θ) (hm : ∀ i ∈ s, ∫ ω, X i ω ∂P = m)
    (hE : ∀ i ∈ s, ∫ ω, (exp (-θ * X i ω) - 1 - (-θ) * X i ω) ∂P ≤ E) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * m - ε} ≤ exp (-θ * ε + s.card * E) := by
  classical
  have hsm : Measurable (∑ i ∈ s, X i) := by
    have := Finset.measurable_sum s fun i _ => hmeas i
    convert this using 1; funext ω; simp [Finset.sum_apply]
  have hint : Integrable (fun ω => exp (-θ * (∑ i ∈ s, X i) ω)) P := by
    refine integrable_of_bdd ((hsm.const_mul (-θ)).exp) (B := 1) fun ω => ?_
    rw [abs_of_pos (exp_pos _), Real.exp_le_one_iff, Finset.sum_apply]
    have : 0 ≤ ∑ i ∈ s, X i ω := Finset.sum_nonneg fun i _ => (hb i ω).1
    nlinarith
  have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) ((s.card : ℝ) * m - ε)
    (neg_nonpos.2 hθ) hint
  rw [hind.mgf_sum hmeas] at h1
  have hmgf : ∀ i ∈ s, mgf (X i) P (-θ) ≤ exp (-θ * m + E) := by
    intro i hi
    rw [mgf_eq_split (hmeas i) (hb i) (-θ), hm i hi]
    calc 1 + -θ * m + ∫ ω, (exp (-θ * X i ω) - 1 - -θ * X i ω) ∂P ≤ (-θ * m + E) + 1 := by
          linarith [hE i hi]
      _ ≤ exp (-θ * m + E) := add_one_le_exp _
  have hprod : ∏ i ∈ s, mgf (X i) P (-θ) ≤ exp (s.card * (-θ * m + E)) := by
    calc ∏ i ∈ s, mgf (X i) P (-θ) ≤ ∏ _i ∈ s, exp (-θ * m + E) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) hmgf
      _ = exp (s.card * (-θ * m + E)) := by rw [Finset.prod_const, ← Real.exp_natCast_mul]
  have hset : {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * m - ε} =
      {ω | (∑ i ∈ s, X i) ω ≤ (s.card : ℝ) * m - ε} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  calc _ ≤ exp (-(-θ) * ((s.card : ℝ) * m - ε)) * ∏ i ∈ s, mgf (X i) P (-θ) := h1
    _ ≤ exp (-(-θ) * ((s.card : ℝ) * m - ε)) * exp (s.card * (-θ * m + E)) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-θ * ε + s.card * E) := by rw [← exp_add]; congr 1; ring

end Chernoff

/-! ### 4. Abel summation for the planted cell -/

section Abel

/-- Pointwise step-function bound. `b` non-decreasing on `0..K`, `f y ≤ b k` for `y < yg (k+1)`
(`k < K`) and `f ≤ b K` everywhere. Then `f y ≤ b 0 + ∑_{i<K} (b (i+1) - b i) 1{yg (i+1) ≤ y}`. -/
theorem abel_pointwise (K : ℕ) (yg b : ℕ → ℝ) (hb : ∀ i < K, b i ≤ b (i + 1)) (f : ℝ → ℝ)
    (hf : ∀ k < K, ∀ y, y < yg (k + 1) → f y ≤ b k) (hfK : ∀ y, f y ≤ b K) (y : ℝ) :
    f y ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * ({z | yg (i + 1) ≤ z}.indicator 1 y) := by
  classical
  have hnn : ∀ i ∈ range K, 0 ≤ (b (i + 1) - b i) * ({z | yg (i + 1) ≤ z}.indicator 1 y) := by
    intro i hi
    refine mul_nonneg (sub_nonneg.2 (hb i (mem_range.1 hi))) ?_
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have key : ∀ k ≤ K, (∀ i < k, yg (i + 1) ≤ y) →
      b k ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * ({z | yg (i + 1) ≤ z}.indicator 1 y) := by
    intro k hk hy
    have h1 : ∑ i ∈ range k, (b (i + 1) - b i) * ({z | yg (i + 1) ≤ z}.indicator 1 y)
        = b k - b 0 := by
      rw [← Finset.sum_range_sub b k]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : y ∈ {z | yg (i + 1) ≤ z} := hy i (mem_range.1 hi)
      simp [Set.indicator_of_mem this]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun i hi _ => hnn i hi)
    linarith
  by_cases hex : ∃ k, k < K ∧ y < yg (k + 1)
  · let k := Nat.find hex
    have hkK : k < K := (Nat.find_spec hex).1
    have hlt : y < yg (k + 1) := (Nat.find_spec hex).2
    have hmin : ∀ i < k, yg (i + 1) ≤ y := fun i hi => by
      have := Nat.find_min hex hi
      push_neg at this
      exact this (hi.trans hkK)
    exact (hf k hkK y hlt).trans (key k hkK.le hmin)
  · push_neg at hex
    exact (hfK y).trans (key K le_rfl fun i hi => hex i hi)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Abel bound for the planted cell.** With the pointwise hypotheses of `abel_pointwise`, `f`
measurable and bounded, and `Q(V ≥ yg (i+1)) ≤ SF (i+1)`:
`E f(V) ≤ b 0 + ∑_{i<K} (b (i+1) - b i) SF (i+1)`. -/
theorem abel_integral (Q : Measure Ω) [IsProbabilityMeasure Q] (V : Ω → ℝ) (hV : Measurable V)
    (K : ℕ) (yg b SF : ℕ → ℝ) (hb : ∀ i < K, b i ≤ b (i + 1)) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y)
    (hf : ∀ k < K, ∀ y, y < yg (k + 1) → f y ≤ b k) (hfK : ∀ y, f y ≤ b K)
    (hSF : ∀ i < K, Q.real {ω | yg (i + 1) ≤ V ω} ≤ SF (i + 1)) :
    ∫ ω, f (V ω) ∂Q ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
  classical
  have hmeas : ∀ i, MeasurableSet {ω | yg (i + 1) ≤ V ω} := fun i =>
    measurableSet_le measurable_const hV
  have hind : ∀ i, Integrable (fun ω => (b (i + 1) - b i) *
      ({z | yg (i + 1) ≤ z}.indicator (1 : ℝ → ℝ) (V ω))) Q := by
    intro i
    refine Integrable.const_mul ?_ _
    have : (fun ω => {z | yg (i + 1) ≤ z}.indicator (1 : ℝ → ℝ) (V ω)) =
        {ω | yg (i + 1) ≤ V ω}.indicator 1 := by
      funext ω; by_cases h : yg (i + 1) ≤ V ω <;> simp [h]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator (hmeas i)
  have hfi : Integrable (fun ω => f (V ω)) Q := by
    refine (integrable_const (b K)).mono' (hfm.comp hV).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hfK _
  calc ∫ ω, f (V ω) ∂Q
      ≤ ∫ ω, (b 0 + ∑ i ∈ range K, (b (i + 1) - b i) *
          ({z | yg (i + 1) ≤ z}.indicator 1 (V ω))) ∂Q := by
        refine integral_mono hfi ((integrable_const _).add (integrable_finsetSum (range K) fun i _ =>
          hind i)) fun ω => abel_pointwise K yg b hb f hf hfK (V ω)
    _ = b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * Q.real {ω | yg (i + 1) ≤ V ω} := by
        rw [integral_add (integrable_const _) (integrable_finsetSum (range K) fun i _ => hind i),
          integral_finsetSum (range K) fun i _ => hind i]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
        congr 1
        have : (fun ω => {z | yg (i + 1) ≤ z}.indicator (1 : ℝ → ℝ) (V ω)) =
            {ω | yg (i + 1) ≤ V ω}.indicator 1 := by
          funext ω; by_cases h : yg (i + 1) ≤ V ω <;> simp [h]
        rw [this, integral_indicator_one (hmeas i)]
    _ ≤ b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) := by
        gcongr with i hi
        · exact sub_nonneg.2 (hb i (mem_range.1 hi))
        · exact hSF i (mem_range.1 hi)

end Abel

end GwQ2

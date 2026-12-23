-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# The explicit NOISY coupling constant (package `GaussYbar`, GE Prop. 4.1 arithmetic; L6 budget facts)

Source: GE.md Prop. 4.1. Jets `a_j` (`j = 1..5`) of a wire normalised by `b_f`, `r_f = max_j |a_j|^(1/j)` (`rJet`).
Multiplier shift `|u_i| ≤ K* ∑_{j,k ∈ [1,5], j+k ≥ 6} |a_{Uj}| |a_{Vk}|` (15 pairs), readout shift
`|u_l| ≤ K ∑_{j ≤ 5} |a_{Hj}|`. Then `min(u_i², 1) ≤ 225 K*² (r_U¹² + r_V¹²)`, `min(u_l², 1) ≤ 25 K² (t² + r_H¹²/t¹⁰)`,
and with (N12) (`E r^12 ≤ ε12` per wire, as hypotheses) `E min(B, 1) ≤ Ȳ = 450 K*² m ε12 + 50 K² R ε12^(1/6)`;
Pinsker: `η_N = √Ȳ/2 + Ȳ`.

Proof plan.
* `budget_mult`, `budget_read`: case splits `ρ ≤ 1` / `ρ > 1` (`pow_le_pow_of_le_one`, `one_le_pow₀`) and `r ≤ t` / `r > t`
  (`r¹²/t¹⁰ = r² (r/t)¹⁰ ≥ r²`). `pair_count`: `decide`.
* `rJet_pow_le`, `rJet_pow12_le`: `Finset.le_sup'` gives `|a_j|^(1/j) ≤ r`; raise to the power `j`
  (`Real.rpow_natCast`, `Real.rpow_mul`); for the 12th power use `Finset.exists_mem_eq_sup'` to pick the maximiser `j0`,
  `r¹² = |a_{j0}|^(12/j0) ≤ ∑`.
* `mult_shift_bound`: `r = max rU rV`; every pair term `≤ r^(j+k) ≤ max(r⁶, r¹⁰)` (`6 ≤ j+k ≤ 10`), 15 pairs
  (`pair_count`), so `u² ≤ 225 K*² max(r¹², r²⁰)`; `budget_mult` with `C = 225 K*²`; `r¹² ≤ rU¹² + rV¹²`.
* `read_shift_bound`: `∑_{j≤5} r^j ≤ 5 max(r, r⁵)`; if `r ≤ 1`, `u² ≤ 25K² r²`; else `min ≤ 1 ≤ 25K² r²`; then `budget_read`.
* `ybar_bound`: `min(∑ x_i, 1) ≤ ∑ min(x_i, 1)` for `x_i ≥ 0` (induction, `min_add_add`-type case split); pointwise
  bound by the integrable majorant; `MeasureTheory.integral_mono_of_nonneg`, `integral_finset_sum`, `integral_add`;
  at `t² = ε^(1/6)`: `ε / t¹⁰ = ε^(1/6)` (`Real.rpow_natCast`, `Real.rpow_mul`, `Real.rpow_add`).
* `etaN_bound`: `√(Ȳ/2/2) = √Ȳ/2` (`Real.sqrt_div`, `Real.sqrt_four`-type rewriting), monotonicity of `√`.
-/

open Finset MeasureTheory

namespace GwExponent.Algebra

/-- `min (a + b) 1 ≤ min a 1 + min b 1` for nonnegative `a, b`. -/
private lemma min_add_le_min_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a + b) 1 ≤ min a 1 + min b 1 := by
  rcases le_total 1 a with ha1 | ha1
  · have h1 : 1 ≤ min a 1 := le_min ha1 le_rfl
    have h2 : 0 ≤ min b 1 := le_min hb zero_le_one
    exact min_le_of_right_le (by linarith)
  rcases le_total 1 b with hb1 | hb1
  · have h1 : 1 ≤ min b 1 := le_min hb1 le_rfl
    have h2 : 0 ≤ min a 1 := le_min ha zero_le_one
    exact min_le_of_right_le (by linarith)
  rw [min_eq_left ha1, min_eq_left hb1]
  exact min_le_of_left_le le_rfl

/-- Finite version: `min (∑ x) 1 ≤ ∑ min (x i) 1` for nonnegative terms (induction on the index set). -/
private lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    min (∑ i ∈ s, x i) 1 ≤ ∑ i ∈ s, min (x i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have := min_add_le_min_add hxa hS
    linarith [ih hxs]

/-- Integrability of a finite sum of real functions (pointwise form). -/
private lemma integrable_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  have := integrable_finsetSum' s hf
  convert this using 1
  funext ω
  simp [Finset.sum_apply]

theorem budget_mult {C ρ : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ) :
    min (C * max (ρ ^ 12) (ρ ^ 20)) 1 ≤ C * ρ ^ 12 := by
  rcases le_total ρ 1 with h | h
  · have h20 : ρ ^ 20 ≤ ρ ^ 12 := pow_le_pow_of_le_one hρ h (by norm_num)
    rw [max_eq_left h20]
    exact min_le_left _ _
  · have h1 : 1 ≤ ρ ^ 12 := one_le_pow₀ h
    have hC12 : ρ ^ 12 ≤ C * ρ ^ 12 := le_mul_of_one_le_left (by positivity) hC
    exact (min_le_right _ _).trans (h1.trans hC12)

theorem budget_read {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) : r ^ 2 ≤ t ^ 2 + r ^ 12 / t ^ 10 := by
  rcases le_total r t with h | h
  · have h2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr h 2
    have : 0 ≤ r ^ 12 / t ^ 10 := by positivity
    linarith
  · have ht10 : 0 < t ^ 10 := by positivity
    have h10 : t ^ 10 ≤ r ^ 10 := pow_le_pow_left₀ ht.le h 10
    have key : r ^ 2 * t ^ 10 ≤ r ^ 12 := by
      have := mul_le_mul_of_nonneg_left h10 (sq_nonneg r)
      calc r ^ 2 * t ^ 10 ≤ r ^ 2 * r ^ 10 := this
        _ = r ^ 12 := by ring
    have h2 : r ^ 2 ≤ r ^ 12 / t ^ 10 := (le_div_iff₀ ht10).mpr key
    have : 0 ≤ t ^ 2 := sq_nonneg t
    linarith

theorem pair_count :
    ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun q : ℕ × ℕ => 6 ≤ q.1 + q.2)).card = 15 := by
  decide

/-- The jet radius `r = max_{1 ≤ j ≤ 5} |a_j|^(1/j)`. -/
noncomputable def rJet (a : ℕ → ℝ) : ℝ :=
  (Finset.Icc 1 5).sup' ⟨1, by simp⟩ (fun j => |a j| ^ ((1 : ℝ) / j))

theorem rJet_nonneg (a : ℕ → ℝ) : 0 ≤ rJet a := by
  unfold rJet
  have h1 := Finset.le_sup' (s := Finset.Icc 1 5) (fun j : ℕ => |a j| ^ ((1 : ℝ) / j))
    (show (1 : ℕ) ∈ Finset.Icc 1 5 by simp)
  exact le_trans (Real.rpow_nonneg (abs_nonneg _) _) h1

/-- Each jet term `|a_j|^(1/j)` with `j ∈ [1,5]` is at most `rJet a`. -/
private lemma le_rJet (a : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 5) :
    |a j| ^ ((1 : ℝ) / j) ≤ rJet a :=
  Finset.le_sup' (s := Finset.Icc 1 5) (fun k : ℕ => |a k| ^ ((1 : ℝ) / k)) hj

theorem rJet_pow_le (a : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 5) : |a j| ≤ rJet a ^ j := by
  have hj0 : j ≠ 0 := by
    simp only [Finset.mem_Icc] at hj
    omega
  have h1 : |a j| ^ ((1 : ℝ) / j) ≤ rJet a := le_rJet a hj
  have h2 : (|a j| ^ ((1 : ℝ) / j)) ^ j = |a j| := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (abs_nonneg _) hj0
  calc |a j| = (|a j| ^ ((1 : ℝ) / j)) ^ j := h2.symm
    _ ≤ rJet a ^ j := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h1 j

theorem rJet_pow12_le (a : ℕ → ℝ) :
    rJet a ^ 12 ≤ ∑ j ∈ Finset.Icc 1 5, |a j| ^ ((12 : ℝ) / j) := by
  have hne : (Finset.Icc 1 5 : Finset ℕ).Nonempty := ⟨1, by simp⟩
  obtain ⟨j0, hj0, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j : ℕ => |a j| ^ ((1 : ℝ) / j))
  have hrJ : rJet a = |a j0| ^ ((1 : ℝ) / j0) := heq
  have hterm : |a j0| ^ ((12 : ℝ) / j0) = (|a j0| ^ ((1 : ℝ) / j0)) ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  calc rJet a ^ 12 = |a j0| ^ ((12 : ℝ) / j0) := by rw [hrJ, hterm]
    _ ≤ ∑ j ∈ Finset.Icc 1 5, |a j| ^ ((12 : ℝ) / j) :=
      Finset.single_le_sum (f := fun j : ℕ => |a j| ^ ((12 : ℝ) / j))
        (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) hj0

theorem mult_shift_bound {Ks u rU rV : ℝ} (hK : 1 ≤ Ks) (hrU : 0 ≤ rU) (hrV : 0 ≤ rV)
    (aU aV : ℕ → ℝ) (haU : ∀ j ∈ Finset.Icc 1 5, |aU j| ≤ rU ^ j)
    (haV : ∀ j ∈ Finset.Icc 1 5, |aV j| ≤ rV ^ j)
    (hu : |u| ≤ Ks * ∑ q ∈ (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun q : ℕ × ℕ => 6 ≤ q.1 + q.2),
      |aU q.1| * |aV q.2|) :
    min (u ^ 2) 1 ≤ 225 * Ks ^ 2 * (rU ^ 12 + rV ^ 12) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = max rU rV := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr_def]; exact le_max_of_le_left hrU
  have hUr : rU ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hVr : rV ≤ r := by rw [hr_def]; exact le_max_right _ _
  have hr12 : r ^ 12 ≤ rU ^ 12 + rV ^ 12 := by
    rcases max_choice rU rV with h | h
    · rw [hr_def, h]; linarith [pow_nonneg hrV 12]
    · rw [hr_def, h]; linarith [pow_nonneg hrU 12]
  have hRHS : 0 ≤ 225 * Ks ^ 2 := by positivity
  have hcoef : 225 * Ks ^ 2 * r ^ 12 ≤ 225 * Ks ^ 2 * (rU ^ 12 + rV ^ 12) :=
    mul_le_mul_of_nonneg_left hr12 hRHS
  rcases le_total r 1 with hr1 | hr1
  · -- Case r ≤ 1: every pair term is at most r^6, so |u| ≤ 15 Ks r^6.
    have hterm : ∀ q ∈ (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun q : ℕ × ℕ => 6 ≤ q.1 + q.2),
        |aU q.1| * |aV q.2| ≤ r ^ 6 := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, hsum⟩ := hq
      have hU : |aU q.1| ≤ r ^ q.1 :=
        (haU q.1 hq1).trans (pow_le_pow_left₀ hrU hUr _)
      have hV : |aV q.2| ≤ r ^ q.2 :=
        (haV q.2 hq2).trans (pow_le_pow_left₀ hrV hVr _)
      have hprod : |aU q.1| * |aV q.2| ≤ r ^ q.1 * r ^ q.2 :=
        mul_le_mul hU hV (abs_nonneg _) (pow_nonneg hr0 _)
      have hpow : r ^ q.1 * r ^ q.2 = r ^ (q.1 + q.2) := (pow_add r _ _).symm
      have hle : r ^ (q.1 + q.2) ≤ r ^ 6 := pow_le_pow_of_le_one hr0 hr1 hsum
      linarith
    have hS : ∑ q ∈ (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun q : ℕ × ℕ => 6 ≤ q.1 + q.2),
        |aU q.1| * |aV q.2| ≤ 15 * r ^ 6 := by
      calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ hterm
        _ = 15 * r ^ 6 := by rw [pair_count]; norm_num
    have hu' : |u| ≤ 15 * Ks * r ^ 6 := by
      have := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ Ks by linarith)
      linarith
    have hsq : u ^ 2 ≤ (15 * Ks * r ^ 6) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu' 2
    have h15 : (15 * Ks * r ^ 6) ^ 2 = 225 * Ks ^ 2 * r ^ 12 := by ring
    have hmin : min (u ^ 2) 1 ≤ u ^ 2 := min_le_left _ _
    linarith
  · -- Case r ≥ 1: the minimum is at most 1, and 1 ≤ 225 Ks² r¹².
    have hKs2 : 1 ≤ Ks ^ 2 := one_le_pow₀ hK
    have h1 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ hr1
    have h3 : (1 : ℝ) ≤ 225 * Ks ^ 2 * r ^ 12 := by nlinarith
    have hmin : min (u ^ 2) 1 ≤ 1 := min_le_right _ _
    linarith

theorem read_shift_bound {K u rH t : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ rH) (ht : 0 < t) (aH : ℕ → ℝ)
    (haH : ∀ j ∈ Finset.Icc 1 5, |aH j| ≤ rH ^ j) (hu : |u| ≤ K * ∑ j ∈ Finset.Icc 1 5, |aH j|) :
    min (u ^ 2) 1 ≤ 25 * K ^ 2 * (t ^ 2 + rH ^ 12 / t ^ 10) := by
  have hB := budget_read ht hr
  have hC : 0 ≤ 25 * K ^ 2 := by positivity
  have key : min (u ^ 2) 1 ≤ 25 * K ^ 2 * rH ^ 2 := by
    rcases le_total rH 1 with h1 | h1
    · have hsum : ∑ j ∈ Finset.Icc 1 5, |aH j| ≤ 5 * rH := by
        calc ∑ j ∈ Finset.Icc 1 5, |aH j| ≤ ∑ j ∈ Finset.Icc 1 5, rH := by
              apply Finset.sum_le_sum
              intro j hj
              have hj0 : j ≠ 0 := by
                simp only [Finset.mem_Icc] at hj
                omega
              exact (haH j hj).trans (pow_le_of_le_one hr h1 hj0)
          _ = 5 * rH := by simp
      have hu' : |u| ≤ 5 * K * rH := by
        have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ K by linarith)
        linarith
      have hsq : u ^ 2 ≤ (5 * K * rH) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) hu' 2
      have hmin : min (u ^ 2) 1 ≤ u ^ 2 := min_le_left _ _
      have h25 : (5 * K * rH) ^ 2 = 25 * K ^ 2 * rH ^ 2 := by ring
      linarith
    · have h1' : (1 : ℝ) ≤ rH ^ 2 := one_le_pow₀ h1
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have h3 : (1 : ℝ) ≤ 25 * K ^ 2 * rH ^ 2 := by nlinarith
      exact (min_le_right _ _).trans h3
  have := mul_le_mul_of_nonneg_left hB hC
  linarith

/-- GE Prop. 4.1, expectation step: `E min(B, 1) ≤ Ȳ`. The (N12) input enters as the hypotheses `hNU, hNV, hNH`. -/
theorem ybar_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m R : ℕ}
    {Ks K eps : ℝ} (hKs : 1 ≤ Ks) (hK : 1 ≤ K) (heps : 0 < eps)
    (umul : Fin m → Ω → ℝ) (urd : Fin R → Ω → ℝ) (rU rV : Fin m → Ω → ℝ) (rH : Fin R → Ω → ℝ)
    (hrU0 : ∀ i ω, 0 ≤ rU i ω) (hrV0 : ∀ i ω, 0 ≤ rV i ω) (hrH0 : ∀ l ω, 0 ≤ rH l ω)
    (hmul : ∀ i ω, min (umul i ω ^ 2) 1 ≤ 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12))
    (hrd : ∀ l ω, ∀ t : ℝ, 0 < t → min (urd l ω ^ 2) 1 ≤ 25 * K ^ 2 * (t ^ 2 + rH l ω ^ 12 / t ^ 10))
    (hiU : ∀ i, Integrable (fun ω => rU i ω ^ 12) P) (hiV : ∀ i, Integrable (fun ω => rV i ω ^ 12) P)
    (hiH : ∀ l, Integrable (fun ω => rH l ω ^ 12) P)
    (hNU : ∀ i, ∫ ω, rU i ω ^ 12 ∂P ≤ eps) (hNV : ∀ i, ∫ ω, rV i ω ^ 12 ∂P ≤ eps)
    (hNH : ∀ l, ∫ ω, rH l ω ^ 12 ∂P ≤ eps) :
    ∫ ω, min (∑ i, umul i ω ^ 2 + ∑ l, urd l ω ^ 2) 1 ∂P ≤
      450 * Ks ^ 2 * m * eps + 50 * K ^ 2 * R * eps ^ ((1 : ℝ) / 6) := by
  -- The threshold `t = eps^(1/12)`: `t² = eps^(1/6)` and `eps / t¹⁰ = eps^(1/6)`.
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = eps ^ ((1 : ℝ) / 12) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht_def]; exact Real.rpow_pos_of_pos heps _
  have ht2 : t ^ 2 = eps ^ ((1 : ℝ) / 6) := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul heps.le]
    norm_num
  have ht10 : eps = eps ^ ((1 : ℝ) / 6) * t ^ 10 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul heps.le, ← Real.rpow_add heps]
    norm_num
  have hdiv : eps / t ^ 10 = eps ^ ((1 : ℝ) / 6) := by
    rw [div_eq_iff (pow_pos htpos 10).ne']
    exact ht10
  -- Pointwise bounds on the readout terms.
  have hpt_l : ∀ l ω, min (urd l ω ^ 2) 1 ≤ 25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12 := by
    intro l ω
    refine (hrd l ω t htpos).trans (le_of_eq ?_)
    ring
  -- Integrable majorants.
  have hΨ : ∀ i, Integrable (fun ω => 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12)) P :=
    fun i => ((hiU i).add (hiV i)).const_mul _
  have hΛ : ∀ l, Integrable (fun ω => 25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) P :=
    fun l => (integrable_const _).add ((hiH l).const_mul _)
  -- Expectations of the majorants.
  have hΨint : ∀ i, ∫ ω, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12) ∂P ≤ 450 * Ks ^ 2 * eps := by
    intro i
    rw [integral_const_mul, integral_add (hiU i) (hiV i)]
    have h12 := mul_le_mul_of_nonneg_left (add_le_add (hNU i) (hNV i)) (show (0 : ℝ) ≤ 225 * Ks ^ 2 by positivity)
    linarith
  have hΛint : ∀ l, ∫ ω, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) ∂P
      ≤ 50 * K ^ 2 * eps ^ ((1 : ℝ) / 6) := by
    intro l
    rw [integral_add (integrable_const _) ((hiH l).const_mul _), integral_const, integral_const_mul]
    have hc : 0 ≤ 25 * K ^ 2 / t ^ 10 := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hNH l) hc
    have h3 : 25 * K ^ 2 / t ^ 10 * eps = 25 * K ^ 2 * eps ^ ((1 : ℝ) / 6) := by
      rw [← hdiv]
      ring
    simp only [probReal_univ, smul_eq_mul]
    rw [ht2] at *
    nlinarith
  -- Pointwise majorant of the summand.
  have hpt : ∀ ω, min (∑ i, umul i ω ^ 2 + ∑ l, urd l ω ^ 2) 1 ≤
      (∑ i, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12)) +
        ∑ l, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) := by
    intro ω
    have hA : 0 ≤ ∑ i, umul i ω ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hB : 0 ≤ ∑ l, urd l ω ^ 2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
    have h1 : min (∑ i, umul i ω ^ 2 + ∑ l, urd l ω ^ 2) 1 ≤ min (∑ i, umul i ω ^ 2) 1 + min (∑ l, urd l ω ^ 2) 1 :=
      min_add_le_min_add hA hB
    have h2 : min (∑ i, umul i ω ^ 2) 1 ≤ ∑ i, min (umul i ω ^ 2) 1 :=
      min_sum_le_sum_min Finset.univ (fun i => umul i ω ^ 2) (fun i _ => sq_nonneg _)
    have h3 : min (∑ l, urd l ω ^ 2) 1 ≤ ∑ l, min (urd l ω ^ 2) 1 :=
      min_sum_le_sum_min Finset.univ (fun l => urd l ω ^ 2) (fun l _ => sq_nonneg _)
    have h4 : ∑ i, min (umul i ω ^ 2) 1 ≤ ∑ i, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12) :=
      Finset.sum_le_sum (fun i _ => hmul i ω)
    have h5 : ∑ l, min (urd l ω ^ 2) 1 ≤ ∑ l, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) :=
      Finset.sum_le_sum (fun l _ => hpt_l l ω)
    linarith
  -- Integrate the majorant.
  have hint : ∫ ω, ((∑ i, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12)) +
        ∑ l, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12)) ∂P
      = ∑ i, ∫ ω, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12) ∂P +
        ∑ l, ∫ ω, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) ∂P := by
    rw [integral_add (integrable_sum_fn Finset.univ (fun i _ => hΨ i))
        (integrable_sum_fn Finset.univ (fun l _ => hΛ l)),
      integral_finsetSum Finset.univ (fun i _ => hΨ i),
      integral_finsetSum Finset.univ (fun l _ => hΛ l)]
  have hgi : Integrable (fun ω => (∑ i, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12)) +
        ∑ l, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12)) P :=
    (integrable_sum_fn Finset.univ (fun i _ => hΨ i)).add
      (integrable_sum_fn Finset.univ (fun l _ => hΛ l))
  calc ∫ ω, min (∑ i, umul i ω ^ 2 + ∑ l, urd l ω ^ 2) 1 ∂P
      ≤ ∫ ω, ((∑ i, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12)) +
          ∑ l, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12)) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun ω => ?_)) hgi (ae_of_all _ hpt)
        exact le_min (by positivity) zero_le_one
    _ = ∑ i, ∫ ω, 225 * Ks ^ 2 * (rU i ω ^ 12 + rV i ω ^ 12) ∂P +
        ∑ l, ∫ ω, (25 * K ^ 2 * t ^ 2 + 25 * K ^ 2 / t ^ 10 * rH l ω ^ 12) ∂P := hint
    _ ≤ ∑ i : Fin m, 450 * Ks ^ 2 * eps + ∑ l : Fin R, 50 * K ^ 2 * eps ^ ((1 : ℝ) / 6) :=
        add_le_add (Finset.sum_le_sum (fun i _ => hΨint i)) (Finset.sum_le_sum (fun l _ => hΛint l))
    _ = 450 * Ks ^ 2 * m * eps + 50 * K ^ 2 * R * eps ^ ((1 : ℝ) / 6) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Pinsker plus the stop event: KL `≤ Ȳ/2` and `P(stop) ≤ Ȳ` give `η_N ≤ √Ȳ/2 + Ȳ`. -/
theorem etaN_bound {tv kl pstop Y : ℝ} (hY : 0 ≤ Y) (hkl0 : 0 ≤ kl) (htv : tv ≤ Real.sqrt (kl / 2) + pstop)
    (hkl : kl ≤ Y / 2) (hstop : pstop ≤ Y) : tv ≤ Real.sqrt Y / 2 + Y := by
  have hsq : Real.sqrt (kl / 2) ≤ Real.sqrt Y / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hY]
    linarith
  linarith

end GwExponent.Algebra

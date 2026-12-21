-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q11Data

/-!
# Q11 (2): adaptive stopping, expected cost: Theorem P at every checkpoint + layer cake

An algorithm reads (at most) `N` samples through Q7's adaptive design `dd : GwQ7.Design T N`
(padding: an algorithm that stops earlier is continued with ignored reads), stops at
`τ ≤ N`, where `{τ ≤ m}` is decided by the first `m` values read, and outputs the decision
`φ`, which on `{τ ≤ m}` depends only on the first `m` values read.

At a checkpoint `m` the halted test "reject if stopped by `m` and rejected, or not yet stopped"
is a test of the `m`-read prefix design `dd.prefix' m` (`haltedPre_tr`); its size is at most
`α + P₀(τ > m)`, its power at least that of `φ`. Theorem P (`theoremP_data`, with M1 for the
first `m` reads and the waveform normalised at `m`) bounds its population power by `B j c`;
if `∫₀¹ B j < β` this forces `P₀(τ > m_j) ≥ q_j`, and the layer-cake bound
(`expected_stopping_time_ge_grid`) gives `E₀[τ] ≥ ∑_j (m_j - m_{j-1}) q_j`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace GWCeiling.Q11

open GWCeiling.Q10

variable {T : Type*} [Fintype T] [DecidableEq T] {N : ℕ}

/-- Zero padding of `m` values to length `N`. -/
def pad (N m : ℕ) (z : Fin m → ℝ) : Fin N → ℝ :=
  fun j => if h : (j : ℕ) < m then z ⟨j, h⟩ else 0

lemma measurable_pad (N m : ℕ) : Measurable (pad N m) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases h : (j : ℕ) < m
  · simp only [pad, dif_pos h]; exact measurable_pi_apply _
  · simp only [pad, dif_neg h]; exact measurable_const

lemma pad_apply_lt {m : ℕ} (z : Fin m → ℝ) (j : Fin N) (h : (j : ℕ) < m) :
    pad N m z j = z ⟨j, h⟩ := by simp [pad, h]

/-- The first `m` reads of an `N`-read adaptive design, as an `m`-read adaptive design. -/
def prefix' (dd : GwQ7.Design T N) (m : ℕ) (hm : m ≤ N) : GwQ7.Design T m where
  pos k z := dd.pos (Fin.castLE hm k) (pad N m z)
  predictable k z z' h := by
    refine dd.predictable _ _ _ fun j hj => ?_
    have hjk : (j : ℕ) < k := by
      rw [Fin.lt_iff_val_lt_val] at hj; simpa using hj
    have hjm : (j : ℕ) < m := lt_trans hjk k.isLt
    rw [pad_apply_lt z j hjm, pad_apply_lt z' j hjm]
    exact h ⟨j, hjm⟩ (by rw [Fin.lt_iff_val_lt_val]; exact hjk)
  distinct z := by
    intro k k' hkk
    exact Fin.castLE_injective hm (dd.distinct (pad N m z) hkk)
  meas k t := measurable_pad N m (dd.meas (Fin.castLE hm k) t)

/-- Restriction of a transcript to its first `m` entries. -/
def restr (m : ℕ) (hm : m ≤ N) (z : Fin N → ℝ) : Fin m → ℝ := fun k => z (Fin.castLE hm k)

lemma pad_restr_lt {m : ℕ} (hm : m ≤ N) (z : Fin N → ℝ) (j : Fin N) (h : (j : ℕ) < m) :
    pad N m (restr m hm z) j = z j := by
  rw [pad_apply_lt _ j h]; rfl

/-- The prefix design's transcript is the first `m` entries of the full transcript. -/
lemma prefix_tr (dd : GwQ7.Design T N) {m : ℕ} (hm : m ≤ N) (x : T → ℝ) :
    (prefix' dd m hm).tr x = restr m hm (dd.tr x) := by
  symm
  refine GwQ7.Design.fix_unique _ x _ fun k => ?_
  show dd.tr x (Fin.castLE hm k) = x (dd.pos (Fin.castLE hm k) (pad N m (restr m hm (dd.tr x))))
  rw [dd.tr_fix x (Fin.castLE hm k)]
  congr 1
  refine dd.predictable _ _ _ fun j hj => ?_
  have hjm : (j : ℕ) < m := by
    rw [Fin.lt_iff_val_lt_val] at hj; simp at hj; omega
  exact (pad_restr_lt hm _ j hjm).symm

/-- The halted test, as a function of the first `m` values. -/
def haltedPre (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ) (m : ℕ) (z : Fin m → ℝ) : ℝ :=
  haltedTest τ φ m (pad N m z)

/-- Stopping rule adapted to the reads: whether `τ ≤ m` is decided by the first `m` values. -/
def StopAdapted (τ : (Fin N → ℝ) → ℕ) : Prop :=
  ∀ (m : ℕ) (z z' : Fin N → ℝ), (∀ j : Fin N, (j : ℕ) < m → z j = z' j) → τ z ≤ m → τ z' ≤ m

/-- Decision adapted to the stopping rule: on `{τ ≤ m}` it depends on the first `m` values. -/
def DecAdapted (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) (z z' : Fin N → ℝ), (∀ j : Fin N, (j : ℕ) < m → z j = z' j) → τ z ≤ m → φ z = φ z'

lemma haltedPre_restr {τ : (Fin N → ℝ) → ℕ} {φ : (Fin N → ℝ) → ℝ} (hτ : StopAdapted τ)
    (hφ : DecAdapted τ φ) {m : ℕ} (hm : m ≤ N) (z : Fin N → ℝ) :
    haltedPre τ φ m (restr m hm z) = haltedTest τ φ m z := by
  have hag : ∀ j : Fin N, (j : ℕ) < m → z j = pad N m (restr m hm z) j :=
    fun j hj => (pad_restr_lt hm z j hj).symm
  have hag' : ∀ j : Fin N, (j : ℕ) < m → pad N m (restr m hm z) j = z j :=
    fun j hj => pad_restr_lt hm z j hj
  unfold haltedPre haltedTest
  by_cases h : τ z ≤ m
  · rw [if_pos h, if_pos (hτ m z _ hag h)]
    exact (hφ m z _ hag h).symm
  · have h' : ¬ τ (pad N m (restr m hm z)) ≤ m := fun h' => h (hτ m _ z hag' h')
    rw [if_neg h, if_neg h']

lemma haltedPre_test {τ : (Fin N → ℝ) → ℕ} (hτm : Measurable τ) {φ : (Fin N → ℝ) → ℝ}
    (hφ : TauCeti.IsStatisticalTest φ) (m : ℕ) :
    TauCeti.IsStatisticalTest (haltedPre τ φ m) := by
  refine TauCeti.IsStatisticalTest.mk ?_ fun z => ?_
  · unfold haltedPre haltedTest
    exact Measurable.ite (measurableSet_le hτm measurable_const) hφ.measurable measurable_const
      |>.comp (measurable_pad N m)
  · unfold haltedPre haltedTest
    split_ifs
    · exact ⟨hφ.nonneg _, hφ.le_one _⟩
    · exact ⟨zero_le_one, le_rfl⟩

section Power

variable {Θ : Type*} [Fintype Θ] [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}

/-- The power of a test under a framed design is a measurable function of the amplitude. -/
lemma measurable_power {dd : GwQ7.Design T C} {w : T → Fin d → ℝ} (hframe : dd.IsFrame w)
    {ψ : (Fin C → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    Measurable fun m => ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal w m) := by
  simp_rw [fun m => power_eq hframe m hψ]
  have hs : StronglyMeasurable (Function.uncurry fun (m : Fin d → ℝ) (z : Fin C → ℝ) =>
      ψ z * GwQ7.oracleLik m (dd.stat w z)) :=
    ((hψ.measurable.comp measurable_snd).mul (measurable_oracleLik_comp
      measurable_fst ((dd.measurable_stat w).comp measurable_snd))).stronglyMeasurable
  exact (hs.integral_prod_right (ν := μn C)).measurable

/-- For ANY adaptive design (no frame condition), the power is a measurable function of the
amplitude; so `mixPower` (hence the population power in `theoremP_expected_cost`) is the genuine
average of the power over the amplitude prior. -/
lemma measurable_power_any (dd : GwQ7.Design T C) (w : T → Fin d → ℝ)
    {ψ : (Fin C → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    Measurable fun m => ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal w m) := by
  have key : ∀ m, ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal w m) =
      ∫ z, ψ z * dd.lik (GwQ7.signal w m) z ∂(μn C) := by
    intro m
    have hmeas : Measurable fun z => ψ z * dd.lik (GwQ7.signal w m) z :=
      hψ.measurable.mul (dd.measurable_lik _)
    have h0 : ∀ z, 0 ≤ ψ z * dd.lik (GwQ7.signal w m) z :=
      fun z => mul_nonneg (hψ.nonneg z) (Real.exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hψ.nonneg _)
        (hψ.measurable.comp dd.measurable_tr).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hmeas.aestronglyMeasurable]
    congr 1
    rw [dd.lintegral_tr_gauss (GwQ7.signal w m) (fun z => ENNReal.ofReal (ψ z))
      hψ.measurable.ennreal_ofReal, ← gaussC_eq]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ dd.lik (GwQ7.signal w m) z from (Real.exp_pos _).le),
      mul_comm]
  simp_rw [key]
  have hF : ∀ k : Fin C, Measurable fun p : (Fin d → ℝ) × (Fin C → ℝ) =>
      ∑ i, w (dd.pos k p.2) i * p.1 i := fun k =>
    Finset.measurable_sum _ fun i _ =>
      ((dd.measurable_fun_pos k (fun t => w t i)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
  have hL : Measurable fun p : (Fin d → ℝ) × (Fin C → ℝ) => dd.lik (GwQ7.signal w p.1) p.2 := by
    unfold GwQ7.Design.lik GwQ7.signal
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun k _ => ?_)
    exact ((hF k).mul ((measurable_pi_apply k).comp measurable_snd)).sub
      (((hF k).pow_const 2).div_const 2)
  have hs : StronglyMeasurable (Function.uncurry fun (m : Fin d → ℝ) (z : Fin C → ℝ) =>
      ψ z * dd.lik (GwQ7.signal w m) z) :=
    ((hψ.measurable.comp measurable_snd).mul hL).stronglyMeasurable
  exact (hs.integral_prod_right (ν := μn C)).measurable

lemma power_mem {dd : GwQ7.Design T C} {s : T → ℝ}
    {ψ : (Fin C → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    0 ≤ ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw s ∧ ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw s ≤ 1 := by
  refine ⟨integral_nonneg fun x => hψ.nonneg _, ?_⟩
  have h := abs_integral_le_of_abs_le (μ := GwQ7.dataLaw s) (f := fun x => ψ (dd.tr x)) 1
    fun x => by rw [abs_of_nonneg (hψ.nonneg _)]; exact hψ.le_one _
  exact (le_abs_self _).trans h

end Power

/-- The sum over the first `m` reads, written over `Fin m`. -/
lemma sum_castLE {m : ℕ} (hm : m ≤ N) (f : Fin N → ℝ) :
    ∑ k : Fin m, f (Fin.castLE hm k) = ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < m), f k := by
  let e : Fin m ↪ Fin N := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have hset : univ.map e = univ.filter (fun k : Fin N => (k : ℕ) < m) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      simp [e]
    · intro hk
      exact ⟨⟨k, hk⟩, Fin.ext (by simp [e])⟩
  rw [← hset, Finset.sum_map]
  rfl

section Main

variable {Θ : Type*} [Fintype Θ] [MeasurableSpace T] [DiscreteMeasurableSpace T] {d : ℕ}

/-- **Theorem P, expected cost (adaptive positions + adaptive stopping).**
Any algorithm `(dd, τ, φ)` reading at most `N` samples, of size `≤ α` and population power
`≥ β` (inclination `c ~ U[0,1]`, template `θ ~ wt`, amplitude `m ~ π c`, raw waveforms `u`),
has `E₀[τ] ≥ ∑_j (m_j - m_{j-1}) q_j` whenever at each checkpoint `m_j` the Theorem P bound
at level `α + q_j` integrates below `β`. At checkpoint `j` the model is: M1 for the first `m_j`
reads with the normalised waveforms `W j` (`hM1`), M2 with constant `cF j` (`hF`), and the
same physical signal, `⟨u θ, m⟩ = ⟨W j θ, A j m⟩` (`hsig`). -/
theorem theoremP_expected_cost (dd : GwQ7.Design T N)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    {α β : ℝ} (hα : 0 ≤ α)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (π : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (π c)]
    (hpow : ENNReal.ofReal β ≤
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u (π c) φ))
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (hle : sched (Fin.last K) ≤ N)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j))
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((π c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β) :
    ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j ≤
      ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := by
  refine expected_stopping_time_ge_grid (hτm.comp dd.measurable_tr) (fun x => hτN _) sched
    hsched0 hmono hle q fun j => ?_
  -- checkpoint `m = sched j.succ`
  set m := sched j.succ with hmdef
  have hm : m ≤ N := (hmono (Fin.le_last j.succ)).trans hle
  set dP := prefix' dd m hm
  set ψ := haltedPre τ φ m
  have hψ : TauCeti.IsStatisticalTest ψ := haltedPre_test hτm hφ m
  have hψtr : ∀ x, ψ (dP.tr x) = haltedTest τ φ m (dd.tr x) := fun x => by
    rw [prefix_tr dd hm x]; exact haltedPre_restr hτ hφa hm _
  have hframe : ∀ θ, dP.IsFrame (W j θ) := by
    intro θ z i i'
    have := hM1 j θ (pad N m z) i i'
    rw [← sum_castLE hm] at this
    exact this
  by_contra hcon
  push Not at hcon
  -- size of the halted test
  have hsize : ∫ x, ψ (dP.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α + q j := by
    simp_rw [hψtr]
    have h1 := integral_haltedTest_le (Fm := (inferInstance : MeasurableSpace (T → ℝ))) le_rfl
      (P₀ := GwQ7.dataLaw (0 : T → ℝ)) (τ := fun x => τ (dd.tr x)) (φ := fun x => φ (dd.tr x))
      (m := m) (measurableSet_le (hτm.comp dd.measurable_tr) measurable_const)
      (fun x => ⟨hφ.nonneg _, hφ.le_one _⟩) (hφ.measurable.comp dd.measurable_tr)
      ((hφ.measurable.comp dd.measurable_tr).indicator
        (measurableSet_le (hτm.comp dd.measurable_tr) measurable_const))
    have h2 : ∫ x, haltedTest τ φ m (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) =
        ∫ x, haltedTest (fun x => τ (dd.tr x)) (fun x => φ (dd.tr x)) m x
          ∂GwQ7.dataLaw (0 : T → ℝ) := rfl
    have hcon' : (GwQ7.dataLaw (0 : T → ℝ)).real {ω | m < τ (dd.tr ω)} < q j := hcon
    rw [h2]
    linarith
  -- per-inclination bound on the power of the halted test
  have hper : ∀ c ∈ Set.Icc (0 : ℝ) 1, mixPower dd wt u (π c) φ ≤ B j c := by
    intro c hc
    have hmono_pw : mixPower dd wt u (π c) φ ≤ mixPower dP wt (W j) ((π c).map (A j)) ψ := by
      unfold mixPower
      refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
      rw [integral_map (hA j).aemeasurable
        ((measurable_power (hframe θ) hψ).aestronglyMeasurable)]
      refine integral_mono_of_nonneg (ae_of_all _ fun a => (power_mem hφ).1) ?_
        (ae_of_all _ fun a => ?_)
      · refine Integrable.of_bound (C := 1)
          ((measurable_power (hframe θ) hψ).comp (hA j)).aestronglyMeasurable
          (ae_of_all _ fun a => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ).1]
        exact (power_mem hψ).2
      · show ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u θ) a) ≤
          ∫ x, ψ (dP.tr x) ∂GwQ7.dataLaw (GwQ7.signal (W j θ) (A j a))
        rw [← hsig j θ a]
        simp_rw [hψtr]
        refine integral_mono (hφ.integrable _ |>.comp_measurable dd.measurable_tr) ?_
          fun x => haltedTest_ge τ (fun z => hφ.le_one z) m (dd.tr x)
        exact Integrable.of_bound (C := 1)
          ((Measurable.ite (measurableSet_le hτm measurable_const) hφ.measurable
            measurable_const).comp dd.measurable_tr).aestronglyMeasurable
          (ae_of_all _ fun x => by
            unfold haltedTest
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]; exact hφ.le_one _
            · simp)
    refine hmono_pw.trans ?_
    rcases hB j c hc with h1 | ⟨H0, E, happrox, hbnd⟩
    · refine le_trans ?_ h1
      unfold mixPower
      calc ∑ θ, wt θ * ∫ a, (∫ x, ψ (dP.tr x) ∂GwQ7.dataLaw (GwQ7.signal (W j θ) a))
            ∂((π c).map (A j))
          ≤ ∑ θ, wt θ * 1 := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_integral_le_of_abs_le 1 fun a => by
              rw [abs_of_nonneg (power_mem hψ).1]; exact (power_mem hψ).2)) (hw θ)
        _ = 1 := by simp [hw1]
    · exact (theoremP_data_approx hw hw1 (hcF j) (hF j) dP hframe ((π c).map (A j)) hψ
        (add_nonneg hα (hq j)) (hq1 j) hsize happrox).trans hbnd
  have hpw0 : ∀ c, 0 ≤ mixPower dd wt u (π c) φ := fun c =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ)
      (integral_nonneg fun a => (power_mem hφ).1)
  have hB0 : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 ≤ B j c := fun c hc => (hpw0 c).trans (hper c hc)
  have hint0 : 0 ≤ ∫ c in Set.Icc (0 : ℝ) 1, B j c := setIntegral_nonneg measurableSet_Icc hB0
  have hβ : 0 < β := lt_of_le_of_lt hint0 (hcert j)
  have hlint : ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u (π c) φ) ≤
      ENNReal.ofReal (∫ c in Set.Icc (0 : ℝ) 1, B j c) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hBint j)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hB0))]
    exact setLIntegral_mono' measurableSet_Icc fun c hc => ENNReal.ofReal_le_ofReal (hper c hc)
  have := hpow.trans hlint
  rw [ENNReal.ofReal_le_ofReal_iff hint0] at this
  linarith [hcert j]

end Main

end GWCeiling.Q11

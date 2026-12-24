-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgGroverProb
import GwPaper.QgSearchCost
import GwPaper.QgFixedSched
import GwPaper.QgBbhtStage
import GwPaper.QgBbhtSeries
import GwPaper.QgRelabel
import GwPaper.QgFftExact
import GwPaper.QgWFProgs
import GwPaper.QgValid
import GwPaper.QgExp7D
import GwPaper.QgExp9D

/-!
# Group Qg: headline theorems (package `QgMain`)

Paper, Appendix C: "A fault-tolerant quantum computer can beat the D^12 scaling: a randomised Grover search
(Boyer et al. 1998) over the O(L^5) spin columns, with a reversible frequency FFT in each oracle call and the classical
strain streamed sequentially (no QRAM), needs Õ(D^7) logical gates at fixed sample rate (Õ(D^9) for growing spans),
counted in gates rather than wall-clock time."

Headline theorems (all in the gate model of `QgDefs`: NOT, CNOT, Toffoli, Hadamard on `EuclideanSpace ℂ (W → Bool)`):
* `qg_grover`: Born probability `sin²((2j+1)θ)` of a marked outcome after `j` Grover iterations, and the exact gate
  count of a trial;
* `qg_oracle`: Bennett compute-copy-uncompute is the phase oracle, with `2G + 1` gates for a predicate circuit of `G`
  gates;
* `qg_bbht_lemma2`, `qg_bbht_theorem3`: BBHT Lemma 2 and Theorem 3 (expected oracle evaluations `≤ 27 √(N/t)` for
  unknown `1 ≤ t ≤ 3N/4`, failure probability decaying as `(3/4)^S` after the critical stage);
* `qg_fixed_schedule`: README's 26-trial schedule (failure `≤ 0.68^R`, worst-case cost `R ⌈√P⌉`);
* `qg_program_oracle`: every well-formed fixed-point straight-line program is a predicate circuit of `≤ 16 p² |P|` gates;
* `qg_fft`: the FFT program has `7 m 2^m` instructions and computes the DFT exactly in real arithmetic;
* `qg_fixed_rate_search`: the explicit fixed-rate column search (FFT per oracle call, data compiled in as constants):
  correctness of the oracle, gate bounds, success probability `> 1 - 5·10⁻⁵` when a column is marked, and
  `≤ 10¹² p² (d + log₂ L + 1) L^{7/2}` gates in total;
* `qg_D7`, `qg_growing_search`, `qg_D9`: the `Õ(D^7)` and `Õ(D^9)` gate counts for `L ≤ a D² log(2 + D)`.

Proof plan: each theorem combines the package theorems named in its docstring (`grover_prob`, `trial_length`,
`run_bennett_embed`, `bennett_length`, `CCircuit.length_toQ`, `lemma2_avg`, `lemma2_quarter`, `expCost_eq`,
`probNotFound_eq`, `bbht_stage_good`, `bbhtM_le`, `stageP_mem`, `bbht_series` (with `q = stageP`, `c s = (M s + 1)/2`,
`m₀ = √(N/t)`, `s₀ = Nat.find` of `√(N/t) ≤ (6/5)^s`, minimality gives `(6/5)^{s₀} ≤ (6/5) m₀`), `bbht_notfound`,
`fixed_notFound`, `fixed_cost_le`, `predCircuit_computes`, `predCircuit_length_le`, `ztWires_*`, `zeroTest_computes`,
`colProg_wf`, `colProg_length`, `colProg_form`, `valid_marked_le`, `bits_ge`, `fftExp_bounds`, `fixed_fail_26`,
`fixedRateGates_le`, `fixedRate_D7`, `growProg_*`, `growGates_D9`, `searchGates_mono`, `trialGates_mono`).
The success probabilities `pc j` are rewritten to `sin²((2j+1)θ)` by `grover_prob` (with `funext`).
-/

namespace GwPaper.Qg

section Grover

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- The success probabilities of the Grover circuit are `sin²((2j+1)θ)`. -/
private theorem qgm_pc_eq {Cf : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of fl : A}
    (w : Fin (n + 1) → A) (hw : Function.Injective w) (hwfl : ∀ i, w i ≠ fl)
    (hf : Computes Cf f of fl) (ht0 : 0 < markedCount f) (ht1 : markedCount f < 2 ^ n) :
    (fun j : ℕ =>
      probGood f ((groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).run (ket (zeroStr _)))) =
    fun j : ℕ => Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 := by
  funext j
  exact grover_prob hf (zeroTest_computes w hw fl hwfl) ht0 ht1 j

private theorem qgm_sin_pos (t N : ℕ) (ht : 0 < t) (htN : t < N) :
    0 < Real.sin (2 * groverAngle t N) := by
  have hN : 0 < N := by omega
  rw [sin_two_groverAngle t N htN.le hN]
  have h1 : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (0 : ℝ) < (N : ℝ) - t := by
    have : (t : ℝ) < N := by exact_mod_cast htN
    linarith
  have h3 : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.sqrt_pos.mpr (mul_pos h1 h2)
  positivity

/-- Grover's algorithm in the gate model: success probability and gate count of one trial. -/
theorem qg_grover {Cf : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of fl : A}
    (w : Fin (n + 1) → A) (hw : Function.Injective w) (hwfl : ∀ i, w i ≠ fl)
    (hf : Computes Cf f of fl) (ht0 : 0 < markedCount f) (ht1 : markedCount f < 2 ^ n) (j : ℕ) :
    probGood f ((groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).run (ket (zeroStr _))) =
      Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 ∧
    (groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).length + Cf.length = trialGates n Cf.length j := by
  exact ⟨grover_prob hf (zeroTest_computes w hw fl hwfl) ht0 ht1 j, trial_length Cf w of fl j⟩

/-- Oracle cost (Bennett): a classical predicate circuit of `G` gates gives the phase oracle with `2G + 1` gates. -/
theorem qg_oracle {C : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {o fl : A}
    (hC : Computes C f o fl) (φ : InSpace n) :
    (bennett C o fl).toQ.run (embed fl φ) = embed fl (phaseOr f φ) ∧
    (bennett C o fl).toQ.length = 2 * C.length + 1 := by
  exact ⟨run_bennett_embed hC φ, by rw [CCircuit.length_toQ, bennett_length]⟩

/-- BBHT Lemma 2 for the circuit: average success over `j < M`, and the bound `1/4` once `M sin 2θ ≥ 1`. -/
theorem qg_bbht_lemma2 {Cf : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of fl : A}
    (w : Fin (n + 1) → A) (hw : Function.Injective w) (hwfl : ∀ i, w i ≠ fl)
    (hf : Computes Cf f of fl) (ht0 : 0 < markedCount f) (ht1 : markedCount f < 2 ^ n) (M : ℕ) (hM : 0 < M) :
    let θ := groverAngle (markedCount f) (2 ^ n)
    let pc := fun j : ℕ =>
      probGood f ((groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).run (ket (zeroStr _)))
    (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, pc j = 1 / 2 - Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) ∧
    (1 ≤ (M : ℝ) * Real.sin (2 * θ) → 1 / 4 ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, pc j) := by
  intro θ pc
  have hpc : pc = fun j : ℕ => Real.sin ((2 * j + 1) * θ) ^ 2 := qgm_pc_eq w hw hwfl hf ht0 ht1
  have hpos : 0 < Real.sin (2 * θ) := qgm_sin_pos _ _ ht0 ht1
  rw [hpc]
  exact ⟨lemma2_avg θ hpos.ne' M hM, fun h => lemma2_quarter θ hpos M h⟩

/-- BBHT Theorem 3 for the circuit (unknown number `1 ≤ t ≤ 3N/4` of marked inputs, `λ = 6/5`): the expected number
of oracle evaluations (`j` quantum calls plus one classical check per stage) over any number of stages is at most
`27 √(N/t)`, and after the critical stage the failure probability decays as
`(3/4)^S`. -/
theorem qg_bbht_theorem3 {Cf : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of fl : A}
    (w : Fin (n + 1) → A) (hw : Function.Injective w) (hwfl : ∀ i, w i ≠ fl)
    (hf : Computes Cf f of fl) (ht : 1 ≤ markedCount f) (ht34 : 4 * markedCount f ≤ 3 * 2 ^ n) :
    let pc := fun j : ℕ =>
      probGood f ((groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).run (ket (zeroStr _)))
    (∀ S, expCost (bbhtM (2 ^ n)) pc S ≤ 27 * Real.sqrt ((2 ^ n : ℝ) / markedCount f)) ∧
    ∀ s₀ S : ℕ, Real.sqrt ((2 ^ n : ℝ) / markedCount f) ≤ (6 / 5 : ℝ) ^ s₀ →
      probNotFound (bbhtM (2 ^ n)) pc (s₀ + S) ≤ (3 / 4 : ℝ) ^ S := by
  intro pc
  have hN : 0 < 2 ^ n := by positivity
  have ht1 : markedCount f < 2 ^ n := by omega
  have ht0 : 0 < markedCount f := ht
  have hpc : pc = fun j : ℕ => Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 :=
    qgm_pc_eq w hw hwfl hf ht0 ht1
  have hp : ∀ j, 0 ≤ pc j ∧ pc j ≤ 1 := by
    intro j
    rw [hpc]
    exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hM : ∀ s, 0 < bbhtM (2 ^ n) s := bbhtM_pos (2 ^ n)
  have hq : ∀ s, 0 ≤ stageP (bbhtM (2 ^ n)) pc s ∧ stageP (bbhtM (2 ^ n)) pc s ≤ 1 :=
    fun s => stageP_mem (bbhtM (2 ^ n)) pc hM hp s
  have hgood : ∀ s₀ : ℕ, Real.sqrt ((2 ^ n : ℝ) / markedCount f) ≤ (6 / 5 : ℝ) ^ s₀ →
      ∀ s, s₀ ≤ s → 1 / 4 ≤ stageP (bbhtM (2 ^ n)) pc s := by
    intro s₀ hs₀ s hs
    have h6 : (6 / 5 : ℝ) ^ s₀ ≤ (6 / 5 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
    have := bbht_stage_good (2 ^ n) (markedCount f) s ht ht34 (by push_cast; linarith)
    rw [hpc]
    exact this
  refine ⟨fun S => ?_, fun s₀ S hs₀ => ?_⟩
  · rw [expCost_eq _ _ hM S]
    have hex : ∃ s : ℕ, Real.sqrt ((2 ^ n : ℝ) / markedCount f) ≤ (6 / 5 : ℝ) ^ s := by
      obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (Real.sqrt ((2 ^ n : ℝ) / markedCount f))
        (show (1 : ℝ) < 6 / 5 by norm_num)
      exact ⟨s, hs.le⟩
    have hm0 : (1 : ℝ) ≤ Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
      rw [Real.one_le_sqrt]
      have h1 : (0 : ℝ) < markedCount f := by exact_mod_cast ht0
      rw [le_div_iff₀ h1]
      have : (markedCount f : ℝ) ≤ 2 ^ n := by exact_mod_cast ht1.le
      linarith
    refine bbht_series (fun s => ((bbhtM (2 ^ n) s : ℝ) + 1) / 2) (stageP (bbhtM (2 ^ n)) pc)
      (Real.sqrt ((2 ^ n : ℝ) / markedCount f)) (Nat.find hex) hq
      (hgood _ (Nat.find_spec hex)) (fun s => ?_) ?_ S
    · have h1 := bbhtM_le (2 ^ n) s
      have h2 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ (bbhtM (2 ^ n) s : ℝ) := Nat.cast_nonneg _
      constructor
      · positivity
      · linarith
    · rcases h0 : Nat.find hex with _ | s
      · simp only [pow_zero]
        linarith
      · have hmin := Nat.find_min hex (show s < Nat.find hex by omega)
        push Not at hmin
        rw [pow_succ]
        linarith
  · rw [probNotFound_eq _ _ hM]
    exact bbht_notfound (stageP (bbhtM (2 ^ n)) pc) s₀ hq (hgood s₀ hs₀) S

/-- The fixed schedule of the quantum-search notes, sect. 2 (`⌈√P⌉` choices per trial, `P = 2^n ≥ 2t`). -/
theorem qg_fixed_schedule {Cf : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of fl : A}
    (w : Fin (n + 1) → A) (hw : Function.Injective w) (hwfl : ∀ i, w i ≠ fl)
    (hf : Computes Cf f of fl) (ht : 1 ≤ markedCount f) (ht2 : 2 * markedCount f ≤ 2 ^ n) (R : ℕ) :
    let pc := fun j : ℕ =>
      probGood f ((groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).run (ket (zeroStr _)))
    probNotFound (fixedM (2 ^ n)) pc R ≤ (0.68 : ℝ) ^ R ∧
    ∀ ω : Trace (fixedM (2 ^ n)) R, traceCost (fixedM (2 ^ n)) ω ≤ R * fixedM (2 ^ n) 0 := by
  intro pc
  have ht1 : markedCount f < 2 ^ n := by omega
  have hpc : pc = fun j : ℕ => Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 :=
    qgm_pc_eq w hw hwfl hf ht ht1
  rw [hpc]
  exact ⟨fixed_notFound (markedCount f) (2 ^ n) ht ht2 R, fun ω => fixed_cost_le (2 ^ n) R ω⟩

end Grover

/-- Every well-formed fixed-point program is a Grover predicate circuit of at most `16 p² |P|` gates. -/
theorem qg_program_oracle {K : Type*} (p n : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) (hP : WF n P)
    (hne : P ≠ []) :
    Computes (predCircuit p n κ P) (progPred p n κ P) (predOut p n P) none ∧
    (predCircuit p n κ P).length ≤ 16 * p ^ 2 * P.length := by
  exact ⟨predCircuit_computes p n hp κ P hP hne, predCircuit_length_le p n hp κ P⟩

/-- The FFT program: `7 m 2^m` instructions, and the exact DFT in real arithmetic with exact twiddles. -/
theorem qg_fft (f m : ℕ) (xs : List (ℕ × ℕ)) (hxs : xs.length = 2 ^ m) (κ : CK → ℝ)
    (hκ : ∀ M k : ℕ, κ (.tw M k false) = Real.cos (-2 * Real.pi * k / 2 ^ M) ∧
      κ (.tw M k true) = Real.sin (-2 * Real.pi * k / 2 ^ M))
    (inp : ℕ → ℕ → ℝ) (P0 : List (Instr CK)) (hlt : PairsLt xs P0.length) :
    (fftGen f m xs P0.length).1.length = 7 * m * 2 ^ m ∧
    ∀ ℓ < 2 ^ m, cval (evalProg (realInterp κ inp) (P0 ++ (fftGen f m xs P0.length).1))
        ((fftGen f m xs P0.length).2.getD ℓ (0, 0)) =
      dft m (fun i => cval (evalProg (realInterp κ inp) P0) (xs.getD i (0, 0))) ℓ := by
  exact ⟨(fftGen_length f m xs hxs P0.length).1, fun ℓ hℓ => fftGen_exact f m κ hκ inp P0 xs hxs hlt ℓ hℓ⟩

/-- The fixed-rate column search of the quantum-search notes, sect. 1-2 at span `L` (`O(L^5)` spin columns, `N = 1480 L` samples, FFT of
length `2^m ≥ 8N` in every oracle call, data compiled in as constants): the oracle computes the column predicate, the
gate counts, the success probability of the 26-trial schedule when some column is marked, and the `Õ(L^{7/2})`
bound. -/
theorem qg_fixed_rate_search (L p d f : ℕ) (hL : 1 ≤ L) (hp1 : bBits L + 2 ≤ p) (hp2 : kBits L + 2 ≤ p)
    (κ : CK → ℤ) (hb : κ .bmax = bCount L) (hk : κ .kmax = kCount L) :
    let n := bBits L + kBits L
    let P := colProg (bBits L) (kBits L) (nSamp L) (fftExp L) d f
    let Cf := predCircuit p n κ P
    let Cz := zeroTest (ztWires p n P)
    let pc := fun j : ℕ => probGood (progPred p n κ P)
      ((groverCircuit Cf Cz (predOut p n P) (ztWires p n P (Fin.last n)) none j).run (ket (zeroStr _)))
    Computes Cf (progPred p n κ P) (predOut p n P) none ∧
    Cf.length ≤ 16 * p ^ 2 * colOps (nSamp L) (fftExp L) d ∧
    (∀ j < fixedM (2 ^ n) 0,
      (groverCircuit Cf Cz (predOut p n P) (ztWires p n P (Fin.last n)) none j).length + Cf.length ≤
        trialGates n (16 * p ^ 2 * colOps (nSamp L) (fftExp L) d) (fixedM (2 ^ n) 0 - 1)) ∧
    searchGates 26 n Cf.length (fixedM (2 ^ n) 0) ≤ fixedRateGates L p d ∧
    (1 ≤ markedCount (progPred p n κ P) → probNotFound (fixedM (2 ^ n)) pc 26 < 5e-5) ∧
    (fixedRateGates L p d : ℝ) ≤ 1e12 * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 3 * Real.sqrt L := by
  intro n P Cf Cz pc
  obtain ⟨hWF, hne⟩ := colProg_wf (bBits L) (kBits L) (nSamp L) (fftExp L) d f
  have hp : 1 ≤ p := by omega
  have hN : nSamp L ≤ 2 ^ fftExp L := by
    have := (fftExp_bounds L hL).1
    omega
  have hlen : P.length = colOps (nSamp L) (fftExp L) d :=
    colProg_length _ _ _ _ _ _ hN
  have hcomp : Computes Cf (progPred p n κ P) (predOut p n P) none :=
    predCircuit_computes p n hp κ P hWF hne
  have hCf : Cf.length ≤ 16 * p ^ 2 * colOps (nSamp L) (fftExp L) d := by
    have := predCircuit_length_le p n hp κ P
    rwa [hlen] at this
  have hfix : fixedM (2 ^ n) 0 = max 1 ⌈Real.sqrt (2 ^ (bBits L + kBits L))⌉₊ := by
    simp [fixedM, n]
  refine ⟨hcomp, hCf, ?_, ?_, ?_, fixedRateGates_le L p d hL hp⟩
  · intro j hj
    have h1 := trial_length Cf (ztWires p n P) (predOut p n P) none j
    refine h1.trans_le (trialGates_mono _ _ _ _ _ hCf (by omega))
  · unfold fixedRateGates
    rw [hfix]
    exact searchGates_mono 26 n _ _ _ hCf
  · intro ht
    have hmark : 2 * markedCount (progPred p n κ P) ≤ 2 ^ n := by
      obtain ⟨R, acc, hacc, hform⟩ := colProg_form (bBits L) (kBits L) (nSamp L) (fftExp L) d f
      have hb' : 1 ≤ κ .bmax ∧ κ .bmax ≤ 2 ^ bBits L := by
        rw [hb]
        have h2 : 1 ≤ bCount L := le_trans (by norm_num) (Nat.le_add_left 2 _)
        exact ⟨by exact_mod_cast h2, by exact_mod_cast (bits_ge L).1⟩
      have hk' : 1 ≤ κ .kmax ∧ 2 * κ .kmax ≤ 2 ^ kBits L := by
        rw [hk]
        have h2 : 1 ≤ kCount L := le_trans (by norm_num) (Nat.le_add_left 2 _)
        exact ⟨by exact_mod_cast h2, by exact_mod_cast (bits_ge L).2⟩
      have := valid_marked_le p (bBits L) (kBits L) hp1 hp2 κ hb' hk' R acc hacc
      rw [← hform] at this
      exact this
    obtain ⟨h1, -⟩ := qg_fixed_schedule (Cf := Cf) (of := predOut p n P) (fl := none)
      (ztWires p n P) (ztWires_injective p n P) (ztWires_ne_none p n P) hcomp ht hmark 26
    exact lt_of_le_of_lt h1 fixed_fail_26

/-- `Õ(D^7)` gates at fixed sample rate, for spans `L ≤ a D² log(2 + D)` and word width, degree `≤ c log(2 + D)`. -/
theorem qg_D7 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ, 1 ≤ D → ∀ L p d : ℕ, 1 ≤ L → 1 ≤ p →
      (L : ℝ) ≤ a * D ^ 2 * Real.log (2 + D) → (p : ℝ) ≤ c * Real.log (2 + D) →
      (d : ℝ) ≤ c * Real.log (2 + D) →
      (fixedRateGates L p d : ℝ) ≤ K * D ^ 7 * Real.log (2 + D) ^ 7 := by
  exact fixedRate_D7 a c ha hc

/-- The growing-span search of the quantum-search notes, sect. 4 (coarse labels, streamed block sums, residual FFTs): oracle correctness,
gate count of the predicate, total gates bounded by `growGates`, and success of the 26-trial schedule. -/
theorem qg_growing_search (n1 n2 H Bs Rr m d f p : ℕ) (hp1 : n1 + 2 ≤ p) (hp2 : n2 + 2 ≤ p) (hBs : 1 ≤ Bs)
    (hH : H ≤ 2 ^ m) (κ : CK → ℤ) (hb : 1 ≤ κ .bmax ∧ κ .bmax ≤ 2 ^ n1) (hk : 1 ≤ κ .kmax ∧ 2 * κ .kmax ≤ 2 ^ n2) :
    let n := n1 + n2
    let P := growProg n1 n2 H Bs Rr m d f
    let Cf := predCircuit p n κ P
    let Cz := zeroTest (ztWires p n P)
    let pc := fun j : ℕ => probGood (progPred p n κ P)
      ((groverCircuit Cf Cz (predOut p n P) (ztWires p n P (Fin.last n)) none j).run (ket (zeroStr _)))
    Computes Cf (progPred p n κ P) (predOut p n P) none ∧
    Cf.length ≤ 16 * p ^ 2 * growOps H Bs Rr m d ∧
    searchGates 26 n Cf.length (fixedM (2 ^ n) 0) ≤ growGates n H Bs Rr m d p ∧
    (1 ≤ markedCount (progPred p n κ P) → probNotFound (fixedM (2 ^ n)) pc 26 < 5e-5) := by
  intro n P Cf Cz pc
  obtain ⟨hWF, hne⟩ := growProg_wf n1 n2 H Bs Rr m d f
  have hp : 1 ≤ p := by omega
  have hlen : P.length = growOps H Bs Rr m d := growProg_length n1 n2 H Bs Rr m d f hBs hH
  have hcomp : Computes Cf (progPred p n κ P) (predOut p n P) none :=
    predCircuit_computes p n hp κ P hWF hne
  have hCf : Cf.length ≤ 16 * p ^ 2 * growOps H Bs Rr m d := by
    have := predCircuit_length_le p n hp κ P
    rwa [hlen] at this
  have hfix : fixedM (2 ^ n) 0 = max 1 ⌈Real.sqrt (2 ^ n)⌉₊ := by
    simp [fixedM]
  refine ⟨hcomp, hCf, ?_, ?_⟩
  · unfold growGates
    rw [hfix]
    exact searchGates_mono 26 n _ _ _ hCf
  · intro ht
    have hmark : 2 * markedCount (progPred p n κ P) ≤ 2 ^ n := by
      obtain ⟨R, acc, hacc, hform⟩ := growProg_form n1 n2 H Bs Rr m d f
      have := valid_marked_le p n1 n2 hp1 hp2 κ hb hk R acc hacc
      rw [← hform] at this
      exact this
    obtain ⟨h1, -⟩ := qg_fixed_schedule (Cf := Cf) (of := predOut p n P) (fl := none)
      (ztWires p n P) (ztWires_injective p n P) (ztWires_ne_none p n P) hcomp ht hmark 26
    exact lt_of_le_of_lt h1 fixed_fail_26

/-- `Õ(D^9)` gates for growing spans. -/
theorem qg_D9 (a c ch cb cr cn : ℝ) (ha : 0 < a) (hc : 0 < c) (hch : 0 < ch) (hcb : 0 < cb)
    (hcr : 0 < cr) (hcn : 0 < cn) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ, 1 ≤ D → ∀ L p d H Bs Rr m n : ℕ, 1 ≤ L → 1 ≤ p → 1 ≤ H →
      (H : ℝ) ≤ ch * L → (Bs : ℝ) ≤ cb * L ^ 2 → (Rr : ℝ) ≤ cr * L ^ 2 → 2 ^ m ≤ 256 * H →
      (2 : ℝ) ^ n ≤ cn * L ^ 3 →
      (L : ℝ) ≤ a * D ^ 2 * Real.log (2 + D) → (p : ℝ) ≤ c * Real.log (2 + D) →
      (d : ℝ) ≤ c * Real.log (2 + D) →
      (growGates n H Bs Rr m d p : ℝ) ≤ K * D ^ 9 * Real.log (2 + D) ^ 8 := by
  exact growGates_D9 a c ch cb cr cn ha hc hch hcb hcr hcn

end GwPaper.Qg

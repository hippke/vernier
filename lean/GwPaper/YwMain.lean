-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwGwToBool
import GwPaper.YwBoolToGw
import GwPaper.YwDict
import GwPaper.YwCrit
import GwPaper.YwDepth
import GwPaper.YwAsympErr
import GwPaper.YwAsympCost

/-!
# Part Yw, headline theorems: the sign-bit reduction with operation counts, lattice and box priors, dictionary

Paper, Appendix C ("Unrestricted digital algorithms"): "Replacing each sample by one sign bit costs only a
polylogarithmic factor in signal strength, so for unrestricted digital algorithms the question is equivalent, up to
polylogarithmic factors, to whether an average-case Boolean chirp problem on `2n = D^{6+o(1)}` bits admits an
`O(n^{2-ε})`-time algorithm."

Cost model: randomized Boolean circuits (fan-in 2, any binary gate, cost 1; uniform random input bits); see YwDefs
for why the RAM model of `GWCeiling.Q13` cannot carry a time question. Digital Gaussian data: sign plus `b` bits of
the equiprobable magnitude quantizer, any `b`. No named hypotheses.

1. `yw_main_sim_map` (signs -> digital Gaussian data, explicit): the test `A ∘ sim` has `2n (B + r)` extra random bits,
   at most `2n · simCost t r = 2n (2^t (t + 3r + 6) + 2)` extra gates, EXACTLY the null acceptance of `A`, and on sign
   means `L μ` accepts within `ywErrSim L t r μ` of `A` on digitized `N(μ, I)` data (`|L μⱼ| ≤ 1/2`, `L ≥ 1`, `t, b ≤ B`).
2. `yw_main_sign_map` (digital Gaussian -> signs): a Boolean test runs on digital data with NO extra gate, the same
   null acceptance and lattice acceptance within `yoChirpErr2` at amplitude `√(π/2) h`.
3. `yw_main_gw_to_bool`: digital GW test on the BOX prior -> Boolean test on the LATTICE prior (exact null, extra
   gates `2n simCost + n rotCost`, explicit errors).
4. `yw_main_dictionary`: `gwSignal` at span `m`, rate `m²`, depth `D` is the chirp problem at real label
   `thetaOf m λ` and amplitude `√κ √m/D`; the physical box maps onto the label box with uniform averages preserved;
   on the critical family `m = ⌈τ₀ D² log D⌉₊`: `D⁶ ≤ n ≤ D^{6+ε}` and polylogarithmic amplitude.
5. `yw_main_equiv` (asymptotic): for `a > 1/2` and every `ε > 0`, for all large `D` on the critical family:
   (i) `D⁶ ≤ n ≤ D^{6+ε}`; (ii) every digital GW test circuit (any format `b`) with box-prior acceptance `α` gives a
   Boolean test circuit at `h = (log n)^a` with at most `32 n (log n)^5` extra gates, the same null acceptance and
   lattice acceptance `≥ α - ε`; (iii) every Boolean test circuit at `h = (log n)^a` gives a digital GW test circuit
   with the same number of gates and null acceptance and lattice acceptance within `ε`, for the GW problem at depth
   `D'` with `D^{1-ε} ≤ D' ≤ D`.
NOT covered (report sect. 5): the converse transfer from the lattice prior to the box prior for a given Boolean test
(needs amplification by independent copies; route identified: sign-domain thinning), and RAM time versus circuit size.

Proof plan. 1: `yw_pre_size`, `yw_simCirc_size`, `yw_sim_acc`, `yw_sim_null`, `yw_sim_tv` (`yw_accR_mem` for the
test values). 2: `yw_bool_to_gw`. 3: `yw_gw_to_bool`. 4: `yw_gwSignal_eq`, `yw_thetaOf_box`, `yw_box_avg_phys`,
`yw_crit_asymp`. 5: `yw_crit_asymp` (with `ε`), `yw_depth`, `yw_asymp_err` (with `c = √(κ (τ₀ + 1))` and `ε/2`;
`hG ≤ c √(log n)` from `hG² ≤ κ(τ₀ log D + 1)` and `log n ≥ 6 log D ≥ 1`), `yw_asymp_cost`; `m = critM τ₀ D ≥ D²`
exceeds the thresholds `M` for large `D`. (ii): `yw_gw_to_bool` with `L = ywL m`, `t = ywT m`, `r = ywR m`,
`B = max b t`, `ρ₀ = √2 L hG / h ∈ [0,1]` (so `ρ₀ h/(√2 L) = hG`); (iii): `yw_bool_to_gw` and `yw_depth`
(`gwAmp m D' κ = √(π/2) h`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_main_sim_map (m b B t r : ℕ) (hm : 1 ≤ m) (hb : b ≤ B) (ht : t ≤ B) {L : ℝ} (hL : 1 ≤ L)
    (A : RCirc) (hA : A.N = (b + 1) * (2 * m ^ 3)) :
    (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))).N = 2 * m ^ 3 ∧
      (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))).R =
        2 * m ^ 3 * (B + r) + A.R ∧
      (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))).C.size ≤
        A.C.size + 2 * m ^ 3 * simCost t r ∧
      boolNull (m := m) (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))) =
        dNull m b A ∧
      ∀ μ : CIdx m → ℝ, (∀ j, |L * μ j| ≤ 1 / 2) →
        |expect (prodLaw (fun j => L * μ j))
            (fun x => accR (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))) (bBits x)) -
          ∫ y, accR A (dBits (digitVec b y)) ∂(gShift μ)| ≤ ywErrSim L t r μ := by
  obtain ⟨hS, hN, hR⟩ := yw_pre_size A (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hacc : ∀ x : CIdx m → Bool,
      accR (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3) (2 * m ^ 3 * (B + r))) (bBits x) =
        simAvg m b B t r (tabTau L t r) (fun d => accR A (dBits d)) x :=
    fun x => yw_sim_acc m b B t r (tabTau L t r) ht hb hm A hA x
  refine ⟨hN, ?_, ?_, ?_, ?_⟩
  · rw [hR]
  · have h1 := yw_simCirc_size m b B t r (tabTau L t r)
    rw [hS]
    omega
  · unfold boolNull
    simp_rw [hacc]
    rw [yw_sim_null m b B t r hb ht hL0 (fun d => accR A (dBits d))]
    rfl
  · intro μ hμ
    simp_rw [hacc]
    exact yw_sim_tv m b B t r hb ht hL μ hμ (fun d => accR A (dBits d)) (fun d => yw_accR_mem A (dBits d))

theorem yw_main_sign_map (m b : ℕ) (hm : 1 ≤ m) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3) :
    (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))).N = (b + 1) * (2 * m ^ 3) ∧
      (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))).C.size = Bc.C.size ∧
      dNull m b (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) = boolNull (m := m) Bc ∧
      |dAltLat m b (Real.sqrt (Real.pi / 2) * h) (Bc.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) -
          boolAlt m h Bc| ≤ yoChirpErr2 m h := by
  exact yw_bool_to_gw m b hm h0 hh Bc hB

theorem yw_main_gw_to_bool (m b B t r : ℕ) (hm : 1 ≤ m) (hb : b ≤ B) (ht : t ≤ B) {L ρ₀ h : ℝ} (hL : 1 ≤ L)
    (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1) (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (A : RCirc) (hA : A.N = (b + 1) * (2 * m ^ 3)) :
    ∃ Bc : RCirc, Bc.N = 2 * m ^ 3 ∧
      Bc.C.size ≤ A.C.size + 2 * m ^ 3 * simCost t r + m ^ 3 * rotCost r ∧
      boolNull (m := m) Bc = dNull m b A ∧
      dAltBox m b (ρ₀ * h / (Real.sqrt 2 * L)) A - ywChirpErrSim m (ρ₀ * h / (Real.sqrt 2 * L)) L t r -
          ywChirpErrRot m h r ≤ boolAlt m h Bc := by
  exact yw_gw_to_bool m b B t r hm hb ht hL hρ0 hρ1 h0 hh A hA

theorem yw_main_dictionary (m : ℕ) (hm : 1 ≤ m) {D κ : ℝ} (hD : 0 < D) (hκ : 0 ≤ κ) :
    (∀ {d : ℕ} (U : (Fin (m ^ 3) → ℂ) →ₗ[ℝ] GwExponent.Sp d) (lam : ℝ × ℝ × ℝ),
      GwExponent.gwSignal U (gwTimes m) ((m : ℝ) ^ 2) D κ lam =
        U (fun l => ⟨chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 0),
          chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 1)⟩)) ∧
    (∀ lam, lam ∈ physBox ↔ thetaOf m lam ∈ boxM m) ∧
    (∀ (F : ℝ × ℝ × ℝ → ℝ), Measurable F → (∃ C, ∀ θ, |F θ| ≤ C) →
      ⨍ lam in physBox, F (thetaOf m lam) = ⨍ θ in boxM m, F θ) := by
  exact ⟨fun {d} U lam => yw_gwSignal_eq m hm hD hκ U lam, yw_thetaOf_box m hm,
    fun F hF hb => yw_box_avg_phys m hm F hF hb⟩

theorem yw_main_equiv {τ₀ κ a ε : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      1 ≤ critM τ₀ D ∧
      D ^ 6 ≤ ((critM τ₀ D : ℝ) ^ 3) ∧ ((critM τ₀ D : ℝ) ^ 3) ≤ D ^ (6 + ε) ∧
      (∀ (b : ℕ) (A : RCirc), A.N = (b + 1) * (2 * critM τ₀ D ^ 3) →
        ∃ Bc : RCirc, Bc.N = 2 * critM τ₀ D ^ 3 ∧
          (Bc.C.size : ℝ) ≤ A.C.size + 32 * (critM τ₀ D : ℝ) ^ 3 * Real.log ((critM τ₀ D : ℝ) ^ 3) ^ 5 ∧
          boolNull (m := critM τ₀ D) Bc = dNull (critM τ₀ D) b A ∧
          dAltBox (critM τ₀ D) b (gwAmp (critM τ₀ D) D κ) A - ε ≤
            boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc) ∧
      (∀ (b : ℕ) (Bc : RCirc), Bc.N = 2 * critM τ₀ D ^ 3 →
        ∃ A : RCirc, A.N = (b + 1) * (2 * critM τ₀ D ^ 3) ∧ A.C.size = Bc.C.size ∧
          dNull (critM τ₀ D) b A = boolNull (m := critM τ₀ D) Bc ∧
          |dAltLat (critM τ₀ D) b
              (gwAmp (critM τ₀ D)
                (Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D))) κ) A -
            boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc| ≤ ε) ∧
      D ^ (1 - ε) ≤ Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D)) ∧
      Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D)) ≤ D := by
  obtain ⟨D1, hD1, h1⟩ := yw_crit_asymp hτ hκ hε
  obtain ⟨D2, hD2, h2⟩ := yw_depth hτ hκ ha hε
  obtain ⟨M, hM⟩ := yw_asymp_err a ha (Real.sqrt (κ * (τ₀ + 1))) (Real.sqrt_nonneg _) (half_pos hε)
  obtain ⟨M', hM'⟩ := yw_asymp_cost
  refine ⟨max (max D1 D2) (max (max (M : ℝ) (M' : ℝ)) 3), le_trans hD1 (by simp), ?_⟩
  intro D hD
  have hD1' : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD2' : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDM : (M : ℝ) ≤ D :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hDM' : (M' : ℝ) ≤ D :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hD3 : (3 : ℝ) ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨hm1, hD6, hD6ε, hlo, hhi⟩ := h1 D hD1'
  obtain ⟨hdep, hdepl, hdepu⟩ := h2 D hD2'
  have hDpos : 0 < D := by linarith
  set m := critM τ₀ D with hmdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hD2m : D ^ 2 ≤ (m : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    have : (m : ℝ) ^ 3 < (D ^ 2) ^ 3 := pow_lt_pow_left₀ hcon hmpos.le (by norm_num)
    have e : (D ^ 2) ^ 3 = D ^ 6 := by ring
    linarith
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hMm : M ≤ m := by
    have : (M : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hMm' : M' ≤ m := by
    have : (M' : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hlogn : 6 * Real.log D ≤ Real.log ((m : ℝ) ^ 3) := by
    have := Real.log_le_log (by positivity) hD6
    rwa [Real.log_pow] at this
  have hlogD : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]
    have := Real.exp_one_lt_d9
    linarith
  have hG0 : 0 ≤ gwAmp m D κ := by unfold gwAmp; positivity
  have hGsq : gwAmp m D κ ^ 2 ≤ (Real.sqrt (κ * (τ₀ + 1)) * Real.sqrt (Real.log ((m : ℝ) ^ 3))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    have h3 : κ * (τ₀ * Real.log D + 1) ≤ κ * (τ₀ + 1) * Real.log D := by nlinarith [mul_pos hκ hτ]
    have h4 : κ * (τ₀ + 1) * Real.log D ≤ κ * (τ₀ + 1) * Real.log ((m : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hGle : gwAmp m D κ ≤ Real.sqrt (κ * (τ₀ + 1)) * Real.sqrt (Real.log ((m : ℝ) ^ 3)) :=
    le_of_sq_le_sq hGsq (by positivity)
  obtain ⟨hL1, hρ, hhpos, hhle, hsim, hrot, hchirp⟩ := hM m hMm _ hG0 hGle
  have hLpos : 0 < ywL m := by linarith
  have hρ0 : 0 ≤ Real.sqrt 2 * ywL m * gwAmp m D κ / yoH a m := by positivity
  have hρ1 : Real.sqrt 2 * ywL m * gwAmp m D κ / yoH a m ≤ 1 := (div_le_one hhpos).2 hρ
  have hid : Real.sqrt 2 * ywL m * gwAmp m D κ / yoH a m * yoH a m / (Real.sqrt 2 * ywL m) =
      gwAmp m D κ := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hcost := hM' m hMm'
  refine ⟨hm1, hD6, hD6ε, ?_, ?_, hdepl, hdepu⟩
  · intro b A hA
    obtain ⟨Bc, hN, hsz, hnull, halt⟩ := yw_gw_to_bool m b (max b (ywT m)) (ywT m) (ywR m) hm1
      (le_max_left _ _) (le_max_right _ _) hL1 hρ0 hρ1 hhpos.le hhle A hA
    refine ⟨Bc, hN, ?_, hnull, ?_⟩
    · have hsz' : (Bc.C.size : ℝ) ≤ A.C.size +
          ((2 * m ^ 3 * simCost (ywT m) (ywR m) + m ^ 3 * rotCost (ywR m) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Bc.C.size ≤ A.C.size +
          (2 * m ^ 3 * simCost (ywT m) (ywR m) + m ^ 3 * rotCost (ywR m)))
      linarith
    · rw [hid] at halt
      linarith
  · intro b Bc hB
    obtain ⟨hN, hsz, hnull, halt⟩ := yw_bool_to_gw m b hm1 hhpos.le hhle Bc hB
    refine ⟨_, hN, hsz, hnull, ?_⟩
    rw [hdep]
    linarith

end GwPaper.Yw

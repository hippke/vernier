-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XePm
import GwExponent.Algebra.XeTransfer
import GwExponent.Algebra.XeTrivial
import GwExponent.Algebra.XeTrivPos
import GwExponent.Algebra.CCSMain

/-!
# Part Xe headlines: the general-circuit question is a circuit lower bound for one explicit polynomial (package `XeMain`)

Sources: `RESPFORM.md` sect. 4 (Prop B), `CCSPREAD.md`, part CCS (`ccs_two_sided`),
`SUMMARY.md` sect. 3 item 1..

Setting: the Boolean chirp, `n = m³` times, `2n` sign variables `CIdx m`, `N = m⁶ = n²` labels, amplitude
`h = hPow a m = (log n)^a` with `a > 1/2`, spread constant `K₀ = 3 · 729 · Cbox8` (part CCS).
`P_m = PmPoly a m = ∑_θ ∏_{c < D} ∑_{i of colour c} μ_θ(i) X_i` with `D = 2^(dSel a m)` colour classes given by the
canonical colouring `colStar a m` (least base-`D` code satisfying (G_η); `XeDefs`). `P_m` depends on `a` only, not on `c`.

Headlines.
* `xe_explicit_detector` (brief item 1): for `a > 1/2`, `c > 0` and all large `m`: `2n` variables; `16 ≤ D ≤ log n`
  and `D ≥ 4 log n/((2a-1) log log n)`; the colouring search succeeds below `D^n`; `P_m` is multilinear, homogeneous of
  degree `D`, of total degree exactly `D`; its canonical circuit computes it as a polynomial and has formal degree `≤ D`;
  its cube function is a non-constant `(c, K₀)`-spread detector.
* `xe_transfer_generic` (item 2, generic): any fixed non-constant `(c, K)`-spread detector `f0` (or polynomial `p` whose
  cube function is one) inherits every bound `B` of `SpreadLB μ c K B` for the circuits computing it.
* `xe_transfer` (item 2, chirp): for all large `m` and EVERY `B`: `SpreadLB (chirp) c K₀ B` implies that every circuit
  computing `P_m` on the cube, or as a polynomial identity, has more than `B` gates. `B = n^(2-ε)/K₀` is an instance
  (`xe_side_by_side` (4)).
* `xe_transfer_nonvacuous`: the conclusion of `xe_transfer` is about a nonempty class (a circuit of size `≤ 6n³` computes
  `P_m`); the hypothesis is false at `B = 6n³` and true at the positive bound `trivLB` (so it is neither a tautology nor
  contradictory as a family in `B`).
* `xe_side_by_side` (item 3): for all large `m`, side by side: (1) a structured circuit of size `≤ 6n³` computes `P_m`,
  a non-constant `(c, K₀)`-spread detector; (2) every structured non-constant `(c, K₀)`-spread detector has more than
  `n^(2-ε)/K₀` gates (`ccs_two_sided`); (3) every circuit computing `P_m` satisfies `n log(1 + c²) ≤ (2 size + 1) h²`
  (unconditional, linear); (4) `SpreadLB` at `n^(2-ε)/K₀`, which is (2) with `Structured` removed, implies that every
  circuit computing `P_m` has more than `n^(2-ε)/K₀` gates.
* `xe_trivial_lb` / `xe_trivial_lb_chirp` (item 4): the general linear bound `log(1+c²) ≤ (2 size + 1) max μ²` for every
  circuit whose cube function detects; for the chirp, `SpreadLB` holds at `trivLB = n log(1 + c²)/(2h²) - 1`, and every
  detector depends on at least `n log(1 + c²)/h²` letters.

Proof plan (assembly only).
* `xe_explicit_detector`: `N0` = max of the thresholds of `pm_degree_range ha`, `goodCode_eventually ha`, `pm_spread ha hc`.
  Card: `simp [CIdx, Fintype.card_prod, Fintype.card_fin]; ring` (as in `ccsCirc_size_le`). Then `pm_degree_range`,
  `goodCode_eventually`, `pmCube_eq_eval`, `pm_ML`, `pmPoly_homog`, `pmPoly_totalDegree_eq _ _ (pmPoly_ne_zero _ _ hσ)`,
  `pmCirc_toPoly`, `outDeg_pmCirc_le`, `pm_spread`.
* `xe_transfer_generic`: `⟨spreadLB_transfer μ f0 hσ hsp hLB, fun p hp C hC => spreadLB_transfer μ f0 hσ hsp hLB C
  (by funext x; rw [cubeFn_eq_eval, hC, hp])⟩`.
* `xe_transfer`: `N0` from `pm_spread ha hc`; then `xe_transfer_generic` with `f0 = PmCube a m` and `pmCube_eq_eval`.
* `xe_transfer_nonvacuous`: `N0` = max of `pm_size_le ha`, `pm_spread ha hc`, `trivLB_pos a hc`, `2`.
  (a) `pmCirc_toPoly`, `pm_size_le`. (b) `not_spreadLB_of_circuit _ (PmCirc a m)` with `pmCirc_cube` and `pm_spread`.
  (c) `spreadLB_triv m _ (hPow_sq_eq a m _).2.ne' hc` and `trivLB_pos`.
* `xe_side_by_side`: `N0` = max of `pm_spread ha hc`, `pm_size_le ha`, `ccs_two_sided ha hc hε`, `1`.
  (1) `pm_structured`, `pmCirc_toPoly`, `pm_size_le`, `pm_spread`. (2) second conjunct of `ccs_two_sided` and
  `div_lt_iff₀ K0_pos` (`mul_comm`). (3) `intro C hC; rw [← hC] at` the spread facts; `chirp_circuit_lb m _ _ C hσ hc hsp.1`.
  (4) `(xe_transfer ha hc)` at `B = n^(2-ε)/K₀` (or `spreadLB_transfer_poly` with `pmCube_eq_eval`).
* `xe_trivial_lb`: `circuit_log_le_size`. `xe_trivial_lb_chirp`: `spreadLB_triv` and `chirp_depOn_card_lb`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Item 1: `P_m` is an explicit multilinear polynomial in `2n` variables, homogeneous of degree `D` with
`4 log n/((2a-1) log log n) ≤ D ≤ log n`, computed by a circuit of formal degree `≤ D`, and its cube function is a
non-constant `(c, K₀)`-spread chirp detector. -/
theorem xe_explicit_detector {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      Fintype.card (CIdx m) = 2 * m ^ 3 ∧
      16 ≤ 2 ^ dSel a m ∧ (2 : ℝ) ^ dSel a m ≤ Real.log ((m : ℝ) ^ 3) ∧
      4 * Real.log ((m : ℝ) ^ 3) ≤ (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) * (2 : ℝ) ^ dSel a m ∧
      GoodCode a m (goodK a m) ∧ goodK a m < (2 ^ dSel a m) ^ (m ^ 3) ∧
      (∀ x : CIdx m → Bool, PmCube a m x = MvPolynomial.eval (fun i => sgn (x i)) (PmPoly a m)) ∧
      IsML (PmPoly a m) ∧ (PmPoly a m).IsHomogeneous (2 ^ dSel a m) ∧
      (PmPoly a m).totalDegree = 2 ^ dSel a m ∧
      toPoly (PmCirc a m) = PmPoly a m ∧ outDeg (PmCirc a m) ≤ 2 ^ dSel a m ∧
      0 < nullVar (PmCube a m) ∧ IsSpread (chirpMean m (hPow a m)) (PmCube a m) c K0 := by
  obtain ⟨N1, hN1⟩ := pm_degree_range ha
  obtain ⟨N2, hN2⟩ := goodCode_eventually ha
  obtain ⟨N3, hN3⟩ := pm_spread ha hc
  refine ⟨max (max N1 N2) N3, fun m hm => ?_⟩
  have h1 : N1 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have h2 : N2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have h3 : N3 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨d1, d2, d3⟩ := hN1 m h1
  obtain ⟨g1, g2⟩ := hN2 m h2
  obtain ⟨s1, s2⟩ := hN3 m h3
  have hcard : Fintype.card (CIdx m) = 2 * m ^ 3 := by
    simp only [CIdx, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨hcard, d1, d2, d3, g1, g2, pmCube_eq_eval a m, pm_ML a m, pmPoly_homog a m,
    pmPoly_totalDegree_eq a m (pmPoly_ne_zero a m s1), pmCirc_toPoly a m, outDeg_pmCirc_le a m, s1, s2⟩

/-- Item 2, generic: a lower bound for all circuits whose cube function is a non-constant `(c, K)`-spread detector is a
lower bound for every circuit computing one fixed such detector (on the cube, or as a polynomial identity). -/
theorem xe_transfer_generic {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) {c K B : ℝ} (f0 : (ι → Bool) → ℝ) (hσ : 0 < nullVar f0) (hsp : IsSpread μ f0 c K)
    (hLB : SpreadLB μ c K B) :
    (∀ C : Circuit ι, cubeFn C = f0 → B < (C.size : ℝ)) ∧
    (∀ p : MvPolynomial ι ℝ, (∀ x : ι → Bool, MvPolynomial.eval (fun i => sgn (x i)) p = f0 x) →
      ∀ C : Circuit ι, toPoly C = p → B < (C.size : ℝ)) := by
  refine ⟨spreadLB_transfer μ f0 hσ hsp hLB, fun p hp C hC => ?_⟩
  refine spreadLB_transfer μ f0 hσ hsp hLB C ?_
  funext x
  rw [cubeFn_eq_eval, hC]
  exact hp x

/-- Item 2, chirp: for all large `m` and every bound `B`, the open statement `SpreadLB` at `B` implies that every
arithmetic circuit computing `P_m` (on the cube, or as a polynomial identity) has more than `B` gates. -/
theorem xe_transfer {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ B : ℝ, SpreadLB (chirpMean m (hPow a m)) c K0 B →
      (∀ C : Circuit (CIdx m), cubeFn C = PmCube a m → B < (C.size : ℝ)) ∧
      (∀ C : Circuit (CIdx m), toPoly C = PmPoly a m → B < (C.size : ℝ)) := by
  obtain ⟨N0, hN0⟩ := pm_spread ha hc
  refine ⟨N0, fun m hm B hB => ?_⟩
  obtain ⟨hσ, hsp⟩ := hN0 m hm
  obtain ⟨g1, g2⟩ := xe_transfer_generic (chirpMean m (hPow a m)) (PmCube a m) hσ hsp hB
  exact ⟨g1, g2 (PmPoly a m) (fun x => (pmCube_eq_eval a m x).symm)⟩

/-- Non-vacuity of item 2: circuits computing `P_m` exist (size `≤ 6n³`); the hypothesis fails at `B = 6n³` and holds at
the positive unconditional bound `trivLB`. -/
theorem xe_transfer_nonvacuous {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (toPoly (PmCirc a m) = PmPoly a m ∧ ((PmCirc a m).size : ℝ) ≤ 6 * (m : ℝ) ^ 9) ∧
      ¬ SpreadLB (chirpMean m (hPow a m)) c K0 (6 * (m : ℝ) ^ 9) ∧
      SpreadLB (chirpMean m (hPow a m)) c K0 (trivLB m (hPow a m) c) ∧ 0 < trivLB m (hPow a m) c := by
  obtain ⟨N1, h1⟩ := pm_size_le ha
  obtain ⟨N2, h2⟩ := pm_spread ha hc
  obtain ⟨N3, h3⟩ := trivLB_pos a hc
  refine ⟨max (max (max N1 N2) N3) 2, fun m hm => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩ := hm
  obtain ⟨hσ, hsp⟩ := h2 m hm2
  have hcube := pmCirc_cube a m
  have hσ' : 0 < nullVar (cubeFn (PmCirc a m)) := by rw [hcube]; exact hσ
  have hsp' : IsSpread (chirpMean m (hPow a m)) (cubeFn (PmCirc a m)) c K0 := by
    rw [hcube]; exact hsp
  refine ⟨⟨pmCirc_toPoly a m, h1 m hm1⟩, ?_, ?_, h3 m hm3⟩
  · exact not_spreadLB_of_circuit _ (PmCirc a m) hσ' hsp' (h1 m hm1)
  · exact spreadLB_triv m (by omega) (hPow_sq_eq a m hm4).2.ne' hc

/-- Item 3: the three facts side by side (structured upper bound `6n³`, structured lower bound `n^(2-ε)/K₀`, the
unconditional linear bound for `P_m`, and the implication from the open statement). -/
theorem xe_side_by_side {a c ε : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (Structured (PmCirc a m) (spStar a m) ∧ toPoly (PmCirc a m) = PmPoly a m ∧
        ((PmCirc a m).size : ℝ) ≤ 6 * (m : ℝ) ^ 9 ∧
        0 < nullVar (PmCube a m) ∧ IsSpread (chirpMean m (hPow a m)) (PmCube a m) c K0) ∧
      StrSpreadLB (chirpMean m (hPow a m)) c K0 (((m : ℝ) ^ 3) ^ (2 - ε) / K0) ∧
      (∀ C : Circuit (CIdx m), cubeFn C = PmCube a m →
        (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) ≤ (2 * (C.size : ℝ) + 1) * hPow a m ^ 2) ∧
      (SpreadLB (chirpMean m (hPow a m)) c K0 (((m : ℝ) ^ 3) ^ (2 - ε) / K0) →
        ∀ C : Circuit (CIdx m), toPoly C = PmPoly a m → ((m : ℝ) ^ 3) ^ (2 - ε) / K0 < (C.size : ℝ)) := by
  obtain ⟨N1, h1⟩ := pm_spread ha hc
  obtain ⟨N2, h2⟩ := pm_size_le ha
  obtain ⟨N3, h3⟩ := ccs_two_sided ha hc hε
  refine ⟨max (max (max N1 N2) N3) 1, fun m hm => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm0⟩ := hm
  obtain ⟨hσ, hsp⟩ := h1 m hm1
  obtain ⟨hA, hB⟩ := h3 m hm3
  refine ⟨⟨pm_structured a m |>.2, pmCirc_toPoly a m, h2 m hm2, hσ, hsp⟩, ?_, ?_, ?_⟩
  · intro C sp hS hσC hspC
    exact (div_lt_iff₀ K0_pos).2 (by rw [mul_comm]; exact hB C sp hS hσC hspC)
  · intro C hC
    have hs := h1 m hm1
    rw [← hC] at hs
    exact chirp_circuit_lb m hm0 (hPow a m) C hs.1 hc hs.2.1
  · intro hB' C hC
    exact (xe_transfer_generic (chirpMean m (hPow a m)) (PmCube a m) hσ hsp hB').2
      (PmPoly a m) (fun x => (pmCube_eq_eval a m x).symm) C hC

/-- Item 4, generic: every circuit whose cube function is a non-constant detector with `c √σ² ≤ gap` reads enough
variables: `log(1 + c²) ≤ (2 size + 1) M2` when all `μ_θ(i)² ≤ M2`. -/
theorem xe_trivial_lb {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (C : Circuit ι) (hσ : 0 < nullVar (cubeFn C)) {c M2 : ℝ} (hc : 0 < c)
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap μ (cubeFn C)) (hM : ∀ θ i, μ θ i ^ 2 ≤ M2) (hM0 : 0 ≤ M2) :
    Real.log (1 + c ^ 2) ≤ (2 * (C.size : ℝ) + 1) * M2 := by
  exact circuit_log_le_size μ C hσ hc hgap hM hM0

/-- Item 4, chirp: `SpreadLB` holds at `trivLB = n log(1 + c²)/(2h²) - 1`, and every non-constant detector with
`c √σ² ≤ gap` depends on at least `n log(1 + c²)/h²` letters. -/
theorem xe_trivial_lb_chirp (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {c K : ℝ} (hc : 0 < c) :
    SpreadLB (chirpMean m h) c K (trivLB m h c) ∧
    ∀ (f : (CIdx m → Bool) → ℝ) (A : Finset (CIdx m)), DepOn A f → 0 < nullVar f →
      c * Real.sqrt (nullVar f) ≤ gap (chirpMean m h) f →
      (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) ≤ (A.card : ℝ) * h ^ 2 := by
  refine ⟨spreadLB_triv m hm hh hc, fun _f _A hA hσ hgap => ?_⟩
  exact chirp_depOn_card_lb m hm h hA hσ hc hgap

end GwExponent.Algebra

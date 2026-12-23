-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpFootprint
import GwExponent.Algebra.XpHough
import GwExponent.Algebra.XpGwSearch
import GwExponent.Algebra.XpAsymGW
import GwExponent.Algebra.XpRouter
import GwExponent.Algebra.XpSeeded
import GwExponent.Algebra.XpActSeg

/-!
# Part Xp: headline theorems — tests that are functions of segment powers

Sources: `TREESHARED.md` sect. 4-6 (Lemma TIL, footprint corollary, Thm TS-thr) and
`CROSSCORR.md` sect. 3 (Lemma STIL, `R⁴ → R`). Report:
the design report. Definitions: `XpDefs.lean`.
Every statement below is the corresponding package theorem verbatim (proof `:= <package theorem>`).

Model: data `Z + s` with `Z ∼ γ d` (standard Gaussian on `ℝ^d`), signal family `s : Λ → Sp d`, label law `μ`.

* `xp_main_til` (Lemma TIL, the note's form, TRUE probabilities): for pairwise orthogonal subspaces `V_q`
  (dim `R_q`), any measurable region `B`, `E_q = ‖P_{V_q} s‖²`, `lam > 1`, `lam E_q < R_q`:
  `P(1{(‖P_{V_q}(Z+s)‖²)_q ∈ B}) ≤ P(1{(‖P_{V_q} Z‖²)_q ∈ B})^(1-1/lam) exp(lam ∑_q E_q²/(4R_q(1 - lam E_q/R_q)))`.
* `xp_main_stil` (Lemma STIL): the same for any power test (`XpPowerTest`: a test of the one-dimensional powers
  `⟪u k, x⟫²` of an orthonormal family) with one-dimensional energies `Eₖ = ⟪u k, s⟫²`.
* `xp_main_footprint`: off the labels for which some direction that can carry energy `> s* = ε²/(H L)` carries it,
  `P_l(T) ≤ e^{3ε/2} P₀(T) + e^{3ε/2-L}`; the exceptional label mass is `≤ Rc F (H L/ε²)^(m+1)` under the pair-response
  moment bound `∫ (response g (s l))^m dμ ≤ F` (all gates `g`) and direction caps `∑ cap ≤ Rc`.
* `xp_main_search_powerTests`, `xp_main_search_segments` (Thm TS-thr, explicit): a search that alarms only via an
  evaluated passing test, adaptive after the first pass (hierarchical follow-up), fail-path false-alarm budget
  `∑_{failSet} P₀(T_j) ≤ α`, power `π`:
  `(1-α)₊ (π - e^{3ε/2} α)₊ ≤ (R H F (H L/ε²)^(m+1) + e^{3ε/2-L}) · E₀[#tests evaluated]`, for segment tests with
  dimensions `≤ R`, signal energy `≤ H` and a flat envelope (label-independent segment energy caps summing to `≤ H`).
  No dependence on the number or length of segments.
* `xp_main_hough_til`, `xp_main_hough_search`: the Hough number-count test `1{#{q : ‖P_{V_q} x‖² ≥ η_q} ≥ k0}`.
* `xp_main_search_gw`: the GW instance (`gwSignal`, hypotheses of `exponent_twelve_gw_footprint` only; the flat
  envelope is proved), `m = 6`, `F = 8 κmax⁶ CT D^{-12}`.
* `xp_main_exponent_twelve`, `xp_main_exponent_twelve_gw`: asymptotic form `E₀[cost] ≥ c_ε D^{12-ε}/R` for signal
  energy `≤ (log D)^b`.
* `xp_main_router`: every outcome-driven router is an `XpSearch` (the model is not vacuous).
* `xp_main_seeded`: randomised searches (finite seed space), abstract footprint form.
* `xp_main_actSearch_segments`: the explicit search bound for the paper's positive-activation search model
  (`XpActSearch` = `GwExponent.Search` with tests instead of gates): budget over the unconditional tests, cost
  factor `1 - P₀(alarm event)`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

set_option linter.unusedVariables false

theorem xp_main_til :
    ∀ {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (B : Set (Fin Q → ℝ))
    (hB : MeasurableSet B) (s : Sp d) {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ q, lam * ‖(V q).starProjection s‖ ^ 2 < Module.finrank ℝ (V q)),
    (γ d).real {x | xpSegPow V (x + s) ∈ B} ≤
      ((γ d).real {x | xpSegPow V x ∈ B}) ^ (1 - 1 / lam) *
        Real.exp (lam * ∑ q, (‖(V q).starProjection s‖ ^ 2) ^ 2 /
          (4 * Module.finrank ℝ (V q) *
            (1 - lam * ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q)))) :=
  xp_seg_til

theorem xp_main_stil :
    ∀ {d : ℕ} (T : XpPowerTest d) (s : Sp d) {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ k, lam * inner ℝ (T.u k) s ^ 2 < 1),
    (γ d).real {x | x + s ∈ T.passSet} ≤
      ((γ d).real T.passSet) ^ (1 - 1 / lam) *
        Real.exp (xpTilExp lam fun k => inner ℝ (T.u k) s ^ 2) :=
  xp_stil_test

theorem xp_main_footprint :
    ∀ {d : ℕ} {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (T : XpPowerTest d) (s : Λ → Sp d) (hs : Measurable s)
    (cap : T.K → ℝ) (hcap : ∀ k l, inner ℝ (T.u k) (s l) ^ 2 ≤ cap k) {ε H L Rc F : ℝ} (m : ℕ)
    (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hRc : ∑ k, cap k ≤ Rc) (hF : 0 ≤ F)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F),
    (∀ l ∉ xpFootSet T s cap (xpSStar ε H L),
      γ d {x | x + s l ∈ T.passSet} ≤
        ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d T.passSet +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L))) ∧
      μ (xpFootSet T s cap (xpSStar ε H L)) ≤ ENNReal.ofReal (xpMass Rc F ε H L m) :=
  xp_footprint

theorem xp_main_search_powerTests :
    ∀ {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpPowerTest d) (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H Rc F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hRc : 0 ≤ Rc)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hcap : ∀ j ∈ S.failSet, ∃ cap : (bank j).K → ℝ,
      (∀ k l, inner ℝ ((bank j).u k) (s l) ^ 2 ≤ cap k) ∧ ∑ k, cap k ≤ Rc)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass Rc F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_search_powerTests

theorem xp_main_search_segments :
    ∀ {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpSegTest d) (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_search_segments

theorem xp_main_hough_til :
    ∀ {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (η : Fin Q → ℝ) (k0 : ℕ) (s : Sp d)
    {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ q, lam * ‖(V q).starProjection s‖ ^ 2 < Module.finrank ℝ (V q)),
    (γ d).real {x | k0 ≤ (Finset.univ.filter fun q => η q ≤ ‖(V q).starProjection (x + s)‖ ^ 2).card} ≤
      ((γ d).real {x | k0 ≤ (Finset.univ.filter fun q => η q ≤ ‖(V q).starProjection x‖ ^ 2).card}) ^
          (1 - 1 / lam) *
        Real.exp (lam * ∑ q, (‖(V q).starProjection s‖ ^ 2) ^ 2 /
          (4 * Module.finrank ℝ (V q) *
            (1 - lam * ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q)))) :=
  xp_hough_til

theorem xp_main_hough_search :
    ∀ {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpSegTest d)
    (hHough : ∀ j, ∃ (η : Fin (bank j).Q → ℝ) (k0 : ℕ), (bank j).B = xpHoughSet η k0)
    (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_hough_search

theorem xp_main_search_gw :
    ∀ {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ κmax CT : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hκm : κ ≤ κmax) (hCT : 0 ≤ CT) (μ : Measure (ℝ × ℝ × ℝ))
    [IsProbabilityMeasure μ]
    (htransfer : ∀ Kc : Matrix (Fin n) (Fin n) ℂ,
      ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
        ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3))
    {ι : Type*} (S : XpSearch d ι) (bank : ι → XpSegTest d)
    (hpass : ∀ j, S.pass j = (bank j).passSet) (hgw : ∀ j ∈ S.failSet, XpGwAdapted U (bank j))
    {ε L H R α π : ℝ} (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H)
    (hHn : n * (κ / (D ^ 2 * B)) ≤ H) (hR : 0 ≤ R)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) ε H L 6 +
          Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_search_gw

theorem xp_main_exponent_twelve :
    ∀ (b C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε),
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        ∀ H R : ℝ, 1 ≤ H → H ≤ Real.log D ^ b → 1 ≤ R →
        (∀ l, ‖s l‖ ^ 2 ≤ H) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        (∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
          (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H) →
        (∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_exponent_twelve

theorem xp_main_exponent_twelve_gw :
    ∀ (b κmax CT : ℝ) (hCT : 0 ≤ CT) {α π : ℝ} (hα : 0 ≤ α)
    (hαπ : α < π) {ε : ℝ} (hε : 0 < ε),
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (B κ : ℝ), 0 < B → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
      (∀ Kc : Matrix (Fin n) (Fin n) ℂ,
        ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
          ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
      n * (κ / (D ^ 2 * B)) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdapted U (bank j)) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_exponent_twelve_gw

open Classical in
theorem xp_main_router :
    ∀ {d : ℕ} {ι : Type*} (pass : ι → Set (Sp d))
    (R : List Bool → Option ι) (N : ℕ),
    ∃ S : XpSearch d ι, S.pass = pass ∧
      S.failSet = (xpRouterRun R (fun _ => false) N []).toFinset ∧
      (∀ x, S.run x = (xpRouterRun R (fun j => decide (x ∈ pass j)) N []).toFinset) ∧
      ∀ x, (S.alarm x ↔ ∃ j ∈ xpRouterRun R (fun j => decide (x ∈ pass j)) N [], x ∈ pass j) :=
  xp_exists_search_of_router

theorem xp_main_seeded :
    ∀ {d : ℕ} {ι : Type*} {Λ Ω : Type*} [MeasurableSpace Λ] [Fintype Ω]
    (S : Ω → XpSearch d ι) (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (hpass : ∀ ω j, MeasurableSet ((S ω).pass j)) (μ : Measure Λ) [IsProbabilityMeasure μ]
    (s : Λ → Sp d) (E : Ω → ι → Set Λ) (hE : ∀ ω j, MeasurableSet (E ω j)) {c ξ δ α π : ℝ}
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    (hmass : ∀ ω, ∀ j ∈ (S ω).failSet, μ (E ω j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ ω, ∀ j ∈ (S ω).failSet, ∀ l ∉ E ω j,
      γ d {x | x + s l ∈ (S ω).pass j} ≤ ENNReal.ofReal c * γ d ((S ω).pass j) + ENNReal.ofReal ξ)
    (hα0 : 0 ≤ α)
    (hα : ∀ ω, ∑ j ∈ (S ω).failSet, γ d ((S ω).pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∑ ω, w ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α) ≤
      ENNReal.ofReal (δ + ξ) * ∑ ω, w ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) :=
  xpSearch_bound_seeded

theorem xp_main_actSearch_segments :
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Type*}
    [MeasurableSpace Λ] (S : XpActSearch d ι) (bank : ι → XpSegTest d)
    (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α αh π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.uncond, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.uncond, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hαh0 : 0 ≤ αh)
    (hαh : ∑ j ∈ S.uncond, γ d (S.pass j) ≤ ENNReal.ofReal αh)
    (hα : γ d S.alarmSet ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ),
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * αh) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
  xp_actSearch_segments

end GwExponent.Algebra

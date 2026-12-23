-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic
import GwExponent.Footprint.Defs

/-!
# Part Xp: tests that are functions of segment powers — shared definitions (package `XpDefs`)

Source: `TREESHARED.md` sect. 4-6 (Lemma TIL, footprint corollary, Thm TS-thr) and
`CROSSCORR.md` sect. 3 (Lemma STIL: TIL with one-dimensional pieces).
Design report: the design report.
All definitions are complete (no sorry).

Model. Data `X = Z + s` with `Z ∼ γ d` (standard Gaussian on `Sp d = ℝ^d`) and a deterministic signal `s`.

* `xpCoords u x = (⟪u k, x⟫)ₖ`: coordinates of `x` along a family `u : K → Sp d` (orthonormal in all uses).
* `xpStdPi K`, `xpShiftPi m`: the product Gaussians `N(0, I_K)` and `N(m, I_K)` on `K → ℝ` (coordinate space).
* `xpLR m y = ∏ₖ exp(mₖ yₖ - mₖ²/2)`: the likelihood ratio `dN(m, I)/dN(0, I)`.
* `xpFlip b`: the coordinate sign flip used to average the likelihood ratio (`XpSymm`).
* `xpTilExp lam E = ∑ₖ lam Eₖ² / (4 (1 - lam Eₖ))`: the exponent of Lemma TIL (one-dimensional pieces).
* `XpSqInv G`: `G` depends on `y` only through the squares `yₖ²` (a function of the one-dimensional powers).
* `XpPowerTest d`: a test that reads the data only through the powers `⟪u k, x⟫²` of an orthonormal family:
  pass set `{x | xpCoords u x ∈ P}` with `P` measurable and invariant under coordinate sign changes.
  Every function of segment powers `‖P_{V_q} x‖²` (orthogonal `V_q`) is of this form, with `u` the union of
  orthonormal bases of the `V_q` (`XpSegTIL`); so are StackSlide, PowerFlux, Hough and semi-coherent
  F-statistic tests (`XpPowerTest.ofSegments`, `xpHoughSet`).
* `xpSegSum seg y = (∑_{k : seg k = q} yₖ²)_q`, `xpSegPow V x = (‖P_{V q} x‖²)_q`.
* `XpSearch d ι`: a search over a finite bank of tests with pass events `pass j`. `failSet` is the set of tests
  evaluated when every test fails (the fail-assumed path of an outcome-driven router, COMPOSE Def. 1.4):
  on every input at which no test of `failSet` passes, the run is exactly `failSet`; after a first pass the
  evaluation may depend on the data arbitrarily (hierarchical follow-up). An alarm needs an evaluated passing
  test. Cost = number of distinct tests evaluated. `xpRouterRun` is the run of an outcome-driven router (with fuel),
  used in `XpRouter` to show that such routers give `XpSearch` instances.
* `XpActSearch d ι`: the paper's positive-activation search model (`GwExponent.Search`) with arbitrary pass events;
  `uncond` = unconditionally activated tests, `alarmSet` = alarm event (`XpAct`, `XpActSeg`).
* `xpSStar ε H L = ε² / (H L)`: the footprint energy threshold `s*` (`L` plays `ln(1/p)`).
* `xpFootSet T s cap σ`: labels for which some direction `k` that can carry energy `> σ` (`cap k > σ`) carries it.
* `xpMass Rc F ε H L m = Rc F (H L / ε²)^(m+1)`: the explicit footprint mass `Rc F / s*^(m+1)`.
* `XpSegTest d`: a test `1{(‖P_{V q} x‖²)_q ∈ B}` for pairwise orthogonal segment subspaces `V q`.
* `XpGwAdapted U T`: the segment subspaces of `T` are images under the GW embedding `U` of complex sample
  vectors supported in pairwise disjoint sample segments `J q` (the physical segments of a semi-coherent search).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- Coordinates `(⟪u k, x⟫)ₖ` of `x` along the family `u`. -/
noncomputable def xpCoords {d : ℕ} {K : Type*} (u : K → Sp d) (x : Sp d) : K → ℝ :=
  fun k => inner ℝ (u k) x

/-- The standard Gaussian `N(0, I_K)` on the coordinate space `K → ℝ`. -/
noncomputable def xpStdPi (K : Type*) [Fintype K] : Measure (K → ℝ) :=
  Measure.pi fun _ : K => gaussianReal 0 1

/-- The shifted Gaussian `N(m, I_K)` on `K → ℝ`. -/
noncomputable def xpShiftPi {K : Type*} [Fintype K] (m : K → ℝ) : Measure (K → ℝ) :=
  Measure.pi fun k => gaussianReal (m k) 1

/-- The likelihood ratio `dN(m, I)/dN(0, I) (y) = ∏ₖ exp(mₖ yₖ - mₖ²/2)`. -/
noncomputable def xpLR {K : Type*} [Fintype K] (m : K → ℝ) (y : K → ℝ) : ℝ :=
  ∏ k, Real.exp (m k * y k - m k ^ 2 / 2)

/-- Coordinate sign flip `σ_b y = (if b k then -yₖ else yₖ)ₖ`. -/
def xpFlip {K : Type*} (b : K → Bool) (y : K → ℝ) : K → ℝ :=
  fun k => if b k then -y k else y k

/-- The exponent of Lemma TIL with one-dimensional pieces: `∑ₖ lam Eₖ² / (4 (1 - lam Eₖ))`. -/
noncomputable def xpTilExp {K : Type*} [Fintype K] (lam : ℝ) (E : K → ℝ) : ℝ :=
  ∑ k, lam * E k ^ 2 / (4 * (1 - lam * E k))

/-- `G` depends on `y` only through the squares `yₖ²`. -/
def XpSqInv {K : Type*} (G : (K → ℝ) → ℝ) : Prop :=
  ∀ y y' : K → ℝ, (∀ k, y k ^ 2 = y' k ^ 2) → G y = G y'

/-- A test that reads the data only through the one-dimensional powers `⟪u k, x⟫²` of an orthonormal family. -/
structure XpPowerTest (d : ℕ) where
  /-- index type of the one-dimensional pieces -/
  K : Type
  [instFintype : Fintype K]
  /-- the directions -/
  u : K → Sp d
  orth : Orthonormal ℝ u
  /-- the pass region in coordinate space -/
  P : Set (K → ℝ)
  meas : MeasurableSet P
  /-- the pass region depends on the coordinates only through their squares -/
  sqInv : ∀ y y' : K → ℝ, (∀ k, y k ^ 2 = y' k ^ 2) → (y ∈ P ↔ y' ∈ P)

attribute [instance] XpPowerTest.instFintype

/-- The pass event of a power test in the data space. -/
noncomputable def XpPowerTest.passSet {d : ℕ} (T : XpPowerTest d) : Set (Sp d) :=
  xpCoords T.u ⁻¹' T.P

/-- Segment sums of squares: `(∑_{k : seg k = q} yₖ²)_q`. -/
def xpSegSum {K Q : Type*} [Fintype K] [DecidableEq Q] (seg : K → Q) (y : K → ℝ) : Q → ℝ :=
  fun q => ∑ k ∈ Finset.univ.filter (fun k => seg k = q), y k ^ 2

theorem measurable_xpSegSum {K Q : Type*} [Fintype K] [DecidableEq Q] (seg : K → Q) :
    Measurable (xpSegSum seg) := by
  unfold xpSegSum
  refine measurable_pi_iff.mpr fun q => ?_
  apply Finset.measurable_sum
  intro k _
  exact (measurable_pi_apply k).pow_const 2

theorem xpSegSum_congr {K Q : Type*} [Fintype K] [DecidableEq Q] (seg : K → Q) {y y' : K → ℝ}
    (h : ∀ k, y k ^ 2 = y' k ^ 2) : xpSegSum seg y = xpSegSum seg y' := by
  funext q
  unfold xpSegSum
  exact Finset.sum_congr rfl fun k _ => h k

/-- The test `1{(segment powers) ∈ B}` built from an orthonormal family grouped into segments by `seg`
(StackSlide: `B = {r | η ≤ ∑ r_q}`; PowerFlux: weighted sums; Hough: `xpHoughSet`). -/
def XpPowerTest.ofSegments {d : ℕ} {K : Type} [Fintype K] (u : K → Sp d) (hu : Orthonormal ℝ u)
    {Q : ℕ} (seg : K → Fin Q) (B : Set (Fin Q → ℝ)) (hB : MeasurableSet B) : XpPowerTest d where
  K := K
  u := u
  orth := hu
  P := xpSegSum seg ⁻¹' B
  meas := measurable_xpSegSum seg hB
  sqInv := fun y y' h => by
    simp only [Set.mem_preimage, xpSegSum_congr seg h]

/-- The Hough number-count region: at least `k0` segment powers reach their thresholds `η q`. -/
def xpHoughSet {Q : ℕ} (η : Fin Q → ℝ) (k0 : ℕ) : Set (Fin Q → ℝ) :=
  {r | k0 ≤ (Finset.univ.filter fun q => η q ≤ r q).card}

/-- Segment powers `(‖P_{V q} x‖²)_q` of a family of subspaces. -/
noncomputable def xpSegPow {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (x : Sp d) : Fin Q → ℝ :=
  fun q => ‖(V q).starProjection x‖ ^ 2

/-- A search over a finite bank of tests with pass events `pass j`.

`failSet` is the set of tests evaluated when every test fails. The two fields are the whole model:
(1) on every input at which no test of `failSet` passes, exactly the tests of `failSet` are evaluated
(before the first pass the evaluation order may depend only on the outcomes "fail"; after a pass it may depend
on the data arbitrarily: hierarchical follow-up, shared work);
(2) an alarm needs an evaluated passing test. -/
structure XpSearch (d : ℕ) (ι : Type*) where
  pass : ι → Set (Sp d)
  failSet : Finset ι
  run : Sp d → Finset ι
  alarm : Sp d → Prop
  run_of_noPass : ∀ x, (∀ j ∈ failSet, x ∉ pass j) → run x = failSet
  alarm_witness : ∀ x, alarm x → ∃ j ∈ run x, x ∈ pass j

/-- The cost of a run: the number of (distinct) tests evaluated. -/
def XpSearch.cost {d : ℕ} {ι : Type*} (S : XpSearch d ι) (x : Sp d) : ℕ := (S.run x).card

/-- A positive-activation search with arbitrary pass events: the model of the paper's `GwExponent.Search`
(`Basic.lean`) with the gates replaced by tests `pass i` (no PSD or quadratic structure). Every evaluated test
was activated by a clause of earlier evaluated passing tests, an alarm is witnessed by a clause of evaluated passing
tests, and outside the alarm event every activated test is evaluated. -/
structure XpActSearch (d : ℕ) (ι : Type*) where
  pass : ι → Set (Sp d)
  act : ι → PosEvent ι
  alarmEv : PosEvent ι
  run : Sp d → List ι
  alarm : Sp d → Prop
  run_nodup : ∀ x, (run x).Nodup
  witness : ∀ x (k : ℕ) (hk : k < (run x).length),
    ∃ c ∈ (act ((run x).get ⟨k, hk⟩)).clauses, ∀ j ∈ c,
      x ∈ pass j ∧ ∃ k' < k, (run x)[k']? = some j
  alarm_witness : ∀ x, alarm x → ∃ c ∈ alarmEv.clauses, ∀ j ∈ c, x ∈ pass j ∧ j ∈ run x
  exhaustive : ∀ x, (¬ ∃ c ∈ alarmEv.clauses, ∀ j ∈ c, x ∈ pass j) →
    ∀ i, (∃ c ∈ (act i).clauses, ∀ j ∈ c, x ∈ pass j) → i ∈ run x

/-- The alarm event of a positive-activation search (a finite union of finite intersections of pass events). -/
def XpActSearch.alarmSet {d : ℕ} {ι : Type*} (S : XpActSearch d ι) : Set (Sp d) :=
  {x | ∃ c ∈ S.alarmEv.clauses, ∀ j ∈ c, x ∈ S.pass j}

/-- The unconditionally activated tests (empty activation clause): the first stage. -/
def XpActSearch.uncond {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : XpActSearch d ι) :
    Finset ι :=
  Finset.univ.filter fun i => ∅ ∈ (S.act i).clauses

/-- The cost of a run of a positive-activation search: the number of test evaluations. -/
def XpActSearch.cost {d : ℕ} {ι : Type*} (S : XpActSearch d ι) (x : Sp d) : ℕ := (S.run x).length

/-- The run of an outcome-driven router `R` (next test from the list of outcomes so far, `none` = stop),
with fuel `N`, when test `j` returns `o j`. -/
def xpRouterRun {ι : Type*} (R : List Bool → Option ι) (o : ι → Bool) : ℕ → List Bool → List ι
  | 0, _ => []
  | n + 1, bs =>
    match R bs with
    | none => []
    | some j => j :: xpRouterRun R o n (bs ++ [o j])

/-- The footprint energy threshold `s* = ε² / (H L)`. -/
noncomputable def xpSStar (ε H L : ℝ) : ℝ := ε ^ 2 / (H * L)

/-- Footprint label set of a power test: some direction that can carry energy `> σ` carries it. -/
def xpFootSet {d : ℕ} {Λ : Type*} (T : XpPowerTest d) (s : Λ → Sp d) (cap : T.K → ℝ) (σ : ℝ) :
    Set Λ :=
  {l | ∃ k, σ < cap k ∧ σ < inner ℝ (T.u k) (s l) ^ 2}

/-- The explicit footprint mass `Rc F / s*^(m+1) = Rc F (H L / ε²)^(m+1)`. -/
noncomputable def xpMass (Rc F ε H L : ℝ) (m : ℕ) : ℝ :=
  Rc * F * (H * L / ε ^ 2) ^ (m + 1)

/-- A segment-power test: pairwise orthogonal segment subspaces `V q` and a measurable pass region `B` for the
vector of segment powers `(‖P_{V q} x‖²)_q` (StackSlide, PowerFlux, Hough, semi-coherent F-statistic). -/
structure XpSegTest (d : ℕ) where
  /-- number of segments -/
  Q : ℕ
  /-- the segment subspaces -/
  V : Fin Q → Submodule ℝ (Sp d)
  orth : Pairwise fun q q' => (V q).IsOrtho (V q')
  /-- the pass region for the vector of segment powers -/
  B : Set (Fin Q → ℝ)
  meas : MeasurableSet B

/-- The pass event of a segment-power test. -/
noncomputable def XpSegTest.passSet {d : ℕ} (T : XpSegTest d) : Set (Sp d) :=
  {x | xpSegPow T.V x ∈ T.B}

/-- GW adaptation of a segment test: every segment subspace `V q` consists of images under the GW embedding `U`
of complex sample vectors supported in the sample segment `J q`, the segments being pairwise disjoint. -/
def XpGwAdapted {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (T : XpSegTest d) : Prop :=
  ∃ J : Fin T.Q → Finset (Fin n), (Pairwise fun q q' => Disjoint (J q) (J q')) ∧
    ∀ q, ∀ v ∈ T.V q, ∃ z : Fin n → ℂ, v = U z ∧ ∀ j ∉ J q, z j = 0

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import Hitting.Measure

/-!
# Group Tm: the independent-cell (TAM) surrogate, definitions

Paper, Appendix C ("The conjecture"): "an independent-cell surrogate for phase-blind template-amplitude (TAM) programs
[...] together with the machine-checked adaptive hitting lemma `Hitting.hitProbG_le_tail` gives a minimum node work
W_TAM(D) [...]". Sources: the TAM-surrogate notes (PB-TAM model, Theorem 2)
(states, cell counts, evidence), the TAM-evidence notes (U(1) versus chi2_4 evidence, sect. 4.4).

All definitions here are complete (no `sorry`). Guide:

1. **One step of the surrogate** (generic). The free information of a step is the vector of statistics of the
   `Na` cells of the lower information state, `f : Fin Na → X`, independent with law `ν` under H0 (`nullF`). Under
   H1 the signal sits in one upper cell `u : Fin Nb` (uniform); its lower ancestor `anc u` carries the signal law
   `ν.withDensity lr`, all other lower cells keep `ν`. So the density of the free information given `u` is
   `rhoF lr anc u f = lr (f (anc u))`. The upper cells carry finite labels with laws `Q0`/`Q1` as in
   `Hitting.Measure` (any finite discretisation, e.g. floating-point statistics; the bound does not depend on them).
   `sigTail ν lr l` = P_sig(lr ≥ l); `fibreMax anc` = the largest number of upper cells with one ancestor.
2. **U(1) evidence of one cell** (instance). A cell of a state with `J` coherent blocks has the statistic
   `g : Fin J → ℝ × ℝ` (one complex amplitude per block, real and imaginary part N(0,1) under H0, `cellNull`).
   Under H1 block `b` has mean `√lam_b (cos ψ_b, sin ψ_b)` with independent uniform phases `ψ_b` (phase-blind: only the
   per-block U(1) phase is unknown; TAM-evidence notes §4.4). Its likelihood ratio is `blockLR lam_b`, the cell's is the product
   `cellLR`. `blm s lam` bounds log E0[blockLR^(1+s)] (proved in `TmBlockMoment`/`TmBessel`), `lapl` is the
   bound on log I0(lam).
3. **Directed-search states** (surrogate grid). `St.coh m`: coherent prefix of length m T/256 (1 ≤ m ≤ 256);
   `St.semi n j`: j blocks of length T/n (n = 2,4,...,512, 2 ≤ j ≤ n); `St.start`: nothing computed. Cells per state:
   one per unit metric volume, `cellsReal = VOL π³ seg⁶ √(Ppoly J)`, where `π³ seg⁶ √(Ppoly J)` is the exact
   closed form of √det of the averaged segment metric of the cubic phase 2π(f t + ḟ t²/2 + f̈ t³/6) (sympy;
   the surrogate study uses a midpoint rule for the same integral). `cells = max 1 ⌈cellsReal⌉`.
4. **Population** (surrogate): SNR² `rho2 D c = 0.24 T gp(c) / D²`, `gp(c) = ((1+c²)²/4 + c²)/0.8`, with
   `c = cos ι` uniform on [0,1] (the code uses 4000 samples of this law with seed 7; here the exact law).
5. **Programs** (`Program`): a chain of valid states from `start`, node work `C` (probes per step), for every step a
   measurable adaptive prober on the upper cells with the lower cells' statistics as free information, balanced
   ancestor maps, and tests; plus an end test on the last state's statistics. `DetectsAt p D β α`: in every view the
   population-averaged power is ≥ β and the size ≤ α (the surrogate convention: one decision, seen in each view).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

/-! ## 1. One step of the product surrogate -/

section Step
variable {X : Type*} [MeasurableSpace X]

/-- H0 law of the free information: `Na` independent lower cells with law `ν`. -/
def nullF (Na : ℕ) (ν : Measure X) : Measure (Fin Na → X) := Measure.pi (fun _ => ν)

/-- Density of the free information given the planted upper cell `u`: the ancestor of `u` carries the signal. -/
def rhoF {Na Nb : ℕ} (lr : X → ℝ≥0) (anc : Fin Nb → Fin Na) : Fin Nb → (Fin Na → X) → ℝ≥0 :=
  fun u f => lr (f (anc u))

/-- Signal tail of one cell: P_sig(lr ≥ l) = ∫ lr · 1{l ≤ lr} dν. -/
def sigTail (ν : Measure X) (lr : X → ℝ≥0) (l : ℝ) : ℝ :=
  ∫ x, (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0) ∂ν

/-- The largest number of upper cells that share one lower ancestor. -/
def fibreMax {Na Nb : ℕ} (anc : Fin Nb → Fin Na) : ℕ :=
  univ.sup fun a => (univ.filter fun u => anc u = a).card

end Step

/-! ## 2. U(1) evidence of one cell -/

/-- Standard Gaussian law of one complex amplitude (real and imaginary part independent N(0,1)). -/
def gauss2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Likelihood ratio of one block with SNR² `lam` and uniform unknown phase:
(2π)⁻¹ ∫₀^{2π} exp(√lam (g₁ cos ψ + g₂ sin ψ) − lam/2) dψ  (= e^{−lam/2} I₀(√lam |g|)). -/
def blockLR (lam : ℝ) (g : ℝ × ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π,
    Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2)

/-- H0 law of the statistic of one cell with `J` blocks. -/
def cellNull (J : ℕ) : Measure (Fin J → ℝ × ℝ) := Measure.pi (fun _ => gauss2)

/-- Likelihood ratio of one cell: product of the block ratios (independent phases per block). -/
def cellLR {J : ℕ} (lams : Fin J → ℝ) (g : Fin J → ℝ × ℝ) : ℝ := ∏ b, blockLR (lams b) (g b)

/-- `cellLR` as an `ℝ≥0`-valued density. -/
def cellLRnn {J : ℕ} (lams : Fin J → ℝ) (g : Fin J → ℝ × ℝ) : ℝ≥0 := (cellLR lams g).toNNReal

/-- The circle average (2π)⁻¹ ∫₀^{2π} exp(lam cos θ) dθ (= I₀(lam) = E0[blockLR lam ^ 2]). -/
def circAvg (lam : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Real.cos θ)

/-- Bound on log I₀(lam): lam²/4 (series) and, for lam > 1, lam − log(8 lam/π)/2 (Jordan + Gaussian integral). -/
def lapl (lam : ℝ) : ℝ :=
  if lam ≤ 1 then lam ^ 2 / 4 else min (lam ^ 2 / 4) (lam - Real.log (8 * lam / π) / 2)

/-- Bound on log E0[blockLR lam ^ (1+s)]: Jensen (s(1+s)lam/2, any s ≥ 0) and, for s ≤ 1, s · log I₀(lam). -/
def blm (s lam : ℝ) : ℝ :=
  if s ≤ 1 then min (s * lapl lam) (s * (1 + s) * lam / 2) else s * (1 + s) * lam / 2

/-! ## 3. Directed-search information states (surrogate grid) and cell counts -/

/-- Observation span T = 365 d in seconds. -/
def Tobs : ℝ := 31536000

/-- Characteristic age τ = 330 yr (Cas A) in seconds. -/
def TAUs : ℝ := 330 * 365.25 * 86400

/-- Parameter-space volume of the directed box (`VOL`): 5/τ³ (1500³ − 20³)/3. -/
def VOLc : ℝ := 5 / TAUs ^ 3 * (1500 ^ 3 - 20 ^ 3) / 3

/-- det of the averaged metric of `J` equal segments of length `l` is π⁶ l¹² Ppoly J. -/
def Ppoly (J : ℝ) : ℝ := (5 * J ^ 2 - 4) * (35 * J ^ 4 - 140 * J ^ 2 + 108) / 40824000

/-- Information states of the surrogate. -/
inductive St
  | start
  | coh (m : ℕ)
  | semi (n j : ℕ)
  deriving DecidableEq

/-- The block lengths allowed for semicoherent states: T/n with n = 2, 4, ..., 512. -/
def nList : Finset ℕ := {2, 4, 8, 16, 32, 64, 128, 256, 512}

/-- Valid states of the surrogate grid. -/
def St.Valid : St → Prop
  | St.start => True
  | St.coh m => 1 ≤ m ∧ m ≤ 256
  | St.semi n j => n ∈ nList ∧ 2 ≤ j ∧ j ≤ n

/-- Number of coherent blocks. -/
def St.nb : St → ℕ
  | St.start => 0
  | St.coh _ => 1
  | St.semi _ j => j

/-- Fraction of the year's SNR² per block. -/
def St.frac : St → ℝ
  | St.start => 0
  | St.coh m => (m : ℝ) / 256
  | St.semi n _ => 1 / (n : ℝ)

/-- Block (segment) length in seconds. -/
def St.seg : St → ℝ
  | St.start => 0
  | St.coh m => Tobs * m / 256
  | St.semi n _ => Tobs / n

/-- Cells of a state: one per unit metric volume (surrogate `MU_C = 1`). -/
def cellsReal : St → ℝ
  | St.start => 1
  | St.coh m => VOLc * π ^ 3 * (Tobs * m / 256) ^ 6 * Real.sqrt (Ppoly 1)
  | St.semi n j => VOLc * π ^ 3 * (Tobs / n) ^ 6 * Real.sqrt (Ppoly j)

/-- Integer cell count, at least one. -/
def cells (s : St) : ℕ := max 1 ⌈cellsReal s⌉₊

/-- Smallest cell count of a non-start state of the grid (state `semi 512 2`), about 5.4859e7. -/
def Nmin : ℝ := cellsReal (St.semi 512 2)

/-! ## 4. Population of sources -/

/-- Antenna/inclination factor of the surrogate population, `c = cos ι`. -/
def gp (c : ℝ) : ℝ := ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / 0.8

/-- Year-integrated SNR² of a source at depth `D` (Hz^{-1/2}) with `cos ι = c` (`rho2pop`). -/
def rho2 (D c : ℝ) : ℝ := 0.24 * Tobs * gp c / D ^ 2

/-- Block SNR² of state `s` for a source of year SNR² `r`. -/
def lams (s : St) (r : ℝ) : Fin s.nb → ℝ := fun _ => r * s.frac

/-- Population mean over `c = cos ι` uniform on [0,1] (lower Lebesgue integral; no measurability needed). -/
def popMean (g : ℝ → ℝ) : ℝ := (∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (g c)).toReal

/-! ## 5. Surrogate programs -/

/-- Free information space of a state: statistics of all its cells. -/
abbrev FreeSp (s : St) : Type := Fin (cells s) → (Fin s.nb → ℝ × ℝ)

/-- H0 law of the free information of a state. -/
def nullOf (s : St) : Measure (FreeSp s) := nullF (cells s) (cellNull s.nb)

/-- A surrogate program with node work `C`: a chain of valid states from `start`; for every step `k` (lower state
`chain k.castSucc`, upper state `chain k.succ`) a balanced ancestor map, a measurable adaptive prober that makes `C`
probes of upper cells seeing the lower statistics as free information, and a test in [0,1] of the free information and
the transcript; an end test of the last state's statistics. Labels of upper cells are finite (type `Y`) with laws
`Q0`/`Q1` (planted cell `Q1`); the bound holds for every choice. -/
structure Program (Y : Type) [Fintype Y] [DecidableEq Y] where
  K : ℕ
  chain : Fin (K + 1) → St
  chain_zero : chain 0 = St.start
  valid : ∀ k, (chain k).Valid
  C : ℕ
  Q0 : Y → ℝ
  Q1 : Y → ℝ
  hQ0 : Hitting.IsPMF Q0
  hQ1 : Hitting.IsPMF Q1
  anc : (k : Fin K) → Fin (cells (chain k.succ)) → Fin (cells (chain k.castSucc))
  balanced : ∀ (k : Fin K) (a : Fin (cells (chain k.castSucc))),
    (univ.filter fun u => anc k u = a).card ≤ cells (chain k.succ) / cells (chain k.castSucc) + 1
  prober : (k : Fin K) → Hitting.Prober (cells (chain k.succ)) (FreeSp (chain k.castSucc)) Y
  prober_meas : ∀ k, (prober k).IsMeasurable
  test : (k : Fin K) → FreeSp (chain k.castSucc) → List (Fin (cells (chain k.succ)) × Y) → ℝ
  test_meas : ∀ k t, Measurable (fun f => test k f t)
  test_nonneg : ∀ k f t, 0 ≤ test k f t
  test_le_one : ∀ k f t, test k f t ≤ 1
  endTest : FreeSp (chain (Fin.last K)) → ℝ
  endTest_meas : Measurable endTest
  endTest_nonneg : ∀ f, 0 ≤ endTest f
  endTest_le_one : ∀ f, endTest f ≤ 1

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Power in the view of step `k` for a source of year SNR² `r`. -/
def Program.power (p : Program Y) (k : Fin p.K) (r : ℝ) : ℝ :=
  Hitting.E1testM (p.prober k) (nullOf (p.chain k.castSucc))
    (rhoF (cellLRnn (lams (p.chain k.castSucc) r)) (p.anc k)) p.Q0 p.Q1 p.C (p.test k)

/-- Size (false-alarm probability) in the view of step `k`. -/
def Program.size (p : Program Y) (k : Fin p.K) : ℝ :=
  Hitting.E0testM (p.prober k) (nullOf (p.chain k.castSucc)) p.Q0 p.C (p.test k)

/-- Power of the end test (planted cell uniform among the last state's cells). -/
def Program.endPower (p : Program Y) (r : ℝ) : ℝ :=
  ((cells (p.chain (Fin.last p.K)) : ℕ) : ℝ)⁻¹ * ∑ u, ∫ f, p.endTest f ∂(Hitting.lawM
    (nullOf (p.chain (Fin.last p.K))) (rhoF (cellLRnn (lams (p.chain (Fin.last p.K)) r)) id) u)

/-- Size of the end test. -/
def Program.endSize (p : Program Y) : ℝ := ∫ f, p.endTest f ∂(nullOf (p.chain (Fin.last p.K)))

/-- `p` detects at depth `D` with population power `β` and size `α` in every view. -/
def Program.DetectsAt (p : Program Y) (D β α : ℝ) : Prop :=
  (∀ k : Fin p.K, β ≤ popMean (fun c => p.power k (rho2 D c)) ∧ p.size k ≤ α) ∧
  β ≤ popMean (fun c => p.endPower (rho2 D c)) ∧ p.endSize ≤ α

end GwPaper.Tm

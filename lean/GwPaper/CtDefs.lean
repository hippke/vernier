-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwQ1.Noncentral
import GwQ1.MaxTest
import GwReach.Shift

/-!
# Group Ct: the model lemmas behind Vernier's certificates -- shared definitions

Paper, Sect. 3.2 (off-grid interpolation, signal loss absorbed into the
certified mismatch) and Sect. 3.4 (union bound over the reachable final bank, nearest-template lineage
in each child map, sum of single-stage misses integrated over orientations, uniform intra-cell offsets from random
shifts, cell-averaged phase-loss bound).
Sources: `python/vernier/{retained,plan_law,twins,cert,planner_shapes}.py`,
`src/combine/coh_segcomb.c`, `docs/lean.md`, `lean/GwReach/*.lean`,
`PruneTree/PhaseCos.lean` (Vernier's `PruneTree` library; ported by Ta as `TaPhaseCos`).

All definitions are plain (no `sorry`, no hidden hypotheses). Sub-parts:
* Ta: retained power of a phase-error pattern (`retPow`) vs. its mean-square phase error (`msPhase`), the cubic
  phase (`cubicPhase`), segment phase error, nearest-bin and four-tap interpolation;
* Tb: cell-averaged retained power under a uniform shift (A3* = BCC offset law `bccCdfLb`, atom discretisation);
* Tc: lineage through child windows and bank counts (`bccHom`, `truncOct`);
* Td: chi-square / non-central chi-square laws of even dof (`ncxD`, `ncCdf`), ladder power assembly (`lamStage`);
* Tf: one atlas certificate end to end.

Conventions.
* Phases are in RADIANS in `retPow`/`msPhase` (the cos/sin arguments); `cubicPhase` is in CYCLES (Vernier's
  `phase_model.py`), so a template offset `Δθ` gives the radian error `2π · cubicPhase Δθ t`.
* Even degrees of freedom `2d` (`d ≥ 1`): `GwQ1.chi2 n` is the chi-square law with `2n+2` dof and `GwQ1.chiSf n` its
  survival function, so dof `2d` is index `d - 1`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-! ## Retained-power laws (`vernier/retained.py`) -/

/-- Retained-power law `cos2/1`: `cos²(√m)` for `m ≤ (π/2)²`, `0` beyond. -/
def retCos2 (m : ℝ) : ℝ := if m ≤ (π / 2) ^ 2 then Real.cos (Real.sqrt m) ^ 2 else 0

/-- Retained-power law `linear/1`: `max 0 (1 - m)`. -/
def retLin (m : ℝ) : ℝ := max 0 (1 - m)

/-- Lattice mismatch of the certificate law: `m = amp · (√(μ t) + σ)²` (`retained.retained`, `plan_law.ladder_pdet`):
lattice mismatch `μ`, normalised squared offset `t ∈ [0,1]`, segment phase error `σ` (radians RMS), gap amplification
`amp`. -/
def latMis (amp μ σ t : ℝ) : ℝ := amp * (Real.sqrt (μ * t) + σ) ^ 2

/-! ## Phase-error patterns (radians) -/

/-- Retained power fraction of a phase-error pattern `X g i` (group `g`, sample `i`): the group weights `v g`
average the coherent power fractions `|Σ_i w g i · e^{i X g i}|²` of the groups (segments). For a template whose phase
differs from the signal's by `X`, this is the fraction of the matched non-centrality that the template keeps. -/
def retPow {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ) : ℝ :=
  ∑ g ∈ G, v g * ((∑ i ∈ s g, w g i * Real.cos (X g i)) ^ 2 + (∑ i ∈ s g, w g i * Real.sin (X g i)) ^ 2)

/-- Weighted mean-square phase error about group constants `c g` (any constants: the coherent power of a group does
not see a constant phase). -/
def msPhase {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ)
    (c : γ → ℝ) : ℝ :=
  ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (X g i - c g) ^ 2

/-- Weights are a probability vector on every group and on the groups. -/
def IsWeights {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) : Prop :=
  (∀ g ∈ G, 0 ≤ v g) ∧ ∑ g ∈ G, v g = 1 ∧ (∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i) ∧ (∀ g ∈ G, ∑ i ∈ s g, w g i = 1)

/-- The cubic phase of the isolated-source model in cycles, `f t + ḟ t²/2 + f̈ t³/6`
(`vernier/phase_model.py`, `track_cycles_iso`), for parameters `θ = (f, ḟ, f̈)`. It is linear in `θ`. -/
def cubicPhase (θ : Fin 3 → ℝ) (t : ℝ) : ℝ := θ 0 * t + θ 1 * t ^ 2 / 2 + θ 2 * t ^ 3 / 6

/-- Weighted phase metric of the cubic phase over the groups: the quadratic form
`Δθ ↦ Σ_g v_g Σ_i w_gi (2π (φ_Δθ(t_gi) - φ̄_g(Δθ)))²`, `φ̄_g` the weighted group mean, written as a matrix. -/
def phaseMetric {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (t : γ → ι → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => ∑ g ∈ G, v g * ∑ i ∈ s g, w g i *
    ((2 * π) * (cubicPhase (Pi.single a 1) (t g i) - ∑ j ∈ s g, w g j * cubicPhase (Pi.single a 1) (t g j))) *
    ((2 * π) * (cubicPhase (Pi.single b 1) (t g i) - ∑ j ∈ s g, w g j * cubicPhase (Pi.single b 1) (t g j)))

/-- Quadratic form of a `3 × 3` matrix. -/
def qform (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, x a * M a b * x b

/-- Normalised sinc, `sin(π x)/(π x)`, `1` at `0` (numpy's `np.sinc`). -/
def sincN (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin (π * x) / (π * x)

/-- Mid-referenced normalised Dirichlet kernel of an `n`-sample DFT: `sin(π y)/(n sin(π y/n))` (`1` where the
denominator vanishes). The DFT bin `j` of a unit tone at fractional frequency `x` (time referenced to the segment
midpoint) has amplitude `dirN n (x - j)` times the tone's amplitude. -/
def dirN (n : ℕ) (y : ℝ) : ℝ :=
  if Real.sin (π * y / n) = 0 then 1 else Real.sin (π * y) / (n * Real.sin (π * y / n))

/-! ## Signal strength and statistics (`plan_law.py`, paper) -/

/-- Non-centrality of a source at depth `D` over a sub-span `L` (seconds): `ρ²(L) = 0.24 g(c) L / D²`
(paper), `g = GwQ1.gOrient` the orientation factor of `c = |cos ι|`. -/
def lamStage (L D c : ℝ) : ℝ := 24 / 100 * GwQ1.gOrient c * L / D ^ 2

/-- The non-central chi-square law with `2d` degrees of freedom and non-centrality `λ`, as the Poisson(`λ/2`)
mixture of the central laws `GwQ1.chi2 (d - 1 + j)` (`2d + 2j` dof). For `d = 2` this is `GwQ1.ncx2`. -/
def ncxD (d : ℕ) (lam : ℝ≥0) : Measure ℝ :=
  Measure.sum (fun j : ℕ => ENNReal.ofReal (GwQ1.poisW ((lam : ℝ) / 2) j) • GwQ1.chi2 (d - 1 + j))

/-- Its CDF as a real series, `P(X < x) = 1 - Σ_j poisW(λ/2, j) · chiSf(d-1+j, x)` (the miss probability of a stage
with threshold `x`). -/
def ncCdf (d : ℕ) (lam x : ℝ) : ℝ := 1 - ∑' j : ℕ, GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x

/-! ## The A3* (BCC) lattice in c-space (`twins_bank.py`, `planner_shapes._stage_box_count`, `plan_law.py`) -/

/-- The BCC lattice `{k ∈ ℤ³ : k₀ ≡ k₁ ≡ k₂ (mod 2)}` as the image of `ℤ³` under the basis `(2,0,0), (0,2,0),
(1,1,1)` (covolume 4). Vernier's A3* banks are linear images `x ↦ O + A (x + shift)` of this lattice. -/
def bccHom : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) where
  toFun k := ![2 * (k 0 : ℝ) + k 2, 2 * (k 1 : ℝ) + k 2, (k 2 : ℝ)]
  map_zero' := by
    funext i
    fin_cases i <;> simp
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The closed Voronoi cell of the BCC lattice, the truncated octahedron `|x_i| ≤ 1`, `|x₀ ± x₁ ± x₂| ≤ 3/2`
(volume 4, covering radius `√5/2`, square faces at distance 1, hexagonal faces at distance `√3/2`). -/
def truncOct : Set (Fin 3 → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ |x 0 + x 1 + x 2| ≤ 3 / 2 ∧ |x 0 + x 1 - x 2| ≤ 3 / 2 ∧
    |x 0 - x 1 + x 2| ≤ 3 / 2 ∧ |x 0 - x 1 - x 2| ≤ 3 / 2}

/-- Support function of `truncOct` in direction `g`: `max_{i ≠ j} (|g_i| + |g_j|/2)` (largest plus half the second
largest absolute entry; `planner_shapes._stage_box_count`, `h(g_d) = |g_d|_(1) + 0.5 |g_d|_(2)`). -/
def toSupp (g : Fin 3 → ℝ) : ℝ :=
  max (max (max (|g 0| + |g 1| / 2) (|g 0| + |g 2| / 2)) (max (|g 1| + |g 0| / 2) (|g 1| + |g 2| / 2)))
    (max (|g 2| + |g 0| / 2) (|g 2| + |g 1| / 2))

/-- The open truncated octahedron (strict inequalities): the points strictly closer to `0` than to every other BCC
point. -/
def truncOctOpen : Set (Fin 3 → ℝ) :=
  {x | (∀ i, |x i| < 1) ∧ |x 0 + x 1 + x 2| < 3 / 2 ∧ |x 0 + x 1 - x 2| < 3 / 2 ∧
    |x 0 - x 1 + x 2| < 3 / 2 ∧ |x 0 - x 1 - x 2| < 3 / 2}

/-- Squared Euclidean norm on `Fin 3 → ℝ` (the A3* mismatch is `(4 μ / 5) · sqn x` in c-space units). -/
def sqn (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Volume of the spherical cap of height `max 0 (ρ - d)` of a ball of radius `ρ`: `π h² (3ρ - h)/3`. -/
def capVol (ρ d : ℝ) : ℝ := π * (max 0 (ρ - d)) ^ 2 * (3 * ρ - max 0 (ρ - d)) / 3

/-- The certified CDF lower bound of `t = |δ|²/R²` for `δ` uniform on the A3* Voronoi cell of covering radius
`R` (`plan_law.bcc_cdf_lb`, `twins.a3star_cdf_lower`): ball volume minus the caps cut by the 8 hexagonal faces (at
distance `√(3/5)`) and the 6 square faces (at `2/√5`), over the cell volume `32/(5√5)`; clipped to `[0,1]`, `1` for
`t ≥ 1`. -/
def bccCdfLb (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 else
    max 0 (min 1 ((4 * π / 3 * Real.sqrt (max t 0) ^ 3 - 8 * capVol (Real.sqrt (max t 0)) (Real.sqrt (3 / 5))
      - 6 * capVol (Real.sqrt (max t 0)) (2 / Real.sqrt 5)) / (32 / (5 * Real.sqrt 5))))

/-! ## Segment phase error and the offset atoms -/

/-- R5 Lemma S2 (`plan_law.sigma_e`): RMS segment phase error (radians) of a segment spectrum read at a bin of
oversampling `P` (frequency residual `≤ 1/(2 P T)`), fd column residual `≤ y/(2T²)` and fdd residual `≤ z/(2T³)`:
`√((π/(P√12) + π z/(6√448))² + (π y/(2√180))²)`. -/
def sigmaE (P y z : ℝ) : ℝ :=
  Real.sqrt ((π / (P * Real.sqrt 12) + π * z / (6 * Real.sqrt 448)) ^ 2 + (π * y / (2 * Real.sqrt 180)) ^ 2)

/-- Running maximum of the certified CDF lower bound at the right endpoints `t_i = (i+1)/n`, `i ≤ j`, set to `1`
at the last atom (`plan_law.offset_law` / `twins.offset_law`). -/
def bccF (n j : ℕ) : ℝ :=
  if n ≤ j + 1 then 1 else (Finset.range (j + 1)).fold max (0 : ℝ) (fun i : ℕ => bccCdfLb (((i : ℝ) + 1) / n))

/-- Weight of the offset atom `j < n` (at `t_j = (j+1)/n`): `bccF n j - bccF n (j-1)` (`bccF n (-1) = 0`). -/
def bccW (n j : ℕ) : ℝ := bccF n j - (if j = 0 then 0 else bccF n (j - 1))

/-- Certified per-stage miss bound of the lattice law (`plan_law.ladder_pdet`): the offset-atom average of the
non-central chi-square CDF at the retained non-centrality, for `n` atoms, dof `2d`, threshold `x`, span `L`,
depth `D`, orientation node `c`, lattice mismatch `μ`, segment phase error `σ`, amplification `amp`. -/
def betaLat (n d : ℕ) (x L D c amp μ σ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, bccW n j * ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n))) x

end GwPaper.Ct

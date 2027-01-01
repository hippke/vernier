-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.ChDefs
import GwPaper.CkData

/-!
# Ck: shared definitions for the local-maximisation gain of the supremum test (stretch `D90 ≥ 141`)

Population bound 0.901676 at `D = 141` before the
boundary term `4·10⁻⁵`, margin 1.64e-3. Source: the U6 overlap-integral notes, Sect. 3.2 (Lemma R'1, Theorem R'), U6 R'' (Taylor
bounds), the design notes of part Ci Sect. 5. All definitions are complete (no sorry).

## Route (derivative at the true template, ONE extra field value per step, finitely many cells)
Translate the field to the source position (`ca_shift`), rotate the phase by `e^{iκθ₁}` (`κ = πT²/12`, phase
centring, 2F unchanged) and whiten (`ckStep = (chMwᵀ)⁻¹`). For a whitened step `s`, the 20 numbers
`ckV X s = (X(0), J₀, J₁, J₂, X̃(Δ_s))` (value, rotated whitened gradient, rotated value at `Δ_s = ckStep s`) are a
Gaussian vector whose law is that of `ckModel s ξ` with `ξ` standard on `Fin 4 × Fin 5`:
slots `0..3` are copied, slot 4 is `Rcov(γ̃(-Δ)) ξ₀ + Σ_a Rcov(β_a) ξ_{a+1} + √v ξ₄` (`ckGm`, `ckBeta`, `ckResVar`).
The step is chosen from the data value `d₀ = X(0) + A` and `g = (ε·J_a)_a` (`ε = d₀/|d₀|`) by the cell rule
`ckStepRule`: cell `(a, b)` of `(|d₀|, |g|)`, length `τ_ab = κ' ρ_b / r_a` (`κ' = 4/5`), direction the lattice rounding
`ckDir g` of `g/|g|` (countably many steps, no process-level conditioning). Given `(d₀, g)` the projection
`Y = ε · (data at the step)` is `N(ckMean, ckSig2)` and `2F ≥ Y²`.

## Index conventions
* noise / jet vector type `ckNoise = Fin 4 × Fin 5` (component `c`, slot `k`), block `ckBlk ξ k : V4`.
* r-cells `a = 0..120`: `r_a = 843/100 + a/40`, thresholds `ckT a = r_a²` (`a ≤ 120`), `ckT 121 = x = 130.73`.
* ρ-cells `b = 0..119`: `ρ_b = b/20`. Gaussian levels `k = 0..16`: `y_k = k/4`, `L_k = ckLtab[k]`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Phase centring, rotation, whitening -/

/-- Centring constant `κ = π T² / 12 = ⟨ψ₁, p₀⟩` (`ch_C1_zero`). -/
def ckKc : ℝ := π * Tspan ^ 2 / 12

/-- Phase rotation `Rcov(e^{iκθ₁})` (orthogonal, complex-linear). -/
def ckRot (θ : Θ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Rcov (Complex.exp (Complex.I * ((ckKc * θ 1 : ℝ) : ℂ)))

/-- Whitened step `s` to physical offset `Δ` with `chMwᵀ Δ = s` (`chMw` is lower triangular up to its zero pattern). -/
def ckStep (s : Fin 3 → ℝ) : Θ :=
  ![(s 0 - chMw 2 0 * (s 2 / chMw 2 2)) / chMw 0 0, s 1 / chMw 1 1, s 2 / chMw 2 2]

/-- Whitened centred phase `s · l(σ) = Σ_a s_a p_{a+1}(σ)` (orthonormal Legendre, `σ = 2t/T`). -/
def ckLin (s : Fin 3 → ℝ) (σ : ℝ) : ℝ := ∑ a : Fin 3, s a * chLegN (a.val + 1) σ

/-- Complex average over `σ ~ U(-1, 1)`. -/
def ckAvgC (f : ℝ → ℂ) : ℂ := (1 / 2 : ℂ) * ∫ σ in (-1 : ℝ)..1, f σ

/-- `γ̃(-Δ_s) = E e^{-i s·l}` (centred, whitened correlation at minus the step). -/
def ckGm (s : Fin 3 → ℝ) : ℂ := ckAvgC fun σ => Complex.exp (-(Complex.I * (ckLin s σ : ℂ)))

/-- `β_a(s) = E[i l_a e^{-i s·l}]` (U6's `c₁(s)`): covariance coefficient of the rotated value at the step with the
rotated whitened gradient. `Re β_a = E[l_a sin(s·l)]`. -/
def ckBeta (s : Fin 3 → ℝ) (a : Fin 3) : ℂ :=
  ckAvgC fun σ => Complex.I * (chLegN (a.val + 1) σ : ℂ) * Complex.exp (-(Complex.I * (ckLin s σ : ℂ)))

/-- Residual variance per real component, `1 - |γ̃|² - Σ_a |β_a|²` (Bessel: `≥ 0`, `ck_resVar_nonneg`). -/
def ckResVar (s : Fin 3 → ℝ) : ℝ := 1 - Complex.normSq (ckGm s) - ∑ a : Fin 3, Complex.normSq (ckBeta s a)

/-- Conditional variance of `Y` given `(d₀, g)`: residual plus the imaginary gradient part. -/
def ckSig2 (s : Fin 3 → ℝ) : ℝ := ckResVar s + ∑ a : Fin 3, (ckBeta s a).im ^ 2

/-- Conditional mean of `Y` given `(d₀, g)`: `|d₀| Re γ̃ + Σ_a Re β_a g_a`. -/
def ckMean (s : Fin 3 → ℝ) (d0 : V4) (g : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (twoF d0) * (ckGm s).re + ∑ a : Fin 3, (ckBeta s a).re * g a

/-! ## Field variables at the reference point `0` -/

/-- Rotated whitened gradient `J_a = D(ckRot · X)(0)[w_a]`, `w_a = ckStep e_a`:
`DX(0)[w_a] + κ (w_a)₁ Rcov(i) X(0)`. -/
def ckJ {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) (a : Fin 3) : V4 := fun c =>
  fderiv ℝ (fun θ => X θ ω c) 0 (ckStep (Pi.single a 1)) +
    ckKc * (ckStep (Pi.single a 1)) 1 * (Rcov Complex.I).mulVec (X 0 ω) c

/-- Rotated field value at the step `Δ_s`. -/
def ckXt {Ω : Type*} (X : Θ → Ω → V4) (s : Fin 3 → ℝ) (ω : Ω) : V4 :=
  (ckRot (ckStep s)).mulVec (X (ckStep s) ω)

/-- Noise / local vector index: component `c` and slot `k` (`0` value, `1..3` gradient, `4` value at the step). -/
abbrev ckNoise := Fin 4 × Fin 5

/-- Block `k` of a local vector. -/
def ckBlk (ξ : ckNoise → ℝ) (k : Fin 5) : V4 := fun c => ξ (c, k)

/-- The gradient blocks (slots `1, 2, 3`). -/
def ckJblk (ξ : ckNoise → ℝ) : Fin 3 → V4 := fun a => ckBlk ξ a.succ.castSucc

/-- The local vector of the field: value, rotated whitened gradient, rotated value at the step. -/
def ckV {Ω : Type*} (X : Θ → Ω → V4) (s : Fin 3 → ℝ) (ω : Ω) : ckNoise → ℝ := fun m =>
  if m.2 = 0 then X 0 ω m.1
  else if m.2 = 4 then ckXt X s ω m.1
  else ckJ X ω ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ m.1

/-- Explicit Gaussian model of `ckV X s`: slots `0..3` copied, slot 4 the regression on value and gradient plus the
independent residual `√v ξ₄`. -/
def ckModel (s : Fin 3 → ℝ) (ξ : ckNoise → ℝ) : ckNoise → ℝ := fun m =>
  if m.2 = 4 then
    (Rcov (ckGm s)).mulVec (ckBlk ξ 0) m.1 + ∑ a : Fin 3, (Rcov (ckBeta s a)).mulVec (ckJblk ξ a) m.1 +
      Real.sqrt (ckResVar s) * ξ (m.1, 4)
  else ξ m

/-- `g_a = ε · J_a` with `ε = d₀/|d₀|` (`unitDir 0 = 0`). -/
def ckG (d0 : V4) (J : Fin 3 → V4) : Fin 3 → ℝ := fun a => ∑ c, unitDir d0 c * J a c

/-- Euclidean norm on `ℝ³`. -/
def ckNorm3 (g : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ a, g a ^ 2)

/-! ## The step rule -/

/-- Lattice resolution of the direction rounding. -/
def ckNr : ℝ := 10 ^ 6

/-- Direction rounding: `w = round(N g/|g|)/N`, `ckDir g = w/|w|` (`0` for `g = 0`); countable range,
`|ckDir g - g/|g|| ≤ 2·10⁻⁶` (`ck_dir_close`). -/
def ckDir (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let w : Fin 3 → ℝ := fun i => (round (ckNr * (g i / ckNorm3 g)) : ℝ) / ckNr
  (ckNorm3 w)⁻¹ • w

/-- `r_a = 843/100 + a/40`. -/
def ckR (a : ℕ) : ℚ := 843 / 100 + (a : ℚ) / 40
/-- Thresholds `t_a = r_a²` for `a ≤ 120`, `t_121 = 130.73`. -/
def ckT (a : ℕ) : ℚ := if a ≤ 120 then ckR a ^ 2 else 13073 / 100
/-- `ρ_b = b/20`. -/
def ckRho (b : ℕ) : ℚ := (b : ℚ) / 20
/-- Step-length factor `κ' = 4/5`. -/
def ckKap : ℚ := 4 / 5
/-- Maximal whitened step length `0.45`. -/
def ckTmax : ℚ := 9 / 20
/-- Upper bound for `sup_{|u|=1} E(u·l)⁴` (true value 6.5725; this is `λ_max` of `E[|l|² l lᵀ]` rounded up). -/
def ckK4 : ℚ := 169 / 20
/-- Direction-rounding loss `δ ≥ |ckDir g - g/|g||`. -/
def ckDel : ℚ := 1 / 500000
/-- Rational upper bound of `√130.73`. -/
def ckSup : ℚ := 114338 / 10000
/-- Step length of cell `(a, b)`: `τ_ab = κ' ρ_b / r_a`. -/
def ckTau (a b : ℕ) : ℚ := ckKap * ckRho b / ckR a

/-- r-cell index of `r ≥ 0`: `⌊(r - 8.43)·40⌋`. -/
def ckCellA (r : ℝ) : ℕ := ⌊(r - 843 / 100) * 40⌋₊
/-- ρ-cell index: `⌊20 ρ⌋`. -/
def ckCellB (ρ : ℝ) : ℕ := ⌊20 * ρ⌋₊

/-- The step rule: whitened step chosen from the data value `d₀` and `g`. Zero outside the cell region
`8.43 ≤ |d₀|, |d₀|² < x, |g| < 6, τ ≤ 0.45` (so every step has whitened length `≤ 0.45`). -/
def ckStepRule (d0 : V4) (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if 843 / 100 ≤ Real.sqrt (twoF d0) ∧ twoF d0 < xThr ∧ ckNorm3 g < 6 ∧
      ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) ≤ ckTmax then
    ((ckTau (ckCellA (Real.sqrt (twoF d0))) (ckCellB (ckNorm3 g)) : ℚ) : ℝ) • ckDir g
  else 0

/-! ## Cell table (rational, checked by the kernel) -/

/-- Gaussian levels `y_k = k/4`. -/
def ckY (k : ℕ) : ℚ := (k : ℚ) / 4
/-- `L_k` (table). -/
def ckL (k : ℕ) : ℚ := ckLtab.getD k 0
/-- Lower bound of the chi-3 cell probability of ρ-cell `b`. -/
def ckPq (b : ℕ) : ℚ := ckPqTab.getD b 0

/-- Highest level `k ≤ 16` with `y_k² σ² ≤ d²` (search from the top). -/
def ckLevSearch (s2 d : ℚ) : ℕ → ℚ
  | 0 => ckL 0
  | k + 1 => if ckY (k + 1) ^ 2 * s2 ≤ d ^ 2 then ckL (k + 1) else ckLevSearch s2 d k

/-- Certified lower bound of the conditional detection probability on cell `(a, b)` (U6 R' (v)-(vi)):
with `τ = τ_ab`, `A = 1 - τ²/2`, `B = τ - τ³K4/6 - τδ`, `m = r_a A + ρ_b B`, `σ² = τ⁴(K4/3 - 1/4)`:
`0` unless `0 < τ ≤ 0.45`, `B ≥ 0` and `m ≥ ckSup`; then the highest level `L_k` with `y_k σ ≤ m - ckSup`. -/
def ckLev (a b : ℕ) : ℚ :=
  let τ := ckTau a b
  let A := 1 - τ ^ 2 / 2
  let B := τ - τ ^ 3 * ckK4 / 6 - τ * ckDel
  let d := ckR a * A + ckRho b * B - ckSup
  if 0 < τ ∧ τ ≤ ckTmax ∧ 0 ≤ B ∧ 0 ≤ d then ckLevSearch (τ ^ 4 * (ckK4 / 3 - 1 / 4)) d 16 else 0

/-- Cell weight `w_a = Σ_b P_lo(ρ-cell b) L_ab`. -/
def ckW (a : ℕ) : ℚ := ∑ b ∈ Finset.range 120, ckPq b * ckLev a b

/-- Running-minimum weight `w̃_a` (table). -/
def ckWt (a : ℕ) : ℚ := ckWtTab.getD a 0

/-- Abel weights: `ω_0 = w̃_0`, `ω_a = w̃_a - w̃_{a-1}` (`1 ≤ a ≤ 120`), `ω_121 = 1 - w̃_120`. -/
def ckOm (a : ℕ) : ℚ :=
  if a = 0 then ckWt 0 else if a ≤ 120 then ckWt a - ckWt (a - 1) else 1 - ckWt 120

/-- Upper bounds of the population Poisson weights at `D = 141` (table). -/
def ckWup (j : ℕ) : ℚ := ckWupTab.getD j 0

/-- Boundary term `4·10⁻⁵ ≥ P(θ₀ within whitened distance 0.45 of ∂K)` (exact slab sum 3.149e-5). -/
def ckEps : ℚ := 1 / 25000

/-- The per-source power bound `B(λ) = Σ_{a ≤ 121} ω_a Q(t_a; λ)`. -/
def ckB (lam : ℝ) : ℝ := ∑ a ∈ Finset.range 122, (ckOm a : ℝ) * GwQ1.Qtail (ckT a) lam

/-- Matrix of `ckModel s` (`ck_model_eq_mulVec`). -/
def ckModelMat (s : Fin 3 → ℝ) : Matrix ckNoise ckNoise ℝ := fun m n =>
  if m.2 = 4 then
    (if n.2 = 0 then Rcov (ckGm s) m.1 n.1
     else if n.2 = 4 then (if m.1 = n.1 then Real.sqrt (ckResVar s) else 0)
     else Rcov (ckBeta s ⟨(n.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩) m.1 n.1)
  else if m = n then 1 else 0

/-- Put the value block `x` at slot 0 and `η` (slots `0..3` of `Fin 4 × Fin 4`) at slots `1..4`. -/
def ckGlue (x : V4) (η : Fin 4 × Fin 4 → ℝ) : ckNoise → ℝ := fun m =>
  if h : m.2 = 0 then x m.1 else η (m.1, m.2.pred h)

/-- Base vector at the reference point `0` with one extra point `Δ` (physical coordinates): value, partials
`∂_k X(0)`, value `X(Δ)`. -/
def ckBase {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (ω : Ω) : ckNoise → ℝ := fun m =>
  if m.2 = 0 then X 0 ω m.1
  else if m.2 = 4 then X Δ ω m.1
  else fderiv ℝ (fun θ => X θ ω m.1) 0 (Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1)

/-- Covariance function `C(θ' - θ) = Rcov(γ(θ' - θ))` entry `(c, c')`. -/
def ckC (c c' : Fin 4) (Δ : Θ) : ℝ := Rcov (gam Δ) c c'

/-- Position and derivative direction of a base slot: slot 0 `(0, none)`, slots `1..3` `(0, e_k)`, slot 4 `(Δ, none)`. -/
def ckPos (Δ : Θ) (k : Fin 5) : Θ := if k = 4 then Δ else 0
def ckDirOf (k : Fin 5) : Option Θ :=
  if k = 0 ∨ k = 4 then none else some (Pi.single ⟨(k.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1)

/-- Covariance of the base vector: `E[B_m B_n]` with `B_m` = value or derivative of `X_{m.1}` at `ckPos m.2`:
`∂_v^{(θ)} ∂_w^{(θ')} C(θ' - θ)` evaluated at `θ' - θ = ckPos n.2 - ckPos m.2`. -/
def ckBaseCov (Δ : Θ) (m n : ckNoise) : ℝ :=
  let z := ckPos Δ n.2 - ckPos Δ m.2
  match ckDirOf m.2, ckDirOf n.2 with
  | none, none => ckC m.1 n.1 z
  | some v, none => -(fderiv ℝ (ckC m.1 n.1) z v)
  | none, some w => fderiv ℝ (ckC m.1 n.1) z w
  | some v, some w => -(fderiv ℝ (fun y => fderiv ℝ (ckC m.1 n.1) y w) z v)

/-- Sources whose whitened 0.45-neighbourhood stays in `K`. -/
def ckKin : Set Θ := {θ₀ | ∀ s : Fin 3 → ℝ, ckNorm3 s ≤ 9 / 20 → θ₀ + ckStep s ∈ Kbox}

end GwPaper.Cr

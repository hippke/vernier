-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Ch: shared definitions for the Rice-density bound at `x = 130.73` (no sorry)

Target: `ch_rice_sum_le` in `GwPaper/ChMain.lean` (frozen): `Σ_J faceVol J · riceDensity P X J 130.73 ≤ 0.01`.
Sources: the U5 correlated-field notes, §2 (Lemma R2), the U7 Kac-Rice notes, §T (Lemmas T1-T3, Theorem T), the U11 facet-area notes, §S (Theorem T', facet areas).

## Route (no Gaussian-regression limit, no conditional laws, no Borell-TIS)
1. (`ChJetCalc`) The integrand of `riceDensity` is `chRiceInt J u ε (jetVec X ω)`, an explicit function of the jet.
2. (`ChLaw`) The jet law equals the law of the explicit linear model `chModelJet ξ = chAmod.mulVec ξ`, `ξ` standard
   Gaussian on `Noise = Fin 4 × Fin 7` (component `c`, orthonormal Legendre index `j ≤ 6` on the span): the channel
   Wiener integrals projected on `p_0, …, p_6`, which span every phase-derivative product of order `≤ 2`.
3. (`ChU2`) `chRiceInt` is invariant under orthogonal maps of the component index, the model is equivariant under the
   unitary group `U(2)` of the two complex channels; rotating the value `x = ξ(·,0)` to `|x| e₀` (Fubini + rotation
   invariance of the standard Gaussian) gives an integral over `x` and the remaining noise `ξ' : Noise' = Fin 4 × Fin 6`.
4. (`ChReducedAlg`, `ChGaussBox`, `ChFaceReduce`) In the rotated frame the face gradient is `2|x| Uᵀη` with `η = ξ'(1,·)`
   independent of all other ingredients; the face Hessian is `-H = 2|x| Uᵀ(negS)U - 2wwᵀ`, so `|det H| 1{-H ⪰ 0} ≤
   (2|x|)^k chDetPos(Uᵀ negS U)` (Loewner monotonicity of det); the box probability is at most
   `vol(box) (2π)^{-k/2} det(UᵀU)^{-1/2}` for every `ε`. Hence for every face, with `c = 1 + 10⁻⁶`,
   `ρ_J(u) ≤ c^k (2π)^{-k/2} det(UᵀU)^{-1/2} · chFaceE J v` for any `0 < v < u`.
5. Face bounds: vertices = χ²₄ tail; edges/facets crude (`negS ⪯ (r + ‖β‖_F) I`, `E‖β‖²_F = 1202/91`);
   interior = U7: Hadamard in the rational Cayley basis `chRot`, Isserlis polynomial, Hölder (p = 10), EMG tail cells.
6. Numbers: plain real leaves (`ChNum*`), then `ChSum`.

## Conventions
* Whitened (orthonormal Legendre) coordinates `l_a = p_{a+1}`, `p_j = √(2j+1) P_j(s)`, `s = 2t/T ~ U(-1,1)`.
* `chPsi k s = ∂φ/∂θ_k` at `t = T s / 2` (NOT centred); `chMw k a = ⟨ψ_k, p_{a+1}⟩`, `g = chMw chMwᵀ`
  (`det g = π⁶T¹²/13608000`), whitened face tangents `chU J = chMwᵀ · chV J`.
* Canonical noise of the rotated frame: `ξ'(0,j)` (Re channel 1, `p_{j+1}`), `ξ'(1,a)` (= `η`, Im channel 1),
  `ξ'(3,a)` (= `c`), `ξ'(2,a)` (= `d`); `negS r ξ' = r I + β - (q qᵀ + c cᵀ + d dᵀ)/r` (U7's `-S`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-! ## Standard Gaussian on a finite index type -/

/-- Standard Gaussian law on `ι → ℝ` (product of `N(0,1)`). -/
def chStd (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-! ## Legendre polynomials and the phase derivatives -/

/-- Legendre polynomials `P_0, …, P_6` (zero above). -/
def chLegP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, s => s
  | 2, s => (3 * s ^ 2 - 1) / 2
  | 3, s => (5 * s ^ 3 - 3 * s) / 2
  | 4, s => (35 * s ^ 4 - 30 * s ^ 2 + 3) / 8
  | 5, s => (63 * s ^ 5 - 70 * s ^ 3 + 15 * s) / 8
  | 6, s => (231 * s ^ 6 - 315 * s ^ 4 + 105 * s ^ 2 - 5) / 16
  | _, _ => 0

/-- Orthonormal Legendre polynomial `p_j = √(2j+1) P_j` for the uniform law on `[-1, 1]`. -/
def chLegN (j : ℕ) (s : ℝ) : ℝ := Real.sqrt (2 * (j : ℝ) + 1) * chLegP j s

/-- Average over `s ~ U(-1, 1)`. -/
def chAvg (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ s in (-1 : ℝ)..1, f s

/-- Phase derivative `ψ_k = ∂φ_θ/∂θ_k = 2π t^{k+1}/(k+1)!` at `t = T s / 2` (not centred). -/
def chPsi (k : Fin 3) (s : ℝ) : ℝ :=
  2 * π * (Tspan / 2 * s) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)

/-- Model coefficient `⟨ψ_k, p_j⟩`. -/
def chC1 (k : Fin 3) (j : ℕ) : ℝ := chAvg fun s => chPsi k s * chLegN j s

/-- Model coefficient `⟨ψ_k ψ_l, p_j⟩`. -/
def chC2 (k l : Fin 3) (j : ℕ) : ℝ := chAvg fun s => chPsi k s * chPsi l s * chLegN j s

/-! ## The explicit Gaussian model of the jet -/

/-- Model noise: component `c` (Re Z₁, Im Z₁, Re Z₂, Im Z₂) and Legendre index `j ≤ 6`. -/
abbrev Noise := Fin 4 × Fin 7

/-- Model matrix: `∂^a Z(0) = Σ_j ⟨Π_{k∈a}(-i ψ_k), p_j⟩ ζ_j` in real components
(value: `δ_{j0}`; first order: multiplication by `-i`; second order: multiplication by `-1`). -/
def chAmod : Matrix JetIdx Noise ℝ := fun p m =>
  match p.2 with
  | Sum.inl _ => if p.1 = m.1 ∧ m.2 = 0 then 1 else 0
  | Sum.inr (Sum.inl k) => chC1 k m.2 * Rcov (-Complex.I) p.1 m.1
  | Sum.inr (Sum.inr kl) => -(chC2 kl.1 kl.2 m.2 * if p.1 = m.1 then 1 else 0)

/-- The model jet. -/
def chModelJet (ξ : Noise → ℝ) : JetIdx → ℝ := chAmod.mulVec ξ

/-! ## The Rice integrand as a function of the jet -/

/-- Value of component `c`. -/
def chVal (z : JetIdx → ℝ) (c : Fin 4) : ℝ := z (c, Sum.inl ())

/-- Directional first derivative of component `c` along `v`. -/
def chD1 (z : JetIdx → ℝ) (c : Fin 4) (v : Θ) : ℝ := ∑ k, v k * z (c, Sum.inr (Sum.inl k))

/-- Second derivative of component `c` along `(v, w)` (first `v`, then `w`, as in `iteratedFDeriv`). -/
def chD2 (z : JetIdx → ℝ) (c : Fin 4) (v w : Θ) : ℝ :=
  ∑ k, ∑ l, v k * w l * z (c, Sum.inr (Sum.inr (k, l)))

/-- Face gradient of `G = |X|²`: `2 Σ_c X_c ∂_i X_c`. -/
def chGrad (J : Face) (z : JetIdx → ℝ) (i : FreeIdx J) : ℝ :=
  2 * ∑ c, chVal z c * chD1 z c (faceTan J i)

/-- Face Hessian of `G`: `H_ij = 2 Σ_c (∂_i X_c ∂_j X_c + X_c ∂_j ∂_i X_c)` (exactly the `H` of `riceDensity`). -/
def chHess (J : Face) (z : JetIdx → ℝ) : Matrix (FreeIdx J) (FreeIdx J) ℝ := fun i j =>
  2 * ∑ c, (chD1 z c (faceTan J i) * chD1 z c (faceTan J j) + chVal z c * chD2 z c (faceTan J j) (faceTan J i))

open Classical in
/-- The integrand of `riceDensity` as a function of the jet vector. -/
def chRiceInt (J : Face) (u ε : ℝ) (z : JetIdx → ℝ) : ℝ :=
  if (∀ i : FreeIdx J, |chGrad J z i| ≤ (1 + 1 / 10 ^ 6) * ε) ∧ (-(chHess J z)).PosSemidef ∧
      u - 1500 * ε ≤ ∑ c, chVal z c ^ 2
    then |(chHess J z).det| else 0

/-! ## Rotations of the component index -/

/-- Action of a 4x4 matrix on the component index of a model noise vector (`n` Legendre slots). -/
def chBlockAct {n : ℕ} (O : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 × Fin n → ℝ) : Fin 4 × Fin n → ℝ :=
  fun m => ∑ c', O m.1 c' * ξ (c', m.2)

/-- Action of a 4x4 matrix on the component index of a jet vector. -/
def chCompAct (O : Matrix (Fin 4) (Fin 4) ℝ) (z : JetIdx → ℝ) : JetIdx → ℝ :=
  fun p => ∑ c', O p.1 c' * z (c', p.2)

/-- Real form of the `SU(2)` matrix `|x|⁻¹ [[z₁, -z̄₂], [z₂, z̄₁]]` (`z₁ = x₀ + i x₁`, `z₂ = x₂ + i x₃`):
orthogonal, complex-linear on `ℂ²`, first column `x/|x|`; the identity at `x = 0`. -/
def chU2 (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if twoF x = 0 then 1 else
    (Real.sqrt (twoF x))⁻¹ •
      !![x 0, -x 1, -x 2, -x 3;
         x 1, x 0, x 3, -x 2;
         x 2, -x 3, x 0, x 1;
         x 3, x 2, -x 1, x 0]

/-! ## The rotated frame and the canonical variables -/

/-- Noise without the value slot `j = 0` (index `j'` stands for `p_{j'+1}`). -/
abbrev Noise' := Fin 4 × Fin 6

/-- Put the value block `x` at `j = 0` and `ξ'` at `j ≥ 1`. -/
def chGlue (x : Fin 4 → ℝ) (ξ' : Noise' → ℝ) : Noise → ℝ := fun m =>
  if h : m.2 = 0 then x m.1 else ξ' (m.1, m.2.pred h)

/-- First unit vector of `ℝ⁴`. -/
def chE0 : Fin 4 → ℝ := Pi.single 0 1

/-- `|x| = √(2F)`. -/
def chRad (x : Fin 4 → ℝ) : ℝ := Real.sqrt (twoF x)

/-- Whitening matrix `chMw k a = ⟨ψ_k, p_{a+1}⟩` in closed form (lower triangular up to the zero pattern). -/
def chMw : Matrix (Fin 3) (Fin 3) ℝ :=
  !![π * Tspan / Real.sqrt 3, 0, 0;
     0, π * Tspan ^ 2 / (6 * Real.sqrt 5), 0;
     π * Tspan ^ 3 / (40 * Real.sqrt 3), 0, π * Tspan ^ 3 / (60 * Real.sqrt 7)]

/-- Physical face tangents as columns. -/
def chV (J : Face) : Matrix (Fin 3) (FreeIdx J) ℝ := fun k i => faceTan J i k

/-- Whitened face tangents `U_J = chMwᵀ V_J`. -/
def chU (J : Face) : Matrix (Fin 3) (FreeIdx J) ℝ := chMwᵀ * chV J

/-- Rational parts of the Legendre triple products `E[P_{a+1} P_{b+1} P_{j+1}]`. -/
def chKapR : Fin 3 → Fin 3 → Fin 6 → ℚ :=
  ![![![0, 2/15, 0, 0, 0, 0], ![2/15, 0, 3/35, 0, 0, 0], ![0, 3/35, 0, 4/63, 0, 0]],
    ![![2/15, 0, 3/35, 0, 0, 0], ![0, 2/35, 0, 2/35, 0, 0], ![3/35, 0, 4/105, 0, 10/231, 0]],
    ![![0, 3/35, 0, 4/63, 0, 0], ![3/35, 0, 4/105, 0, 10/231, 0], ![0, 4/105, 0, 2/77, 0, 100/3003]]]

/-- `κ_{ab,j} = E[l_a l_b p_{j+1}] = √((2a+3)(2b+3)(2j+3)) · E[P_{a+1} P_{b+1} P_{j+1}]` (closed form). -/
def chKap (a b : Fin 3) (j : Fin 6) : ℝ :=
  Real.sqrt ((2 * (a : ℝ) + 3) * (2 * (b : ℝ) + 3) * (2 * (j : ℝ) + 3)) * (chKapR a b j : ℝ)

/-- Embedding of the three first-order Legendre slots into the six. -/
def chI3 (a : Fin 3) : Fin 6 := Fin.castLE (by norm_num) a

def chXr (ξ' : Noise' → ℝ) (j : Fin 6) : ℝ := ξ' (0, j)
def chQ (ξ' : Noise' → ℝ) (a : Fin 3) : ℝ := ξ' (0, chI3 a)
def chEta (ξ' : Noise' → ℝ) (a : Fin 3) : ℝ := ξ' (1, chI3 a)
def chCc (ξ' : Noise' → ℝ) (a : Fin 3) : ℝ := ξ' (3, chI3 a)
def chDd (ξ' : Noise' → ℝ) (a : Fin 3) : ℝ := ξ' (2, chI3 a)

/-- Whitened Hessian residual `β_ab = Σ_j κ_{ab,j} ξ'(0,j)`. -/
def chBeta (ξ' : Noise' → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun a b => ∑ j, chKap a b j * chXr ξ' j

/-- U7's `-S = r I + β - (q qᵀ + c cᵀ + d dᵀ)/r` in whitened coordinates. -/
def chNegS (r : ℝ) (ξ' : Noise' → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun a b =>
  (if a = b then r else 0) + chBeta ξ' a b -
    (chQ ξ' a * chQ ξ' b + chCc ξ' a * chCc ξ' b + chDd ξ' a * chDd ξ' b) / r

open Classical in
/-- `det A · 1{A ⪰ 0}`. -/
def chDetPos {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  if A.PosSemidef then A.det else 0

/-- Face expectation `E[det(Uᵀ negS U) 1{⪰ 0} 1{2F ≥ v}]` over the value `x` and the rotated-frame noise. -/
def chFaceE (J : Face) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) *
      (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') ∂(chStd (Fin 4))

/-- Interior face expectation (whitened, no tangent matrix). -/
def chIntE (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ξ', ENNReal.ofReal (chDetPos (chNegS (chRad x) ξ')) *
      (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') ∂(chStd (Fin 4))

/-- Number of free coordinates of a face. -/
abbrev faceDim (J : Face) : ℕ := Fintype.card (FreeIdx J)

/-- Gram determinant `det(U_Jᵀ U_J) = det(V_Jᵀ g V_J)`. -/
def chGram (J : Face) : ℝ := ((chU J)ᵀ * chU J).det

/-- The gradient-box slack `c = 1 + 10⁻⁶`. -/
def chCk : ℝ := 1 + 1 / 10 ^ 6

/-- Prefactor of the face reduction: `c^k (2π)^{-k/2} det(UᵀU)^{-1/2}`. -/
def chPref (J : Face) : ℝ :=
  chCk ^ faceDim J * (2 * π) ^ (-(faceDim J : ℝ) / 2) / Real.sqrt (chGram J)

/-! ## Interior: rotated basis and the covariance numbers (U5/U7) -/

/-- U5's exact rational Cayley rotation of `w = (-166/5, 919/20, 3179/100)`; columns `p_i`. -/
def chRot : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-10093833 / 21126233, -15573300 / 21126233, -10094780 / 21126233;
     -14937500 / 21126233, -2208 / 21126233, 14939505 / 21126233;
     -11013780 / 21126233, 14275505 / 21126233, -11010192 / 21126233]

/-- Coefficient of `ξ'(0,j)` in `a_i = -p_iᵀ β p_i`. -/
def chAlpha (i : Fin 3) (j : Fin 6) : ℝ := -(∑ a, ∑ b, chRot a i * chRot b i * chKap a b j)

def chAi (i : Fin 3) (ξ' : Noise' → ℝ) : ℝ := ∑ j, chAlpha i j * chXr ξ' j
def chQi (i : Fin 3) (ξ' : Noise' → ℝ) : ℝ := ∑ a, chRot a i * chQ ξ' a
def chCi (i : Fin 3) (ξ' : Noise' → ℝ) : ℝ := ∑ a, chRot a i * chCc ξ' a
def chDi (i : Fin 3) (ξ' : Noise' → ℝ) : ℝ := ∑ a, chRot a i * chDd ξ' a
/-- `R_i = |B p_i|² = q_i² + c_i² + d_i²`. -/
def chRi (i : Fin 3) (ξ' : Noise' → ℝ) : ℝ := chQi i ξ' ^ 2 + chCi i ξ' ^ 2 + chDi i ξ' ^ 2
/-- Diagonal entry `e_i = (pᵀ negS p)_ii = r - a_i - R_i / r`. -/
def chEi (i : Fin 3) (r : ℝ) (ξ' : Noise' → ℝ) : ℝ := r - chAi i ξ' - chRi i ξ' / r

/-- `Cov(a_i, a_j)`. -/
def chCa (i j : Fin 3) : ℝ := ∑ k, chAlpha i k * chAlpha j k
/-- `Cov(a_i, q_j)`. -/
def chCaq (i j : Fin 3) : ℝ := ∑ a, chAlpha i (chI3 a) * chRot a j
/-- `κ = Σ_{i<j} Cov(a_i, a_j)` (U5: `-2.031768`). -/
def chKappa : ℝ := chCa 0 1 + chCa 0 2 + chCa 1 2
/-- Isserlis coefficient of `y` (U7: `-11.031768`). -/
def chK1 : ℝ := chKappa - 9
/-- Isserlis coefficient of `1/y` (U7: `33.083291`). -/
def chK2 : ℝ :=
  27 - 3 * chKappa - 2 * (chCaq 0 2 * chCaq 1 2 + chCaq 0 1 * chCaq 2 1 + chCaq 1 0 * chCaq 2 0)

/-! ## Gaussian tail functions, radial integrals, EMG cells -/

/-- Standard normal survival function `Φ̄(z) = P(N(0,1) > z)`. -/
def chPhibar (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi z)

/-- Standard normal density. -/
def chPhi (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

/-- Closed forms of `J_n(y) = ∫_y^∞ r^n φ(r) dr`: `J_0 = Φ̄`, `J_1 = φ`, `J_{n+2} = y^{n+1} φ + (n+1) J_n`. -/
def chJc : ℕ → ℝ → ℝ
  | 0, y => chPhibar y
  | 1, y => chPhi y
  | n + 2, y => y ^ (n + 1) * chPhi y + (n + 1) * chJc n y

/-- `E[h(|x|) 1{|x| > y}]` for `x ~ N(0, I₄)` (chi-4 density `r³ e^{-r²/2} / 2`). -/
def chChiTail (h : ℝ → ℝ) (y : ℝ) : ℝ := ∫ r in Ioi y, h r * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2)

/-- Exponentially modified Gaussian tail `P(N(0,s²) + Exp(μ) > c)`. -/
def chEmg (c s μ : ℝ) : ℝ :=
  chPhibar (c / s) + Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * (1 - chPhibar (c / s - μ * s))

/-- Cell `k` (q-cell `[-8 + k/10, -8 + (k+1)/10]`) of U7's tail bound for `P(a' + t q + (q² + X)/ȳ > ȳ)`. -/
def chPeCell (yb t s : ℝ) (k : ℕ) : ℝ :=
  let q0 : ℝ := -8 + (k : ℝ) / 10
  let q1 : ℝ := q0 + 1 / 10
  (chPhibar q0 - chPhibar q1) *
    min 1 (chEmg (min (yb - t * q0 - q0 ^ 2 / yb) (yb - t * q1 - q1 ^ 2 / yb)) s (yb / 2))

/-- Sum of the cells `k0 ≤ k < k1`. -/
def chPeChunk (yb t s : ℝ) (k0 k1 : ℕ) : ℝ := ∑ k ∈ Finset.Ico k0 k1, chPeCell yb t s k

/-- Lower bound `ȳ = 11.43372 ≤ √130.73` used for the level (`v = ȳ²`) and in the tail event. -/
def chYb : ℝ := 1143372 / 100000

/-- Standard deviation of the part of `a_i` independent of `q_i`. -/
def chSp (i : Fin 3) : ℝ := Real.sqrt (chCa i i - chCaq i i ^ 2)

/-- U7's bound on `P(a_i + R_i/ȳ > ȳ)`: 160 cells of width 1/10 on `[-8, 8]` plus `2 Φ̄(8)`. -/
def chPeDir (i : Fin 3) : ℝ := chPeChunk chYb (chCaq i i) (chSp i) 0 160 + 2 * chPhibar 8

/-- `(E|N(0,1)|^30)^{1/30} = (29!!)^{1/30}`. -/
def chA30 : ℝ := (∏ k ∈ Finset.range 15, (2 * (k : ℝ) + 1)) ^ ((1 : ℝ) / 30)
/-- `(E (χ²₃)^30)^{1/30} = (Π_{k<30} (3 + 2k))^{1/30}`. -/
def chR30 : ℝ := (∏ k ∈ Finset.range 30, (3 + 2 * (k : ℝ))) ^ ((1 : ℝ) / 30)

/-! ## Faces: exact parametric volumes -/

/-- Exact parametric volume of face `J` (U11 / audit m1): interior `5(f₁³-f₀³)/(3τ³)`; facets `f = f₀,f₁`:
`5f²/τ³`; facets `fd` fixed: `5(f₁²-f₀²)/(2τ²)`; facets `fdd` fixed: `(f₁²-f₀²)/(2τ)`; edges: `5f/τ²`, `f/τ`,
`f₁ - f₀`; vertices `1`. -/
def chFaceVolR (J : Face) : ℝ :=
  let f : ℝ := if J 0 = 0 then fLo else fHi
  if J 0 = 1 then
    (if J 1 = 1 then (if J 2 = 1 then 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) else (fHi ^ 2 - fLo ^ 2) / (2 * tauSD))
     else (if J 2 = 1 then 5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2) else fHi - fLo))
  else (if J 1 = 1 then f / tauSD else 1) * (if J 2 = 1 then 5 * f / tauSD ^ 2 else 1)

/-- The interior face. -/
def chJint : Face := fun _ => 1

end GwPaper.Cr

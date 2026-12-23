-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Spike lifts (r52 SPIKE.md sect. 1-2): shared definitions (part Spk, FROZEN)

Source: `SPIKE.md` sect. 1 (setting, Lemma 0) and sect. 2.1-2.2 (Theorem 1,
Corollary 2, several lifts). Builds on `GwExponent.Algebra.Defs` (`eθ`, `FrameBound`) and
`GwExponent.Streaming.Defs` (`sgn`, `nullLaw`, `expect`, `chirpMean`, `CIdx`).
Definitions only (no `sorry`); every analytic input stays an explicit hypothesis of the theorems.

## Conventions (read this before using the file)

* **Samples and letters.** `L` is the finite type of complex samples (for the chirp `L = Fin (m³)`). The real
  letters (sign bits) are `L × Fin 2`; for the chirp `L × Fin 2 = CIdx m` (definitionally).
  A real mean family is `μ : Θ → L × Fin 2 → ℝ`; its complex mean vector is
  `cmean μ θ l = μ_θ(l,0) + i μ_θ(l,1)` (for the chirp: `(h/√n) e^{iφ_θ(l)}`).
  A sign vector `x : L × Fin 2 → Bool` gives the complex sample `csample x l = sgn x(l,0) + i sgn x(l,1)`
  (`z_l = X_{l,1} + i X_{l,2}` of SPIKE.md sect. 1).
* **Complex vectors and matrices.** `cnsq x = ∑ₐ |xₐ|²` (squared Euclidean norm), `cfrob X = ∑ₐ∑_b |X_ab|²`
  (squared Frobenius norm). `specNorm X` is the spectral norm (ℓ² → ℓ² operator norm) of a rectangular complex
  matrix: Mathlib's `Matrix.instL2OpNormedAddCommGroup` (scoped instance of `Matrix.Norms.L2Operator`),
  wrapped in a definition so that no scoped instance is needed downstream. Package `SpkOpNorm` gives the
  elementary interface (`cnsq (X x) ≤ ‖X‖² cnsq x`, `specNorm_le_of`, `‖Xᴴ‖ = ‖X‖`), `SpkAttain` the maximiser.
* **Lift.** A lift is `A : L → Matrix r c ℂ` (rows `r`, columns `c`, any finite types: `d₁ = |r|`, `d₂ = |c|`);
  `liftM A w = ∑_l w_l A_l`.
  `sigmaSq A = max(‖∑ A Aᴴ‖, ‖∑ Aᴴ A‖)` (the matrix-Khintchine parameter `σ²`), `hsSq A = ∑_l ‖A_l‖_F²`,
  `deff A = hsSq A / sigmaSq A` (`= 0` if all `A_l = 0`, by Lean's division).
  `RowColBound A s`: `∑_l |A_lᴴ x|² ≤ s |x|²` and `∑_l |A_l y|² ≤ s |y|²` for all `x, y`
  (`∑ A Aᴴ ≤ s I` and `∑ Aᴴ A ≤ s I` as quadratic forms). `sigmaSq A` satisfies it (package `SpkCat`), and the
  generic theorems take any such `s`; this is what makes the block-diagonal statement cheap.
* **Hermitian dilation and real letters.** `dil X = [[0, X], [Xᴴ, 0]]` on `r ⊕ c`.
  `phq 0 = 1`, `phq 1 = i`; `rlet A (l, q) = dil (phq q • A_l)` (the `R_{l,1}, R_{l,2}` of SPIKE.md Thm 1 step 2),
  so that `dil (liftM A (cmean μ θ)) = ∑_k μ_θ(k) rlet A k` with real `μ_θ(k)`.
  `wprod R w = R_{w 0} R_{w 1} ⋯ R_{w (j-1)}` (the `D_I` of step 3, unnormalised).
* **Concatenations.** `rowCat A = [A_1 ⋯ A_n]` (`r × (L × c)`), `colCat A` the vertical stack (`(L × r) × c`):
  `rowCat A (rowCat A)ᴴ = ∑ A Aᴴ`, `(colCat A)ᴴ colCat A = ∑ Aᴴ A`.
* **Several lifts.** `blockLift A` for a family `A : P → L → Matrix r c ℂ`: the block-diagonal lift whose
  block `k` is `A_k / σ(A_k)` (each block normalised separately, SPIKE.md sect. 1 and Cor. 2).
  Lifts of different sizes are padded with zero rows/columns to a common `r, c` (this changes neither `σ`,
  nor `hsSq`, nor spectral norms), so a common size is no loss of generality.
* **Gram matrix.** `gram u k k' = Re ⟨u_k, u_k'⟩` (used for the fourth-moment bound of Lemma 0 (b)).
* **Label fractions.** `labelFrac p = E_θ 1[p θ]` (uniform over the finite label type).
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

section SpkDefs

variable {L : Type*} [Fintype L]
variable {Θ : Type*} [Fintype Θ]

/-- Squared Euclidean norm of a complex vector. -/
noncomputable def cnsq {n : Type*} [Fintype n] (x : n → ℂ) : ℝ := ∑ a, ‖x a‖ ^ 2

/-- Squared Frobenius norm of a complex matrix. -/
noncomputable def cfrob {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  ∑ a, ∑ b, ‖X a b‖ ^ 2

/-- Spectral norm (ℓ² operator norm) of a rectangular complex matrix (Mathlib's L2 operator norm). -/
noncomputable def specNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) : ℝ :=
  @Norm.norm (Matrix m n ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm X

/-- The linear lift `M(w) = ∑_l w_l A_l`. -/
noncomputable def liftM {r c : Type*} (A : L → Matrix r c ℂ) (w : L → ℂ) : Matrix r c ℂ :=
  ∑ l, w l • A l

/-- Noise scale `σ² = max(‖∑ A Aᴴ‖, ‖∑ Aᴴ A‖)`. -/
noncomputable def sigmaSq {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (A : L → Matrix r c ℂ) : ℝ :=
  max (specNorm (∑ l, A l * (A l)ᴴ)) (specNorm (∑ l, (A l)ᴴ * A l))

/-- `‖M‖_HS² = ∑_l ‖A_l‖_F²`. -/
noncomputable def hsSq {r c : Type*} [Fintype r] [Fintype c] (A : L → Matrix r c ℂ) : ℝ :=
  ∑ l, cfrob (A l)

/-- Effective dimension `d_eff = ‖M‖_HS² / σ²`. -/
noncomputable def deff {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (A : L → Matrix r c ℂ) : ℝ :=
  hsSq A / sigmaSq A

/-- Quadratic-form bounds `∑ A Aᴴ ≤ s I` and `∑ Aᴴ A ≤ s I`. -/
def RowColBound {r c : Type*} [Fintype r] [Fintype c] (A : L → Matrix r c ℂ) (s : ℝ) : Prop :=
  (∀ x : r → ℂ, ∑ l, cnsq ((A l)ᴴ *ᵥ x) ≤ s * cnsq x) ∧
    (∀ y : c → ℂ, ∑ l, cnsq (A l *ᵥ y) ≤ s * cnsq y)

/-- Complex mean vector `μ_θ(l,0) + i μ_θ(l,1)`. -/
noncomputable def cmean (μ : Θ → L × Fin 2 → ℝ) (θ : Θ) (l : L) : ℂ :=
  (μ θ (l, 0) : ℂ) + (μ θ (l, 1) : ℂ) * Complex.I

/-- Complex sample `z_l = sgn x(l,0) + i sgn x(l,1)` built from the sign bits. -/
noncomputable def csample (x : L × Fin 2 → Bool) (l : L) : ℂ :=
  (sgn (x (l, 0)) : ℂ) + (sgn (x (l, 1)) : ℂ) * Complex.I

/-- Phase of the real letter `q`: `1` for the real part, `i` for the imaginary part. -/
noncomputable def phq (q : Fin 2) : ℂ := if q = 0 then 1 else Complex.I

/-- Hermitian dilation `[[0, X], [Xᴴ, 0]]`. -/
noncomputable def dil {r c : Type*} (X : Matrix r c ℂ) : Matrix (r ⊕ c) (r ⊕ c) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

/-- Real-letter matrices `R_{(l,q)} = dil (phq q • A_l)`. -/
noncomputable def rlet {r c : Type*} (A : L → Matrix r c ℂ) (k : L × Fin 2) :
    Matrix (r ⊕ c) (r ⊕ c) ℂ :=
  dil (phq k.2 • A k.1)

/-- Word product `R_{w 0} R_{w 1} ⋯ R_{w (j-1)}`. -/
noncomputable def wprod {κ n : Type*} [Fintype n] [DecidableEq n] (R : κ → Matrix n n ℂ) {j : ℕ}
    (w : Fin j → κ) : Matrix n n ℂ :=
  (List.ofFn (fun t => R (w t))).prod

/-- Horizontal concatenation `[A_1 ⋯ A_n]`. -/
def rowCat {r c : Type*} (A : L → Matrix r c ℂ) : Matrix r (L × c) ℂ := fun a lb => A lb.1 a lb.2

/-- Vertical concatenation of the `A_l`. -/
def colCat {r c : Type*} (A : L → Matrix r c ℂ) : Matrix (L × r) c ℂ := fun la b => A la.1 la.2 b

/-- Block-diagonal lift of a family, block `k` normalised to `A_k / σ(A_k)`. -/
noncomputable def blockLift {P r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    [DecidableEq P] (A : P → L → Matrix r c ℂ) (l : L) : Matrix (r × P) (c × P) ℂ :=
  Matrix.blockDiagonal (fun k => ((Real.sqrt (sigmaSq (A k)))⁻¹ : ℂ) • A k l)

/-- Real Gram matrix `g(k, k') = Re ⟨u_k, u_k'⟩` of a family of complex vectors. -/
noncomputable def gram {κ n : Type*} [Fintype n] (u : κ → n → ℂ) (k k' : κ) : ℝ :=
  (star (u k) ⬝ᵥ u k').re

/-- Fraction of labels with property `p`. -/
noncomputable def labelFrac (p : Θ → Prop) [DecidablePred p] : ℝ :=
  eθ (fun θ => if p θ then (1 : ℝ) else 0)

end SpkDefs

end GwExponent.Algebra

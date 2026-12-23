-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Response-form statements for general circuits: shared definitions (package `RspDefs`)

Source: `RESPFORM.md` sect. 2.1 (Prop P) and 2.3 (Thm E).
All definitions are complete (no sorry).

* `RspOrtho e`: `e : Fin r → ι → ℝ` is an orthonormal family in `ℝ^ι` (dot product `∑ᵢ`).
* `rspProj e y = ∑ₐ ⟨eₐ, y⟩ eₐ`: the orthogonal projection `P_V y` onto `V = span(e)` (for orthonormal `e`).
* `rspFormSq e y = ∑ₐ ⟨eₐ, y⟩²` (`= ‖P_V y‖²` for orthonormal `e`, see `RspProjNorm`).
* `RspFormPiece e f`: the multilinear extension of `f` depends on `y` only through `P_V y`:
  `mlExt f y = mlExt f (P_V y)` for every REAL `y`. This is the correct reading of "f is a multilinear polynomial
  in the linear forms ⟨eₐ, x⟩" (an identity of polynomials, not of cube functions; see the report:
  the cube-only reading is false, e.g. `f = (a·x)²` on the cube).
* `rspSecond f = E₀ f²`, `rspRatio μ f θ = shift / sd₀` with the convention `0` when `Var₀ f = 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Orthonormal family of `r` vectors in `ℝ^ι`. -/
def RspOrtho {r : ℕ} (e : Fin r → ι → ℝ) : Prop :=
  ∀ a b : Fin r, ∑ i, e a i * e b i = if a = b then 1 else 0

/-- Projection `∑ₐ ⟨eₐ, y⟩ eₐ`. -/
def rspProj {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i => ∑ a, (∑ k, e a k * y k) * e a i

/-- `∑ₐ ⟨eₐ, y⟩²`. -/
def rspFormSq {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ a, (∑ k, e a k * y k) ^ 2

/-- `f` is a multilinear polynomial in the forms `⟨eₐ, ·⟩` (as a polynomial identity on `ℝ^ι`). -/
def RspFormPiece {r : ℕ} (e : Fin r → ι → ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ y : ι → ℝ, mlExt f y = mlExt f (rspProj e y)

/-- Null second moment `E₀ f²`. -/
noncomputable def rspSecond (f : (ι → Bool) → ℝ) : ℝ := mlExt (fun x => f x ^ 2) 0

/-- Normalised response `ρ = shift / sd₀`, `0` if `Var₀ f = 0`. -/
noncomputable def rspRatio (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) : ℝ :=
  if nullVar f = 0 then 0 else shift μ f θ / Real.sqrt (nullVar f)

end GwExponent.Algebra

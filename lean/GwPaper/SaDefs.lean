-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sa: helper definitions for the model facts (fully defined, no sorry)


* `saZ1 w = w 0 + i w 1`, `saZ2 w = w 2 + i w 3`: the two complex detector samples of a real
  4-vector `w` (coordinates `(Re₁, Im₁, Re₂, Im₂)`).
* `saDft N u k = ∑_{j<N} e^{-2πi k j / N} u_j`: the `N`-point DFT coefficient.
* `saPhC S xy j`: the part of the template phase `phase θ j` that does not depend on the grid
  index `θ.2` (the 20 Hz offset and the spin-down terms of slice `xy`):
  `phase ((xy, k)) j = 2π k j / nInst + saPhC S xy j` (exact, since `nInst = 1480 · Tobs`; `SaPhase`).
-/

noncomputable section

open Complex

namespace GwPaper.Sg

/-- Complex sample of detector 1 of the real 4-vector `w`. -/
def saZ1 (w : Fin 4 → ℝ) : ℂ := (w 0 : ℂ) + (w 1 : ℂ) * I

/-- Complex sample of detector 2 of the real 4-vector `w`. -/
def saZ2 (w : Fin 4 → ℝ) : ℂ := (w 2 : ℂ) + (w 3 : ℂ) * I

/-- `N`-point DFT coefficient `∑_{j<N} e^{-2πi k j/N} u_j`. -/
def saDft (N : ℕ) (u : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin N, Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ))) * u j

/-- Grid-independent part of the template phase in slice `xy` at instant `j`. -/
def saPhC (S : ℕ) (xy : Fin S × Fin S) (j : ℕ) : ℝ :=
  let t : ℝ := (j : ℝ) / rate
  2 * Real.pi * (20 * t + fdot S xy.1 * t ^ 2 / 2 + fddot S xy.2 * t ^ 3 / 6)

end GwPaper.Sg

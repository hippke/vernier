-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# Cm: shared definitions of the Cr repair (outside-core integrals of Cd) (no sorry)


## Target
`∫_{cdOut} ‖cdG‖^{20} ≤ 20` and `∫_{cdOut} ‖cdG‖^{32} ≤ 1` (`CmX.cm_X10`, `cm_X16`; with the proposed `CdDefs` values
`cdX10 = 20`, `cdX16 = 1` these are `cd_out_X10`, `cd_out_X16`). Normalised coordinates `y = (a, b, c)` of `CdDefs`.

## Decomposition (all integrands `cmF n y = ‖cdG y‖₊^n`, lintegrals)
* `cdOut ⊆ cmNear ∪ cmFar` with `cmNear = {cdRc² < cdV ≤ 6}`, `cmFar = {cdV > 6}` (`CmSplit`).
* Near region: six cube-face cones `cmCone i s = {s·y_i > 0, |y_j| ≤ s·y_i}`, parametrised by
  `cmFaceMap i s (t, v₁, v₂) = t · (face point)` with Jacobian `t²` (`CmPolar`); on a cone cell `cdG` is bounded by
  `min(√P16, Lemma S)`: along rays `cjP16 (t u) = Σ_j (-1)^j t^{2j} cjDmom(2j)(u)/(2j)!` (`CmP16Ray`, `CmRayBound`),
  box-uniform Lemma S on the bounding box (`CmBoxLb`). Kernel checker `CmChkNear`, leaves `CmNearFace0..5`.
* Far region: symmetry to the quarter `cmQ = {b ≥ 0, c ≥ 0}` (factor 4, `CmQuarter`); inside the domain
  `[-336, 336] × [0, 112] × [0, 32]` (eight slabs `c ∈ [4k, 4k+4]`) a kernel box tree with box-uniform Lemma-S bounds
  (`CmBoxPiece`, `CmBoxLb`, `CmBoxInt`, `CmChkFar`, leaves `CmFarSlab0..7`); outside it three analytic tails
  (`CmTailC`: `c > 32`, Parseval + cubic decay `‖G‖³ c ≤ 6`; `CmTailB`: `b > 112`, Parseval + second-derivative bound;
  `CmTailA`: `|a| > 336`, first-derivative bound).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Integrand `‖cdG y‖^n` (in `ℝ≥0∞`). -/
def cmF (n : ℕ) (y : Θ) : ℝ≥0∞ := (‖cdG y‖₊ : ℝ≥0∞) ^ n

/-- Closed box `[lo, hi]` (coordinatewise). -/
def cmBox (lo hi : Θ) : Set Θ := {y | ∀ i, lo i ≤ y i ∧ y i ≤ hi i}

/-- Volume `∏ (hi i - lo i)` of a box. -/
def cmBoxVol (lo hi : Θ) : ℝ := ∏ i, (hi i - lo i)

/-- `U` bounds `‖cdG‖` on the closed box `[lo, hi]`. -/
def CmBoxSup (lo hi : Θ) (U : ℝ) : Prop := ∀ y ∈ cmBox lo hi, ‖cdG y‖ ≤ U

/-- Near/far split level of `cdV`. -/
def cmV1 : ℝ := 6

/-- Near region `cdRc² < cdV ≤ 6`. -/
def cmNear : Set Θ := {y | cdRc ^ 2 < cdV y ∧ cdV y ≤ cmV1}

/-- Far region `cdV > 6`. -/
def cmFar : Set Θ := {y | cmV1 < cdV y}

/-- Quarter `b ≥ 0, c ≥ 0`. -/
def cmQ : Set Θ := {y | 0 ≤ y 1 ∧ 0 ≤ y 2}

/-- Box domain of the far region in the quarter: `|a| ≤ cmAM`, `0 ≤ b ≤ cmBM`, `0 ≤ c ≤ cmCM`. -/
def cmAM : ℝ := 336
def cmBM : ℝ := 112
def cmCM : ℝ := 32

/-- Slab `k` (`k = 0..7`) of the far box domain: `c ∈ [4k, 4k+4]`. -/
def cmSlab (k : ℕ) : Set Θ := cmBox ![-cmAM, 0, 4 * (k : ℝ)] ![cmAM, cmBM, 4 * (k : ℝ) + 4]

/-- Tail `c > 32` of the quarter. -/
def cmTailCSet : Set Θ := {y | 0 ≤ y 1 ∧ cmCM < y 2}

/-- Tail `b > 112`, `0 ≤ c ≤ 32` of the quarter. -/
def cmTailBSet : Set Θ := {y | cmBM < y 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ cmCM}

/-- Tail `|a| > 336`, `0 ≤ b ≤ 112`, `0 ≤ c ≤ 32` of the quarter. -/
def cmTailASet : Set Θ := {y | cmAM < |y 0| ∧ 0 ≤ y 1 ∧ y 1 ≤ cmBM ∧ 0 ≤ y 2 ∧ y 2 ≤ cmCM}

/-! ## Cube-face cones (near region) -/

/-- Sign `±1` of a face. -/
def cmSg (s : Bool) : ℝ := if s then 1 else -1

/-- Cone over the face `y_i = ±1` of the cube: `s·y_i > 0` and `|y_j| ≤ s·y_i` for all `j`. -/
def cmCone (i : Fin 3) (s : Bool) : Set Θ := {y | 0 < cmSg s * y i ∧ ∀ j, |y j| ≤ cmSg s * y i}

/-- The two coordinates other than `i`, in increasing order. -/
def cmOth (i : Fin 3) (j : Fin 2) : Fin 3 := Fin.succAbove i j

/-- Parametrisation of the cone `cmCone i s` by `w = (t, v₁, v₂)`: `y_i = s t`, `y_{oth j} = t v_j`. -/
def cmFaceMap (i : Fin 3) (s : Bool) (w : Θ) : Θ :=
  fun k => if k = i then cmSg s * w 0 else
    w 0 * (if k = cmOth i 0 then w 1 else w 2)

/-- Parameter domain `t > 0`, `|v₁|, |v₂| ≤ 1`. -/
def cmFaceDom : Set Θ := {w | 0 < w 0 ∧ |w 1| ≤ 1 ∧ |w 2| ≤ 1}

/-- Cone cell over the face rectangle `[lo₁, hi₁] × [lo₂, hi₂]` (`v`-coordinates) and radial range `[t₀, t₁]`. -/
def cmCell (i : Fin 3) (s : Bool) (t0 t1 : ℝ) (lo hi : Fin 2 → ℝ) : Set Θ :=
  cmFaceMap i s '' {w | t0 ≤ w 0 ∧ w 0 ≤ t1 ∧ lo 0 ≤ w 1 ∧ w 1 ≤ hi 0 ∧ lo 1 ≤ w 2 ∧ w 2 ≤ hi 1}

/-! ## Box-uniform pieces of Lemma S (far region and bounding boxes of near cells) -/

/-- Minimum over the box `[lo, hi]` of the linear form `y ↦ Σ p_i y_i` (attained at the corner chosen by the signs). -/
def cmLmin (lo hi p : Θ) : ℝ := ∑ i, p i * (if 0 ≤ p i then lo i else hi i)

/-- Maximum over the box of `y ↦ Σ p_i y_i`. -/
def cmLmax (lo hi p : Θ) : ℝ := ∑ i, p i * (if 0 ≤ p i then hi i else lo i)

/-- Coefficients of `y ↦ φ_y'(v) = y₀ + 2 v y₁ + 3 v² y₂`. -/
def cmDC (v : ℝ) : Θ := ![1, 2 * v, 3 * v ^ 2]

/-- Coefficients of `y ↦ φ_y''(v) = 2 y₁ + 6 v y₂`. -/
def cmDDC (v : ℝ) : Θ := ![0, 2, 6 * v]

/-- Coefficients of `y ↦ φ_y(x₂) - φ_y(x₁)`. -/
def cmIC (x1 x2 : ℝ) : Θ := ![x2 - x1, x2 ^ 2 - x1 ^ 2, x2 ^ 3 - x1 ^ 3]

/-- Box-uniform version of `CjPieceOK`: explicit conditions at the box corners and the piece ends
(`φ''` is linear in `v`, `φ'` is monotone on a piece where `φ''` has a sign, and every condition is linear in `y`). -/
def CmBoxPiece (lo hi : Θ) (α β ℓ : ℝ) : Prop :=
  α ≤ β ∧ 0 ≤ ℓ ∧
  (β - α ≤ ℓ ∨
   -- `φ' > 0`, `φ'' ≥ 0`, sublevel from `α`
   (0 < cmLmin lo hi (cmDC α) ∧ 0 ≤ cmLmin lo hi (cmDDC α) ∧ 0 ≤ cmLmin lo hi (cmDDC β) ∧
      2 ≤ cmLmin lo hi (cmIC α (α + ℓ))) ∨
   -- `φ' < 0`, `φ'' ≤ 0`, sublevel from `α`
   (cmLmax lo hi (cmDC α) < 0 ∧ cmLmax lo hi (cmDDC α) ≤ 0 ∧ cmLmax lo hi (cmDDC β) ≤ 0 ∧
      2 ≤ -cmLmax lo hi (cmIC α (α + ℓ))) ∨
   -- `φ' > 0`, `φ'' ≤ 0`, sublevel from `β`
   (0 < cmLmin lo hi (cmDC β) ∧ cmLmax lo hi (cmDDC α) ≤ 0 ∧ cmLmax lo hi (cmDDC β) ≤ 0 ∧
      2 ≤ cmLmin lo hi (cmIC (β - ℓ) β)) ∨
   -- `φ' < 0`, `φ'' ≥ 0`, sublevel from `β`
   (cmLmax lo hi (cmDC β) < 0 ∧ 0 ≤ cmLmin lo hi (cmDDC α) ∧ 0 ≤ cmLmin lo hi (cmDDC β) ∧
      2 ≤ -cmLmax lo hi (cmIC (β - ℓ) β)) ∨
   -- root piece `|φ''| ≥ λ`, `λ ℓ² ≥ 16`
   (∃ lam : ℝ, 0 < lam ∧ 16 ≤ lam * ℓ ^ 2 ∧
      ((lam ≤ cmLmin lo hi (cmDDC α) ∧ lam ≤ cmLmin lo hi (cmDDC β)) ∨
       (cmLmax lo hi (cmDDC α) ≤ -lam ∧ cmLmax lo hi (cmDDC β) ≤ -lam))))

/-- Upper bound of `cjP16` on a ray through `u`, radius `t ∈ [t₀, t₁]` (`0 ≤ t₀`), from enclosures
`ql j ≤ cjDmom (2j) u ≤ qh j` of the even moments: even `j` use `t₁^{2j} qh j`, odd `j` use `-t₀^{2j} ql j`. -/
def cmRayP (t0 t1 : ℝ) (ql qh : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9, (if j % 2 = 0 then t1 ^ (2 * j) * qh j else -(t0 ^ (2 * j) * ql j)) /
    ((2 * j).factorial : ℝ)

end GwPaper.Cr

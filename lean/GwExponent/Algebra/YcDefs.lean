-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Yc: shared definitions (extension estimate for `k = 3, 4, 5`, nonzero net sign)

Designer: Yc (r54_arch, 2026-12-23). Target: `yc_ext_nonbalanced` in `YcMain.lean` (frozen by the Ye architect).
Source: `EXTENSION.md` sect. B2, with the architect's replacement of the Fourier
cut-off / interpolation route by `L²`/`L⁴` density bounds and Hölder (the design report sect. 1, item 2). All definitions are complete (no `sorry`).

* Scales: `ycNT T = ⌈log₂ T⌉`, `ycEta T = 2^{-20 n_T} ≤ T^{-20}`, translation range `ycJ T`.
* Classes: `ycClass a b m R δ J = ⋃_{|j| ≤ J} yePiece a b m R (jR) δ` (NOT disjointified: the density bounds
  only need the union bound, and the decomposition of `f` uses the partition of unity `ycW` below).
  Index set `ycIdx k T` of `(a, b, m, r, n)` (distinct `a, b, m`, `-20 n_T ≤ r ≤ n_T + 1`, `-20 n_T ≤ n ≤ -1`),
  class `ycQ k T c` with `R = 2^r`, `δ = 2^n`.
* Discarded set `ycDisc k T = [-T,T]ᵏ \ ⋃ classes`, contained in the strip set `ycStrip k T (2 T η_T)`
  (two coordinates closer than `2 T η_T`).
* Partition of unity: `ycCnt s Q x = #{c ∈ s : x ∈ Q c}`, `ycW s Q c x = 1_{Q c}(x) / ycCnt s Q x`.
* Output boxes (`X = y₁/R`, `Y = y₂/R²`, `s = yeNet ε`): single pieces `ycBox1 ε R j : |X - s j| ≤ 15`, pair sums
  `ycBox2 ε R j l : |X - s(j+l)| ≤ 30 ∧ |Y - X²/(4s) - s(j-l)²/4| ≤ 15|j-l| + 270` (constants for `k ≤ 5`:
  `3k ≤ 15`, `6k ≤ 30`, `9k + 9k² ≤ 270`).
* Densities: `ycD k R δ` (Yb's density constant: `1000/R` for `k = 5`, `36 R^{k-6}/δ` for `k = 3, 4`), `ycV k R δ`
  (Yb's volume bound `2·4^{k-3} R^k δ^{k-2}`), overlap counts `ycN1 = 61`, `ycN2 = 1100000`, class constant
  `ycKcls = 10⁶ ycN2`, class-count constant `ycCN = 5·10¹⁰`, Hölder weight `ycTheta k = 2 - k/3`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `n_T = ⌈log₂ T⌉` (so `T ≤ 2^{n_T}`). -/
noncomputable def ycNT (T : ℝ) : ℕ := ⌈Real.logb 2 T⌉₊

/-- The cut-off scale `η_T = 2^{-20 n_T}` (`≤ T^{-20}`). -/
noncomputable def ycEta (T : ℝ) : ℝ := (2 : ℝ) ^ (-(20 * (ycNT T : ℤ)))

/-- The range `|j| ≤ J_T` of translation indices `c = jR` (`|x_a| ≤ T`, `R ≥ η_T`). -/
noncomputable def ycJ (T : ℝ) : ℕ := ⌈T⌉₊ * 2 ^ (20 * ycNT T) + 1

/-- A class: the union over translations `c = jR`, `|j| ≤ J`, of the pieces `yePiece a b m R (jR) δ`. -/
def ycClass {k : ℕ} (a b m : Fin k) (R δ : ℝ) (J : ℕ) : Set (Fin k → ℝ) :=
  ⋃ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), yePiece a b m R ((j : ℝ) * R) δ

/-- Class labels `(a, b, m, r, n)`: `R = 2^r`, `δ = 2^n`. -/
abbrev YcIdx (k : ℕ) := Fin k × Fin k × Fin k × ℤ × ℤ

/-- The finite set of class labels used at time scale `T`. -/
noncomputable def ycIdx (k : ℕ) (T : ℝ) : Finset (YcIdx k) :=
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ
      Finset.Icc (-(20 * (ycNT T : ℤ))) ((ycNT T : ℤ) + 1) ×ˢ Finset.Icc (-(20 * (ycNT T : ℤ))) (-1)).filter
    (fun c => c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2.1 ∧ c.2.1 ≠ c.2.2.1)

/-- The class with label `c = (a, b, m, r, n)`: `R = 2^r`, `δ = 2^n`, translations `|j| ≤ J_T`. -/
noncomputable def ycQ (k : ℕ) (T : ℝ) (c : YcIdx k) : Set (Fin k → ℝ) :=
  ycClass c.1 c.2.1 c.2.2.1 ((2 : ℝ) ^ c.2.2.2.1) ((2 : ℝ) ^ c.2.2.2.2) (ycJ T)

/-- Points of the cube with two coordinates closer than `w`. -/
def ycStrip (k : ℕ) (T w : ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ yeCube k T ∧ ∃ i j : Fin k, i ≠ j ∧ |x i - x j| < w}

/-- The discarded part of the cube: points in no class. -/
noncomputable def ycDisc (k : ℕ) (T : ℝ) : Set (Fin k → ℝ) :=
  yeCube k T \ ⋃ c ∈ ycIdx k T, ycQ k T c

/-- The number of sets `Q c`, `c ∈ s`, containing `x` (as a real number). -/
noncomputable def ycCnt {ι α : Type*} (s : Finset ι) (Q : ι → Set α) (x : α) : ℝ :=
  ∑ c ∈ s, (Q c).indicator (fun _ => (1 : ℝ)) x

/-- The partition-of-unity weight `1_{Q c}(x) / #{c' ∈ s : x ∈ Q c'}` (value `0` off `⋃ Q`). -/
noncomputable def ycW {ι α : Type*} (s : Finset ι) (Q : ι → Set α) (c : ι) (x : α) : ℝ :=
  (Q c).indicator (fun _ => (1 : ℝ)) x / ycCnt s Q x

/-- The output box of the single piece with translation `jR`: `|y₁/R - s j| ≤ 15`. -/
noncomputable def ycBox1 {k : ℕ} (ε : Fin k → Bool) (R : ℝ) (j : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {y | |y.1 / R - (yeNet ε : ℝ) * j| ≤ 15}

/-- The output box of the sum of the pieces `j` and `l` (EXTENSION.md B2, pair sums). -/
noncomputable def ycBox2 {k : ℕ} (ε : Fin k → Bool) (R : ℝ) (j l : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {y | |y.1 / R - (yeNet ε : ℝ) * ((j : ℝ) + l)| ≤ 30 ∧
    |y.2.1 / R ^ 2 - (y.1 / R) ^ 2 / (4 * (yeNet ε : ℝ)) - (yeNet ε : ℝ) * ((j : ℝ) - l) ^ 2 / 4| ≤
      15 * |(j : ℝ) - l| + 270}

/-- Yb's density constant of a piece: `1000/R` (`k = 5`) or `36 R^{k-6}/δ` (`k = 3, 4`). -/
noncomputable def ycD (k : ℕ) (R δ : ℝ) : ℝ :=
  if k = 5 then 1000 / R else 36 * R ^ ((k : ℝ) - 6) / δ

/-- Yb's volume bound of a piece: `2 · 4^{k-3} R^k δ^{k-2}`. -/
noncomputable def ycV (k : ℕ) (R δ : ℝ) : ℝ := 2 * 4 ^ (k - 3) * R ^ k * δ ^ (k - 2)

/-- Overlap count of single-piece boxes. -/
noncomputable def ycN1 : ℝ := 61

/-- Overlap count of pair-sum boxes (`121 · 8882 = 1074722 ≤ ycN2`). -/
noncomputable def ycN2 : ℝ := 1100000

/-- The scale-free constant of one class (`q`-th power of the `Lq` bound). -/
noncomputable def ycKcls : ℝ := 10 ^ 6 * ycN2

/-- The class-count constant: `(#classes + 1)^{6/k} ≤ ycCN (1 + log T)⁴`. -/
noncomputable def ycCN : ℝ := 5 * 10 ^ 10

/-- The Hölder weight `θ = 2 - k/3` between `L²` and `L⁴` (`1/q = (1-θ)/2 + θ/4` at `q = 12/k`). -/
noncomputable def ycTheta (k : ℕ) : ℝ := 2 - (k : ℝ) / 3

end GwExponent.Algebra

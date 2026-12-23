-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.Defs

/-!
# Part C (box count `ChirpBoxCount8`): shared definitions

Source: the design report (route, constants, tests) and
`ORDERED.md` sect. 1.

## Route (discrete outside, continuous only for one triple)

`ChirpBoxCount8 C` asks: for `n = m³`, grid times `t_l = (l + 1/2)/n - 1/2`, every sign pattern `e`
and every torus box of sides `(1/m, 1/m², 1/n)`, at most `C n⁶` 8-tuples have
`∑ e_k (t, t², t³)(l_k)/16` in the box.

1. `Box8Torus`: the torus box is a union of at most 8 real boxes (`|∑ e t^j/16| ≤ 1/4`); we pass to
   `ℕ`-valued tuples (`grid8`) and the unscaled moment vector `mom8` with real boxes of widths
   `wch m = 16/(m, m², m³)`.
2. `Box8Sort`: by permuting positions (and the sign pattern with them) it suffices to count sorted
   tuples (`Sorted8`), at the cost of `8! = 40320`.
3. `Box8Degen`, `Box8Cover`, `Box8Decomp`: a sorted tuple is degenerate (all values in `{l₀, l₇}`,
   at most `256 n²` tuples) or of a type `(p, i, j)`: diameter `l₇ - l₀ ∈ [2^i, 2^{i+1})`, pivot `p`
   maximizing `pdist l k = min(l_k - l₀, l₇ - l_k)`, `pdist l p ∈ [2^j, 2^{j+1})` (`typ8`).
4. `Box8Gaps`, `Box8GapSet`, `Box8Others`, `Box8Proj`: the five other entries `l ∘ oth p` form a
   sorted 5-tuple whose four gaps are `< 2^{i+1}` with at most one gap `≥ 2^{j+1}`; there are at most
   `4 n 2^{i+1} 8^{j+1}` of them.
5. `Box8Triple` (continuous core): for fixed others, the triple `(t_{l₀}, t_{l₇}, t_{l_p})` is a
   `1/n`-separated point set in the ordered region where `G3 ε` (signed power sums) is injective with
   `|det DG3| ≥ 3ρ²η/8`; half-cubes of side `h/2` around the points are disjoint, map into the box
   enlarged by `3(d+1)h/4`, and Mathlib's change of variables gives
   `card ≤ tripleBound h ρ η w = 8/h³ · ∏_d (w_d + 3(d+1)h/2) · 8/(3ρ²η)`.
6. `Box8Type`, `Box8Geom`, `Box8SortedBound`, `Box8Main`: summing the dyadic pieces,
   `scnt8 ≤ 67436800 n⁶`, hence `ChirpBoxCount8 Cbox8` with `Cbox8 = 8 · 40320 · 67436800`.

## Conventions

* Tuples are `Fin 8 → ℕ` with entries `< n` (`grid8 n`); the time of index `l` is `tq n l`.
* `mom8 n e l d = ∑_k esgn(e k) · tq n (l k)^(d+1)` (no factor `1/16`; it is put into the widths).
* `inBox c w y` : `c d ≤ y d < c d + w d` for all three coordinates (an `abbrev`, so `filter` finds
  the decidability instance).
* Triples: `x : Fin 3 → ℝ` with `x 0 = t_{l₀}` (left extreme), `x 1 = t_{l₇}` (right extreme),
  `x 2 = t_{l_p}` (pivot); `ordReg ρ η x` : `x0 + η ≤ x2`, `x2 + η ≤ x1`, `x0 + ρ ≤ x1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Grid, times, moments, boxes -/

/-- Time of the grid index `l` for `n` samples: `(l + 1/2)/n - 1/2`. -/
noncomputable def tq (n : ℕ) (l : ℕ) : ℝ := ((l : ℝ) + 1 / 2) / (n : ℝ) - 1 / 2

/-- All 8-tuples of grid indices `< n`. -/
def grid8 (n : ℕ) : Finset (Fin 8 → ℕ) := Fintype.piFinset fun _ => range n

/-- All 5-tuples of grid indices `< n`. -/
def grid5 (n : ℕ) : Finset (Fin 5 → ℕ) := Fintype.piFinset fun _ => range n

/-- Unscaled signed moment vector `∑_k e_k t_{l_k}^{d+1}`, `d = 0, 1, 2`. -/
noncomputable def mom8 (n : ℕ) (e : Fin 8 → Bool) (l : Fin 8 → ℕ) : Fin 3 → ℝ :=
  fun d => ∑ k, esgn (e k) * tq n (l k) ^ ((d : ℕ) + 1)

/-- Membership in the real box `∏_d [c_d, c_d + w_d)`. -/
abbrev inBox (c w y : Fin 3 → ℝ) : Prop := ∀ d, c d ≤ y d ∧ y d < c d + w d

/-- Chirp box widths in unscaled units: `16/(m, m², m³)`. -/
noncomputable def wch (m : ℕ) : Fin 3 → ℝ := fun d => 16 / (m : ℝ) ^ ((d : ℕ) + 1)

/-- Number of 8-tuples in a real box. -/
noncomputable def cnt8 (n : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) : ℕ :=
  ((grid8 n).filter fun l => inBox c w (mom8 n e l)).card

/-- Sorted (non-decreasing) 8-tuple, stated with consecutive entries (decidable). -/
abbrev Sorted8 (l : Fin 8 → ℕ) : Prop := ∀ k : Fin 7, l k.castSucc ≤ l k.succ

/-- Sorted 5-tuple. -/
abbrev Sorted5 (x : Fin 5 → ℕ) : Prop := ∀ s : Fin 4, x s.castSucc ≤ x s.succ

/-- Number of sorted 8-tuples in a real box. -/
noncomputable def scnt8 (n : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) : ℕ :=
  ((grid8 n).filter fun l => Sorted8 l ∧ inBox c w (mom8 n e l)).card

/-! ### Degenerate tuples, pivot, types -/

/-- Degenerate tuple: every entry equals the first or the last entry. -/
abbrev Degen8 (l : Fin 8 → ℕ) : Prop := ∀ k, l k = l 0 ∨ l k = l 7

/-- Distance of entry `k` to the nearer extreme (for a sorted tuple): `min(l_k - l₀, l₇ - l_k)`. -/
def pdist (l : Fin 8 → ℕ) (k : Fin 8) : ℕ := min (l k - l 0) (l 7 - l k)

/-- Type `(p, i, j)`: diameter in `[2^i, 2^{i+1})`, pivot `p` of maximal `pdist`,
`pdist l p ∈ [2^j, 2^{j+1})`. -/
abbrev Typ8 (p : Fin 8) (i j : ℕ) (l : Fin 8 → ℕ) : Prop :=
  2 ^ i ≤ l 7 - l 0 ∧ l 7 - l 0 < 2 ^ (i + 1) ∧ 2 ^ j ≤ pdist l p ∧ pdist l p < 2 ^ (j + 1) ∧
    ∀ k, pdist l k ≤ pdist l p

/-- Sorted tuples in the box of type `(p, i, j)`. -/
noncomputable def tset8 (n : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) (p : Fin 8) (i j : ℕ) :
    Finset (Fin 8 → ℕ) :=
  (grid8 n).filter fun l => Sorted8 l ∧ inBox c w (mom8 n e l) ∧ Typ8 p i j l

/-- Increasing enumeration of `{1, …, 6} \ {p}` (the five "other" positions; meaningful for
`1 ≤ p ≤ 6`). -/
def oth (p : Fin 8) (s : Fin 5) : Fin 8 :=
  if (s : ℕ) + 1 < (p : ℕ) then ⟨(s : ℕ) + 1, by omega⟩ else ⟨(s : ℕ) + 2, by omega⟩

/-- Consecutive gap `x_{s+1} - x_s` of a 5-tuple. -/
def gap5 (x : Fin 5 → ℕ) (s : Fin 4) : ℕ := x s.succ - x s.castSucc

/-- Gap vectors: all gaps `< 2^{i+1}`, at most one gap `≥ 2^{j+1}`. -/
abbrev GapOK (i j : ℕ) (g : Fin 4 → ℕ) : Prop :=
  (∀ s, g s < 2 ^ (i + 1)) ∧ ∀ s t : Fin 4, s ≠ t → g s < 2 ^ (j + 1) ∨ g t < 2 ^ (j + 1)

/-- Admissible "others" 5-tuples for the scales `(i, j)`. -/
def oset5 (n i j : ℕ) : Finset (Fin 5 → ℕ) :=
  (grid5 n).filter fun x => Sorted5 x ∧ GapOK i j (gap5 x)

/-! ### The triple map -/

/-- Signed power sums of a triple: `G3 ε x d = ∑_i ε_i x_i^{d+1}`. -/
noncomputable def G3 (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun d => ∑ i, esgn (ε i) * x i ^ ((d : ℕ) + 1)

/-- Jacobian matrix of `G3 ε` at `x`: entry `(d, i)` is `ε_i (d+1) x_i^d`. -/
noncomputable def G3jac (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun d i => esgn (ε i) * (((d : ℕ) : ℝ) + 1) * x i ^ (d : ℕ)

/-- The derivative of `G3 ε` at `x` as a continuous linear map. -/
noncomputable def G3deriv (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (G3jac ε x))

/-- Ordered region for the triple (left extreme `x 0`, right extreme `x 1`, pivot `x 2`). -/
abbrev ordReg (ρ η : ℝ) (x : Fin 3 → ℝ) : Prop := x 0 + η ≤ x 2 ∧ x 2 + η ≤ x 1 ∧ x 0 + ρ ≤ x 1

/-- Half-open cube of side `h/2` centred at `p`. -/
noncomputable def cube3 (h : ℝ) (p : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun k => Set.Ico (p k - h / 4) (p k + h / 4)

/-- The triple-count bound `8/h³ · ∏_d (w_d + 3(d+1)h/2) · 8/(3ρ²η)`. -/
noncomputable def tripleBound (h ρ η : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  8 / h ^ 3 * (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) * (8 / (3 * ρ ^ 2 * η))

/-! ### Constants -/

/-- Triple constant: `tripleBound (1/n) (2^i/n) (2^j/n) (wch m) ≤ Ktri n⁴/(4^i 2^j)`. -/
def Ktri : ℕ := 197568

/-- Type constant: `card (tset8 …) ≤ Kty n⁵ 4^j / 2^i` (`= 64 Ktri`). -/
def Kty : ℕ := 12644352

/-- Sorted-count constant: `scnt8 ≤ Ksort n⁶` (`= 256 + (16/3) Kty`). -/
def Ksort : ℕ := 67436800

/-- Final constant: `8` torus pieces times `8! = 40320` orderings times `Ksort`. -/
def Cbox8 : ℕ := 8 * 40320 * 67436800

/-- Lower corners of the (at most) 8 real boxes covering a torus box (unscaled units):
`16 (z_d + ⌊-1/4 - z_d⌋ + κ_d)`. -/
noncomputable def torusCorner (z : Fin 3 → ℝ) (κ : Fin 3 → Fin 2) : Fin 3 → ℝ :=
  fun d => 16 * (z d + ((Int.floor (-1 / 4 - z d) : ℤ) : ℝ) + ((κ d : ℕ) : ℝ))

end GwExponent.Algebra

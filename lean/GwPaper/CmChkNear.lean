-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmPolar
import GwPaper.CmRayBound
import GwPaper.CmBoxLb
import GwPaper.CmBoxV
import GwPaper.CjMomEval
import GwPaper.CjMomProd
import GwPaper.CmP16Ray
import GwPaper.CjP16

/-!
# CmChkNear: kernel checker for the near region on cone cells (package; the DEF BODY is not frozen)

`cmChkNear i s K t0 t1 lo hi cert S20 S32 = true` certifies for the cone cell
`C = cmCell i s (t0/2^K) (t1/2^K) (lo/2^K) (hi/2^K)`: `∫_{cmNear ∩ C} ‖G‖^20 ≤ S20/2^K`, `‖G‖^32 ≤ S32/2^K`
(`cm_chk_near_sound`, proved below; the body is a real checker).

## Checker (exact `ℚ` arithmetic; integer polynomial arithmetic for the moments)
`cmnWalk` walks `cert` (a preorder list of codes, fuel 200 = maximal tree depth) over parameter cells
`w = (t, v₀, v₁) ∈ [t₀,t₁] × [l₀,h₀] × [l₁,h₁]` (`cmFaceMap i s w = t · u(v)`, `u(v) = cmFaceMap i s (1, v₀, v₁)`):
* `0` skip leaf, contributes `0`; accepted iff `0 ≤ t₀` and either `t₁² · Vmax ≤ cdRc²` (cell inside the core) or
  `t₀² (2 cdV(u(v_mid)) - Vmax) > 6` (cell inside `cmFar`), `Vmax` = largest `cdV` at the four face corners
  (`cdV ∘ u` is convex: maximum at a corner, lower bound by reflection at the centre).
* `1` / `2` / `3`: split `v₀` / `v₁` / `t` at the midpoint; the two sub-certificates follow; the sums add.
* bound leaves (accepted only if `0 < t₀ ≤ t₁`, `-1 ≤ l₀ ≤ h₀ ≤ 1`, `-1 ≤ l₁ ≤ h₁ ≤ 1`): a bound `W ≥ ‖G‖²` on the
  cell; contribution `t₁² (t₁-t₀)(h₀-l₀)(h₁-l₁) · Wr^10` and `… · Wr^16`, `Wr = (⌊max W 0 · 2³²⌋ + 1)/2³²`
  (polar coordinates `cm_polar`, Jacobian `t² ≤ t₁²`):
  * `4` (P leaf): `W = max over the 8 cell corners c of P16(c) + cdV(c - y_c)`, `y_c = t_mid · u(v_mid)`.
    Soundness: `F(y) = P16(y) + cdV(y - y_c) = ¼∬ [T₁₆(Δφ_y) + ½(Δφ_y - Δφ_{y_c})²] ds dt` (`cjDmom 2 = 2 cdV`) is
    convex in `y` because `T₁₆'' = -T₁₄ ≥ -1` (`T₁₄ ≤ cos`); the cell map is affine in each of `t, v₀, v₁`, so
    `F ≤ max_corners F` on the cell (`cmn_corner`), and `‖G‖² ≤ P16 ≤ F` (`cj_normSq_le_P16`). The values
    `P16(t u) = Σ_j (-1)^j t^{2j} D_{2j}(u)/(2j)!` use the exact even moments `D_{2j}(u)` at the four rational face
    corners (`cmnPZ`, `cmnP16`: integer coefficient lists of `(aX + bX² + cX³)^k`, `k ≤ 16`, weights `lcm(1,3,…,49)/(n+1)`;
    bridge `cj_m_eval`). The error of this bound is second order in the cell size.
  * `5 n ℓ₀ b₁ ℓ₁ … b_{n-1} ℓ_{n-1}` (S leaf): Lemma-S pieces on the axis-parallel bounding box of the cell,
    breakpoints `-1 < b₁/2^14 - 1 ≤ … < 1`, lengths `ℓₖ/2^14`; each piece is checked by `cmnPieceB` (the Boolean
    form of `CmBoxPiece`, all seven disjuncts), `W = (Σ ℓ / 2)²` (`cm_box_sup_pieces`).
  * `6 n …` (min leaf): as `5`, with `W = min ((Σ ℓ/2)², P bound)`.
* `cmChkNear` accepts iff the walk succeeds and the two sums are `≤ S20/2^K`, `≤ S32/2^K`.

## Certificates: exact Python mirror and generator
An exact Python mirror reproduces every `cmn*` function in `fractions.Fraction`
(a certificate accepted there is accepted by `decide +kernel`); an adaptive generator
(arguments `i s K T0 T1 L0 H0 L1 H1 tol20 tol32`: prints `i s K T0 T1 L0 H0 L1 H1 S20 S32` and the certificate;
split the longest of `t₁-t₀`, `t_mid(h₀-l₀)`, `t_mid(h₁-l₁)` until a leaf contributes `≤ tol`; S pieces from the
`φ''`/`φ'` sign regions, exact bisection on the `2^-14` grid). Leaf use: `cm_chk_near_sound` + `decide +kernel` on
`cmChkNear … = true` (`set_option maxRecDepth 100000 in`); split a face into sub-rectangles of `v` (several
declarations, union bound with `cmn_I_split`-style subadditivity) when one certificate gets large.
Measured kernel cost (2026-12-24; the imports alone take ≈ 4.5 GB of the 6 GB cap): S leaf ≈ 1 MB, P leaf
≈ 9 MB, each new rational face corner of a P leaf (exact moments) ≈ 30 MB and ≈ 0.25 s; an 87-leaf certificate
(36 S, 32 P) ran in ≈ 5 s and ≈ 0.9 GB, an 847-leaf one exceeded 6 GB. So keep one declaration at ≈ 100 P leaves
(≈ 40 new corners) plus any number of cheap S leaves. Prototype of the hardest face (`i = 2`, `s = true`, tolerances
`2e-4`/`1e-5` per leaf): ≈ 22 000 leaves (≈ 5 700 P, 12 800 S, 2 400 P corners), bounds 1.91 ≤ 21/10 and 0.094 ≤ 11/100.

## Why not the per-moment enclosures of the original plan
Enclosing each `D_{2j}` separately over the cell (`cmRayP` with `ql ≤ D_{2j} ≤ qh`) loses the alternating
cancellation of `P16`: in the float prototype it is 10-50× over budget even with 16k face rectangles per face. The
convexified corner bound above keeps the cancellation (all corner values are exact `P16` values).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Checker definitions (exact rational / integer arithmetic; prefix `cmn`) -/

/-- Rational points `(a, b, c)`. -/
abbrev CmnQ3 := ℚ × ℚ × ℚ

/-- Real point of a rational triple. -/
def cmnR (p : CmnQ3) : Θ := ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- Put `x` at coordinate `i` and `y, z` at the other two coordinates (increasing order). -/
def cmnPlace (i : Fin 3) (x y z : ℚ) : CmnQ3 :=
  if i.val = 0 then (x, y, z) else if i.val = 1 then (y, x, z) else (y, z, x)

/-- Integer version of `cmnPlace`. -/
def cmnPlaceZ (i : Fin 3) (x y z : ℤ) : ℤ × ℤ × ℤ :=
  if i.val = 0 then (x, y, z) else if i.val = 1 then (y, x, z) else (y, z, x)

/-- Face point `u(v) = cmFaceMap i s (1, v₀, v₁)`. -/
def cmnFace (i : Fin 3) (s : Bool) (v0 v1 : ℚ) : CmnQ3 := cmnPlace i (if s then 1 else -1) v0 v1

def cmnSm (t : ℚ) (p : CmnQ3) : CmnQ3 := (t * p.1, t * p.2.1, t * p.2.2)

def cmnSub (p q : CmnQ3) : CmnQ3 := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

/-- `cdV` on rational points. -/
def cmnV (p : CmnQ3) : ℚ :=
  (p.1 + 3 * p.2.2 / 5) * (p.1 + 3 * p.2.2 / 5) / 3 + 4 * (p.2.1 * p.2.1) / 45 + 4 * (p.2.2 * p.2.2) / 175

def cmnMax (a b : ℚ) : ℚ := if a ≤ b then b else a

def cmnMin (a b : ℚ) : ℚ := if a ≤ b then a else b

/-! ### Exact even moments `cjDmom (2j)` at a rational face point (integer polynomial arithmetic) -/

/-- Tail of the product `(a X + b X² + c X³) · q` (coefficients from index 1 on); `p1, p2` = previous coefficients. -/
def cmnGo (a b c : ℤ) : ℤ → ℤ → List ℤ → List ℤ
  | p1, p2, [] => [b * p1 + c * p2, c * p1]
  | p1, p2, q :: l => (a * q + b * p1 + c * p2) :: cmnGo a b c q p1 l

/-- Coefficient list of `(a X + b X² + c X³) · q`. -/
def cmnMul (a b c : ℤ) (q : List ℤ) : List ℤ := 0 :: cmnGo a b c 0 0 q

/-- `LL = lcm(1, 3, …, 49)`. -/
def cmnLL : ℤ := 96845140757687397075

/-- Weights `LL · (1 + (-1)ⁿ) / (2 (n + 1))`, `n < 49`. -/
def cmnW : List ℤ := [96845140757687397075, 0, 32281713585895799025, 0, 19369028151537479415, 0, 13835020108241056725, 0, 10760571195298599675, 0, 8804103705244308825, 0, 7449626212129799775, 0, 6456342717179159805, 0, 5696772985746317475, 0, 5097112671457231425, 0, 4611673369413685575, 0, 4210658293812495525, 0, 3873805630307495883, 0, 3586857065099533225, 0, 3339487612334048175, 0, 3124036798635077325, 0, 2934701235081436275, 0, 2767004021648211345, 0, 2617436236694253975, 0, 2483208737376599925, 0, 2362076603846034075, 0, 2252212575760172025, 0, 2152114239059719935, 0, 2060534909738029725, 0, 1976431444034436675]

def cmnDot : List ℤ → List ℤ → ℤ
  | x :: l, y :: m => x * y + cmnDot l m
  | _, _ => 0

/-- `[M_k, …]` with `M_k = LL · Σ_n [Xⁿ] p^k · wₙ` for `p^k` started at `p` (`n` entries). -/
def cmnMomsAux (a b c : ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, p => cmnDot p cmnW :: cmnMomsAux a b c n (cmnMul a b c p)

/-- Binomial rows `0..16`. -/
def cmnBinRow : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 1]
  | 2 => [1, 2, 1]
  | 3 => [1, 3, 3, 1]
  | 4 => [1, 4, 6, 4, 1]
  | 5 => [1, 5, 10, 10, 5, 1]
  | 6 => [1, 6, 15, 20, 15, 6, 1]
  | 7 => [1, 7, 21, 35, 35, 21, 7, 1]
  | 8 => [1, 8, 28, 56, 70, 56, 28, 8, 1]
  | 9 => [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]
  | 10 => [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
  | 11 => [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1]
  | 12 => [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1]
  | 13 => [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1]
  | 14 => [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1]
  | 15 => [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1]
  | 16 => [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1]
  | _ => []

def cmnBin (n k : ℕ) : ℕ := (cmnBinRow n).getD k 0

/-- `Σ_{k < m} (-1)^k C(n,k) M_k M_{n-k}`. -/
def cmnDzAux (ms : List ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => cmnDzAux ms n m +
      (if m % 2 = 0 then (cmnBin n m : ℤ) else -(cmnBin n m : ℤ)) * (ms.getD m 0 * ms.getD (n - m) 0)

/-- `16! / (2j)!`, `j ≤ 8`. -/
def cmnFacR : List ℕ :=
  [20922789888000, 10461394944000, 871782912000, 29059430400, 518918400, 5765760, 43680, 240, 1]

/-- `Ez_j = 16! · LL² · D^16 · (-1)^j/(2j)! · cjDmom (2j) (u)` (`j ≤ 8`, integers) at the face point
`u = cmnFace i s v₀ v₁`, `D = den v₀ · den v₁`. -/
def cmnPZ (i : Fin 3) (s : Bool) (v0 v1 : ℚ) : List ℤ :=
  let D : ℕ := v0.den * v1.den
  let abc := cmnPlaceZ i (if s then (D : ℤ) else -(D : ℤ)) (v0.num * (v1.den : ℤ)) (v1.num * (v0.den : ℤ))
  let ms := cmnMomsAux abc.1 abc.2.1 abc.2.2 17 [1]
  (List.range 9).map fun j =>
    (if j % 2 = 0 then (cmnFacR.getD j 0 : ℤ) else -(cmnFacR.getD j 0 : ℤ)) * cmnDzAux ms (2 * j) (2 * j + 1) *
      ((D ^ (16 - 2 * j) : ℕ) : ℤ)

/-- Homogeneous Horner scheme: `(Σ_j L_j T^j Q^{len-1-j}, Q^len)`. -/
def cmnHZ (T Q : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | e :: l => (e * (cmnHZ T Q l).2 + T * (cmnHZ T Q l).1, Q * (cmnHZ T Q l).2)

/-- `P16 (t · u(v)) = Σ_j (-1)^j t^{2j} D_{2j}(u)/(2j)!` as one rational. -/
def cmnP16 (i : Fin 3) (s : Bool) (t v0 v1 : ℚ) : ℚ :=
  ((cmnHZ (t.num * t.num) ((t.den : ℤ) * (t.den : ℤ)) (cmnPZ i s v0 v1)).1 : ℚ) /
    ((20922789888000 * (cmnLL * cmnLL) * (((v0.den * v1.den) ^ 16 : ℕ) : ℤ) * ((t.den ^ 16 : ℕ) : ℤ) : ℤ) : ℚ)

/-- Convexified main-lobe value at the corner `t · u(v)`: `P16 + cdV(· - y_c)`. -/
def cmnFc (i : Fin 3) (s : Bool) (yc : CmnQ3) (t v0 v1 : ℚ) : ℚ :=
  cmnP16 i s t v0 v1 + cmnV (cmnSub (cmnSm t (cmnFace i s v0 v1)) yc)

/-- (P) bound for `‖G‖²` on the cone cell: the maximum of `cmnFc` over the 8 corners. -/
def cmnWp (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) : ℚ :=
  let yc := cmnSm ((t0 + t1) / 2) (cmnFace i s ((l0 + h0) / 2) ((l1 + h1) / 2))
  cmnMax (cmnMax (cmnMax (cmnFc i s yc t0 l0 l1) (cmnFc i s yc t0 l0 h1))
      (cmnMax (cmnFc i s yc t0 h0 l1) (cmnFc i s yc t0 h0 h1)))
    (cmnMax (cmnMax (cmnFc i s yc t1 l0 l1) (cmnFc i s yc t1 l0 h1))
      (cmnMax (cmnFc i s yc t1 h0 l1) (cmnFc i s yc t1 h0 h1)))

/-! ### Box-uniform Lemma S on the bounding box of a cone cell -/

def cmnLmin (lo hi p : CmnQ3) : ℚ :=
  p.1 * (if 0 ≤ p.1 then lo.1 else hi.1) + p.2.1 * (if 0 ≤ p.2.1 then lo.2.1 else hi.2.1) +
    p.2.2 * (if 0 ≤ p.2.2 then lo.2.2 else hi.2.2)

def cmnLmax (lo hi p : CmnQ3) : ℚ :=
  p.1 * (if 0 ≤ p.1 then hi.1 else lo.1) + p.2.1 * (if 0 ≤ p.2.1 then hi.2.1 else lo.2.1) +
    p.2.2 * (if 0 ≤ p.2.2 then hi.2.2 else lo.2.2)

def cmnDC (v : ℚ) : CmnQ3 := (1, 2 * v, 3 * (v * v))

def cmnDDC (v : ℚ) : CmnQ3 := (0, 2, 6 * v)

def cmnIC (x1 x2 : ℚ) : CmnQ3 := (x2 - x1, x2 * x2 - x1 * x1, x2 * x2 * x2 - x1 * x1 * x1)

/-- Boolean version of `CmBoxPiece`. -/
def cmnPieceB (lo hi : CmnQ3) (α β ℓ : ℚ) : Bool :=
  decide (α ≤ β) && decide (0 ≤ ℓ) &&
  (decide (β - α ≤ ℓ) ||
   (decide (0 < cmnLmin lo hi (cmnDC α)) && decide (0 ≤ cmnLmin lo hi (cmnDDC α)) &&
      decide (0 ≤ cmnLmin lo hi (cmnDDC β)) && decide (2 ≤ cmnLmin lo hi (cmnIC α (α + ℓ)))) ||
   (decide (cmnLmax lo hi (cmnDC α) < 0) && decide (cmnLmax lo hi (cmnDDC α) ≤ 0) &&
      decide (cmnLmax lo hi (cmnDDC β) ≤ 0) && decide (2 ≤ -cmnLmax lo hi (cmnIC α (α + ℓ)))) ||
   (decide (0 < cmnLmin lo hi (cmnDC β)) && decide (cmnLmax lo hi (cmnDDC α) ≤ 0) &&
      decide (cmnLmax lo hi (cmnDDC β) ≤ 0) && decide (2 ≤ cmnLmin lo hi (cmnIC (β - ℓ) β))) ||
   (decide (cmnLmax lo hi (cmnDC β) < 0) && decide (0 ≤ cmnLmin lo hi (cmnDDC α)) &&
      decide (0 ≤ cmnLmin lo hi (cmnDDC β)) && decide (2 ≤ -cmnLmax lo hi (cmnIC (β - ℓ) β))) ||
   (decide (0 < cmnMin (cmnLmin lo hi (cmnDDC α)) (cmnLmin lo hi (cmnDDC β))) &&
      decide (16 ≤ cmnMin (cmnLmin lo hi (cmnDDC α)) (cmnLmin lo hi (cmnDDC β)) * (ℓ * ℓ))) ||
   (decide (0 < cmnMin (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β))) &&
      decide (16 ≤ cmnMin (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β)) * (ℓ * ℓ))))

/-- Grid value `x / 2^14`. -/
def cmnGr (x : ℕ) : ℚ := (x : ℚ) / 16384

/-- Verify a piece list `[ℓ₀, b₁, ℓ₁, …, b_{n-1}, ℓ_{n-1}]` (breakpoints `bₖ/2^14 - 1`, lengths `ℓₖ/2^14`) from `α`
to `1`; returns `Σ ℓ` and the rest of the certificate. -/
def cmnVerS (lo hi : CmnQ3) : ℕ → ℚ → List ℕ → Option (ℚ × List ℕ)
  | 1, α, l :: r => if cmnPieceB lo hi α 1 (cmnGr l) then some (cmnGr l, r) else none
  | n + 2, α, l :: b :: r =>
    if cmnPieceB lo hi α (cmnGr b - 1) (cmnGr l) then
      match cmnVerS lo hi (n + 1) (cmnGr b - 1) r with
      | some (σ, r') => some (cmnGr l + σ, r')
      | none => none
    else none
  | _, _, _ => none

/-- Axis-parallel bounding box of the cone cell (`0 ≤ t₀`). -/
def cmnBox (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) : CmnQ3 × CmnQ3 :=
  (cmnPlace i (if s then t0 else -t1) (cmnMin (t0 * l0) (t1 * l0)) (cmnMin (t0 * l1) (t1 * l1)),
   cmnPlace i (if s then t1 else -t0) (cmnMax (t0 * h0) (t1 * h0)) (cmnMax (t0 * h1) (t1 * h1)))

/-! ### Leaves and the tree walk -/

/-- Skip test: the cell misses `cmNear` (inside the core or inside `cmFar`). -/
def cmnSkip (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) : Bool :=
  let Vm := cmnMax (cmnMax (cmnV (cmnFace i s l0 l1)) (cmnV (cmnFace i s l0 h1)))
    (cmnMax (cmnV (cmnFace i s h0 l1)) (cmnV (cmnFace i s h0 h1)))
  let Vc := cmnV (cmnFace i s ((l0 + h0) / 2) ((l1 + h1) / 2))
  decide (0 ≤ t0) && (decide (t1 * t1 * Vm ≤ 1521 / 2500) || decide (6 < t0 * t0 * (2 * Vc - Vm)))

/-- Admissible bound leaf. -/
def cmnLeafOK (t0 t1 l0 h0 l1 h1 : ℚ) : Bool :=
  decide (0 < t0) && decide (t0 ≤ t1) && decide (-1 ≤ l0) && decide (l0 ≤ h0) && decide (h0 ≤ 1) &&
    decide (-1 ≤ l1) && decide (l1 ≤ h1) && decide (h1 ≤ 1)

/-- Upward rounding of `max W 0` to the grid `2^-32`. -/
def cmnRd (W : ℚ) : ℚ := ((⌊cmnMax W 0 * 4294967296⌋ + 1 : ℤ) : ℚ) / 4294967296

/-- Contributions `t₁² (t₁-t₀) area · W^10`, `… · W^16` of a bound leaf. -/
def cmnLeafVal (t0 t1 l0 h0 l1 h1 W : ℚ) : ℚ × ℚ :=
  let w := cmnRd W
  let w2 := w * w
  let w4 := w2 * w2
  let w8 := w4 * w4
  let v := t1 * t1 * (t1 - t0) * (h0 - l0) * (h1 - l1)
  (v * (w8 * w2), v * (w8 * w8))

/-- Tree walk. Codes: `0` skip leaf; `1`/`2`/`3` split `v₀`/`v₁`/`t` at the midpoint; `4` (P) leaf;
`5 n pieces` (S) leaf; `6 n pieces` leaf with `min (P, S)`. -/
def cmnWalk (i : Fin 3) (s : Bool) : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → List ℕ → Option (ℚ × ℚ × List ℕ)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, [] => none
  | f + 1, t0, t1, l0, h0, l1, h1, c :: r =>
    if c = 0 then (if cmnSkip i s t0 t1 l0 h0 l1 h1 then some (0, 0, r) else none)
    else if c = 1 then
      match cmnWalk i s f t0 t1 l0 ((l0 + h0) / 2) l1 h1 r with
      | none => none
      | some (a1, b1, r1) =>
        match cmnWalk i s f t0 t1 ((l0 + h0) / 2) h0 l1 h1 r1 with
        | none => none
        | some (a2, b2, r2) => some (a1 + a2, b1 + b2, r2)
    else if c = 2 then
      match cmnWalk i s f t0 t1 l0 h0 l1 ((l1 + h1) / 2) r with
      | none => none
      | some (a1, b1, r1) =>
        match cmnWalk i s f t0 t1 l0 h0 ((l1 + h1) / 2) h1 r1 with
        | none => none
        | some (a2, b2, r2) => some (a1 + a2, b1 + b2, r2)
    else if c = 3 then
      match cmnWalk i s f t0 ((t0 + t1) / 2) l0 h0 l1 h1 r with
      | none => none
      | some (a1, b1, r1) =>
        match cmnWalk i s f ((t0 + t1) / 2) t1 l0 h0 l1 h1 r1 with
        | none => none
        | some (a2, b2, r2) => some (a1 + a2, b1 + b2, r2)
    else if cmnLeafOK t0 t1 l0 h0 l1 h1 then
      if c = 4 then
        let v := cmnLeafVal t0 t1 l0 h0 l1 h1 (cmnWp i s t0 t1 l0 h0 l1 h1)
        some (v.1, v.2, r)
      else if c = 5 ∨ c = 6 then
        match r with
        | [] => none
        | n :: r' =>
          let B := cmnBox i s t0 t1 l0 h0 l1 h1
          match cmnVerS B.1 B.2 n (-1) r' with
          | none => none
          | some (σ, r'') =>
            let WS := σ * σ / 4
            let W := if c = 5 then WS else cmnMin WS (cmnWp i s t0 t1 l0 h0 l1 h1)
            let v := cmnLeafVal t0 t1 l0 h0 l1 h1 W
            some (v.1, v.2, r'')
      else none
    else none

/-- Near cone-cell checker (see the header). -/
def cmChkNear (_i : Fin 3) (_s : Bool) (_K : ℕ) (_t0 _t1 : ℕ) (_lo _hi : Fin 2 → ℤ) (_cert : List ℕ) (_S20 _S32 : ℕ) :
    Bool :=
  match cmnWalk _i _s 200 ((_t0 : ℚ) / 2 ^ _K) ((_t1 : ℚ) / 2 ^ _K) ((_lo 0 : ℚ) / 2 ^ _K) ((_hi 0 : ℚ) / 2 ^ _K)
      ((_lo 1 : ℚ) / 2 ^ _K) ((_hi 1 : ℚ) / 2 ^ _K) _cert with
  | some (a, b, _) => decide (a ≤ (_S20 : ℚ) / 2 ^ _K) && decide (b ≤ (_S32 : ℚ) / 2 ^ _K)
  | none => false


/-! ## Part A: casts and the face map -/

/-- Real face point `u(v) = cmFaceMap i s (1, v₀, v₁)`. -/
def cmnFR (i : Fin 3) (s : Bool) (v0 v1 : ℝ) : Θ := cmFaceMap i s ![1, v0, v1]

theorem cmn_R_place (i : Fin 3) (x y z : ℚ) :
    cmnR (cmnPlace i x y z) = fun k => if k = i then (x : ℝ) else if k = cmOth i 0 then (y : ℝ) else (z : ℝ) := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [cmnR, cmnPlace, cmOth, Fin.succAbove]

theorem cmn_FR_eq (i : Fin 3) (s : Bool) (v0 v1 : ℝ) :
    cmnFR i s v0 v1 = fun k => if k = i then cmSg s else if k = cmOth i 0 then v0 else v1 := by
  funext k
  simp only [cmnFR, cmFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one, one_mul]

theorem cmn_face_R (i : Fin 3) (s : Bool) (v0 v1 : ℚ) :
    cmnR (cmnFace i s v0 v1) = cmnFR i s (v0 : ℝ) (v1 : ℝ) := by
  rw [cmnFace, cmn_R_place, cmn_FR_eq]
  funext k
  cases s <;> split_ifs <;> simp_all [cmSg]

theorem cmn_faceMap_smul (i : Fin 3) (s : Bool) (w : Θ) :
    cmFaceMap i s w = w 0 • cmnFR i s (w 1) (w 2) := by
  rw [cmn_FR_eq]
  funext k
  simp only [cmFaceMap, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem cmn_R_sm (t : ℚ) (p : CmnQ3) : cmnR (cmnSm t p) = (t : ℝ) • cmnR p := by
  funext k; fin_cases k <;> simp [cmnR, cmnSm]

theorem cmn_R_sub (p q : CmnQ3) : cmnR (cmnSub p q) = cmnR p - cmnR q := by
  funext k; fin_cases k <;> simp [cmnR, cmnSub]

theorem cmn_V_eq (p : CmnQ3) : ((cmnV p : ℚ) : ℝ) = cdV (cmnR p) := by
  simp [cmnV, cdV, cmnR]; ring

theorem cmn_max_ge (a b : ℚ) : a ≤ cmnMax a b ∧ b ≤ cmnMax a b := by
  unfold cmnMax; split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, le_of_lt (not_le.mp h)⟩

theorem cmn_min_le (a b : ℚ) : cmnMin a b ≤ a ∧ cmnMin a b ≤ b := by
  unfold cmnMin; split_ifs with h
  · exact ⟨le_rfl, h⟩
  · exact ⟨le_of_lt (not_le.mp h), le_rfl⟩

/-! ## Part B: exact moments -/

theorem cmn_go_getD (a b c : ℤ) (l : List ℤ) : ∀ (p1 p2 : ℤ) (n : ℕ),
    (cmnGo a b c p1 p2 l).getD n 0 = a * l.getD n 0 + b * (p1 :: l).getD n 0 + c * (p2 :: p1 :: l).getD n 0 := by
  induction l with
  | nil =>
    intro p1 p2 n
    rcases n with _ | _ | n <;> simp [cmnGo]
  | cons q l ih =>
    intro p1 p2 n
    rcases n with _ | n
    · simp [cmnGo]
    · simp only [cmnGo, List.getD_cons_succ]
      rw [ih]

theorem cmn_go_length (a b c : ℤ) (l : List ℤ) : ∀ (p1 p2 : ℤ), (cmnGo a b c p1 p2 l).length = l.length + 2 := by
  induction l with
  | nil => intro p1 p2; simp [cmnGo]
  | cons q l ih => intro p1 p2; simp [cmnGo, ih]

theorem cmn_iter_length (a b c : ℤ) (k : ℕ) : ((cmnMul a b c)^[k] [1]).length = 3 * k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cmnMul, List.length_cons, cmn_go_length, ih]; ring

open Polynomial in
theorem cmn_iter_coeff (a b c : ℤ) (k : ℕ) : ∀ n : ℕ,
    ((((cmnMul a b c)^[k] [1]).getD n 0 : ℤ) : ℝ) =
      ((C (a : ℝ) * X + C (b : ℝ) * X ^ 2 + C (c : ℝ) * X ^ 3) ^ k).coeff n := by
  induction k with
  | zero =>
    intro n
    rcases n with _ | n <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    intro n
    set Q := (C (a : ℝ) * X + C (b : ℝ) * X ^ 2 + C (c : ℝ) * X ^ 3) ^ k with hQ
    have hP : (C (a : ℝ) * X + C (b : ℝ) * X ^ 2 + C (c : ℝ) * X ^ 3) ^ (k + 1) =
        C (a : ℝ) * (X * Q) + C (b : ℝ) * (X ^ 2 * Q) + C (c : ℝ) * (X ^ 3 * Q) := by
      rw [pow_succ', hQ]; ring
    rw [hP, Function.iterate_succ_apply', cmnMul]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul']
    rcases n with _ | n
    · simp
    · rw [List.getD_cons_succ, cmn_go_getD]
      push_cast
      rw [ih n, Polynomial.coeff_X_mul]
      rcases n with _ | _ | n
      · simp
      · have h0 := ih 0
        simp at h0 ⊢
        exact Or.inl h0
      · simp only [List.getD_cons_succ]
        rw [ih n, ih (n + 1)]
        simp

theorem cmn_dot_eq (L : List ℤ) : ∀ W : List ℤ, L.length ≤ W.length →
    ((cmnDot L W : ℤ) : ℝ) = ∑ n ∈ Finset.range L.length, ((L.getD n 0 : ℤ) : ℝ) * ((W.getD n 0 : ℤ) : ℝ) := by
  induction L with
  | nil => intro W _; simp [cmnDot]
  | cons x L ih =>
    intro W hW
    rcases W with _ | ⟨y, W⟩
    · simp at hW
    · simp only [List.length_cons] at hW
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [cmnDot, List.getD_cons_succ, List.getD_cons_zero]
      push_cast
      rw [ih W (by omega)]
      ring

theorem cmn_W_eq : ∀ n < 49, ((cmnW.getD n 0 : ℤ) : ℝ) =
    (cmnLL : ℝ) * ((1 + (-1) ^ n) / (2 * ((n : ℝ) + 1))) := by
  intro n hn
  interval_cases n <;> norm_num [cmnW, cmnLL]

open Polynomial in
theorem cmn_m_eval (a b c : ℤ) (D : ℝ) (hD : D ≠ 0) (k : ℕ) (hk : k ≤ 16) :
    cjm k ![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D] =
      ((cmnDot ((cmnMul a b c)^[k] [1]) cmnW : ℤ) : ℝ) / ((cmnLL : ℝ) * D ^ k) := by
  rw [cj_m_eval]
  have hpoly : (C (![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D] 0) * X +
      C (![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D] 1) * X ^ 2 +
      C (![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D] 2) * X ^ 3) ^ k =
      C ((1 / D) ^ k) * (C (a : ℝ) * X + C (b : ℝ) * X ^ 2 + C (c : ℝ) * X ^ 3) ^ k := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [C_pow, ← mul_pow]
    congr 1
    simp only [div_eq_mul_inv, C_mul, one_mul]
    ring
  rw [hpoly]
  have hlen := cmn_iter_length a b c k
  rw [cmn_dot_eq _ _ (by rw [hlen]; simp [cmnW]; omega), hlen]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n < 49 := by simp at hn; omega
  rw [coeff_C_mul, ← cmn_iter_coeff, cmn_W_eq n hn']
  have hL : (cmnLL : ℝ) ≠ 0 := by norm_num [cmnLL]
  rw [one_div, inv_pow]
  field_simp

theorem cmn_moms_getD (a b c : ℤ) : ∀ (n : ℕ) (p : List ℤ) (k : ℕ), k < n →
    (cmnMomsAux a b c n p).getD k 0 = cmnDot ((cmnMul a b c)^[k] p) cmnW := by
  intro n
  induction n with
  | zero => intro p k hk; omega
  | succ n ih =>
    intro p k hk
    rcases k with _ | k
    · simp [cmnMomsAux]
    · simp only [cmnMomsAux, List.getD_cons_succ]
      rw [ih _ k (by omega), Function.iterate_succ_apply]

theorem cmn_bin_eq : ∀ n < 17, ∀ k < 17, cmnBin n k = n.choose k := by decide

theorem cmn_dz_eq (ms : List ℤ) (n : ℕ) (hn : n ≤ 16) : ∀ m ≤ n + 1,
    ((cmnDzAux ms n m : ℤ) : ℝ) = ∑ k ∈ Finset.range m,
      (n.choose k : ℝ) * (-1) ^ k * (((ms.getD k 0 : ℤ) : ℝ) * ((ms.getD (n - k) 0 : ℤ) : ℝ)) := by
  intro m
  induction m with
  | zero => intro _; simp [cmnDzAux]
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ← ih (by omega), cmnDzAux]
    have hb := cmn_bin_eq n (by omega) m (by omega)
    rcases Nat.even_or_odd m with he | ho
    · have h2 : m % 2 = 0 := Nat.even_iff.mp he
      simp only [h2, ↓reduceIte]
      rw [he.neg_one_pow, hb]
      push_cast; ring
    · have h2 : ¬ m % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
      simp only [h2, ↓reduceIte]
      rw [ho.neg_one_pow, hb]
      push_cast; ring

theorem cmn_Dmom (a b c : ℤ) (D : ℝ) (hD : D ≠ 0) (j : ℕ) (hj : j ≤ 8) :
    cjDmom (2 * j) ![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D] =
      ((cmnDzAux (cmnMomsAux a b c 17 [1]) (2 * j) (2 * j + 1) : ℤ) : ℝ) / ((cmnLL : ℝ) ^ 2 * D ^ (2 * j)) := by
  unfold cjDmom
  rw [cmn_dz_eq _ _ (by omega) _ le_rfl, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * j := by simp at hk; omega
  rw [cmn_m_eval a b c D hD k (by omega), cmn_m_eval a b c D hD (2 * j - k) (by omega),
    cmn_moms_getD a b c 17 [1] k (by omega), cmn_moms_getD a b c 17 [1] (2 * j - k) (by omega)]
  have hL : (cmnLL : ℝ) ≠ 0 := by norm_num [cmnLL]
  have hpow : D ^ (2 * j) = D ^ k * D ^ (2 * j - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hpow]
  field_simp

theorem cmn_facR_eq : ∀ j < 9, ((cmnFacR.getD j 0 : ℕ) : ℝ) = (16 : ℕ).factorial / ((2 * j).factorial : ℝ) := by
  intro j hj
  interval_cases j <;> norm_num [cmnFacR, Nat.factorial]

theorem cmn_num_den (v w : ℚ) : ((v.num * (w.den : ℤ) : ℤ) : ℝ) / ((v.den * w.den : ℕ) : ℝ) = (v : ℝ) := by
  rw [Rat.cast_def]
  have h1 : (v.den : ℝ) ≠ 0 := by positivity
  have h2 : (w.den : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem cmn_PZ_eq (i : Fin 3) (s : Bool) (v0 v1 : ℚ) (j : ℕ) (hj : j < 9) :
    (((cmnPZ i s v0 v1).getD j 0 : ℤ) : ℝ) =
      (16 : ℕ).factorial * (cmnLL : ℝ) ^ 2 * ((v0.den * v1.den : ℕ) : ℝ) ^ 16 *
        ((-1) ^ j / ((2 * j).factorial : ℝ) * cjDmom (2 * j) (cmnFR i s (v0 : ℝ) (v1 : ℝ))) := by
  set D : ℕ := v0.den * v1.den with hDdef
  set abc := cmnPlaceZ i (if s then (D : ℤ) else -(D : ℤ)) (v0.num * (v1.den : ℤ)) (v1.num * (v0.den : ℤ))
    with habc
  have hD : (D : ℝ) ≠ 0 := by rw [hDdef]; positivity
  have hpt : ![((abc.1 : ℤ) : ℝ) / (D : ℝ), ((abc.2.1 : ℤ) : ℝ) / (D : ℝ), ((abc.2.2 : ℤ) : ℝ) / (D : ℝ)] =
      cmnFR i s (v0 : ℝ) (v1 : ℝ) := by
    have e1 := cmn_num_den v0 v1
    have e2 := cmn_num_den v1 v0
    rw [mul_comm v1.den v0.den] at e2
    have e3 : ((if s then (D : ℤ) else -(D : ℤ) : ℤ) : ℝ) / (D : ℝ) = cmSg s := by
      cases s <;> simp [cmSg, hD]
    rw [cmn_FR_eq]
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [habc, cmnPlaceZ, cmOth, Fin.succAbove, ← hDdef] at e1 e2 e3 ⊢ <;> assumption
  have hmap : ((cmnPZ i s v0 v1).getD j 0) =
      (if j % 2 = 0 then (cmnFacR.getD j 0 : ℤ) else -(cmnFacR.getD j 0 : ℤ)) *
        cmnDzAux (cmnMomsAux abc.1 abc.2.1 abc.2.2 17 [1]) (2 * j) (2 * j + 1) * ((D ^ (16 - 2 * j) : ℕ) : ℤ) := by
    simp [cmnPZ, ← hDdef, ← habc, List.getD_eq_getElem?_getD, hj]
  rw [hmap, ← hpt, cmn_Dmom _ _ _ _ hD j (by omega)]
  have hf := cmn_facR_eq j hj
  have hL : (cmnLL : ℝ) ≠ 0 := by norm_num [cmnLL]
  have hfac : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have hpow : (D : ℝ) ^ 16 = (D : ℝ) ^ (2 * j) * (D : ℝ) ^ (16 - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  rcases Nat.even_or_odd j with he | ho
  · have h2 : j % 2 = 0 := Nat.even_iff.mp he
    simp only [h2, ↓reduceIte]
    rw [he.neg_one_pow]
    push_cast
    rw [hf, hpow]
    field_simp
  · have h2 : ¬ j % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
    simp only [h2, ↓reduceIte]
    rw [ho.neg_one_pow]
    push_cast
    rw [hf, hpow]
    field_simp

/-! ## Part C: convexity -/

/-- Sine partial sums. -/
def cmnS (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)


/-- Cosine partial sums. -/
def cmnC (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)

theorem cmn_hasDerivAt_S (n : ℕ) (u : ℝ) : HasDerivAt (cmnS n) (cmnC n u) u := by
  unfold cmnS cmnC
  have := HasDerivAt.fun_sum (u := Finset.range n) (x := u)
    (A := fun j (x : ℝ) => (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
    (A' := fun j => (-1) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)) (by
      intro j _
      have h1 := ((hasDerivAt_pow (2 * j + 1) u).const_mul ((-1 : ℝ) ^ j)).div_const
        ((2 * j + 1).factorial : ℝ)
      convert h1 using 1
      have hf : ((2 * j + 1).factorial : ℝ) = (2 * j + 1) * ((2 * j).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
      rw [hf]
      push_cast
      field_simp)
  convert this using 1

theorem cmn_hasDerivAt_C (n : ℕ) (u : ℝ) : HasDerivAt (cmnC (n + 1)) (-cmnS n u) u := by
  have e : ∀ x, cmnC (n + 1) x = 1 + ∑ j ∈ Finset.range n,
      (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    intro x
    unfold cmnC
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hfun : cmnC (n + 1) = fun x => 1 + ∑ j ∈ Finset.range n,
      (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := funext e
  rw [hfun]
  have := HasDerivAt.fun_sum (u := Finset.range n) (x := u)
    (A := fun j (x : ℝ) => (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
    (A' := fun j => - ((-1) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) (by
      intro j _
      have h1 := ((hasDerivAt_pow (2 * (j + 1)) u).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
        ((2 * (j + 1)).factorial : ℝ)
      convert h1 using 1
      have hf : ((2 * (j + 1)).factorial : ℝ) = (2 * j + 2) * ((2 * j + 1).factorial : ℝ) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
      have hne : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hf]
      have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [this]
      push_cast
      rw [pow_succ]
      field_simp
      ring)
  have h2 := (this.const_add 1)
  convert h2 using 1
  unfold cmnS
  rw [Finset.sum_neg_distrib]

theorem cmn_C_zero (n : ℕ) : cmnC (n + 1) 0 = 1 := by
  unfold cmnC
  rw [Finset.sum_range_succ']
  simp

theorem cmn_nonneg_of_deriv (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ u, 0 ≤ u → 0 ≤ f u := by
  intro u hu
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact h x (le_of_lt hx)
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  rwa [h0] at this

theorem cmn_chain (n : ℕ) : ∀ u : ℝ, 0 ≤ u →
    0 ≤ (-1) ^ (n + 1) * (Real.cos u - cmnC (n + 1) u) := by
  induction n with
  | zero =>
    intro u _
    simp [cmnC]
    exact Real.cos_le_one u
  | succ n ih =>
    have hE : ∀ u : ℝ, 0 ≤ u → 0 ≤ (-1) ^ (n + 1) * (Real.sin u - cmnS (n + 1) u) := by
      apply cmn_nonneg_of_deriv _ (fun x => (-1) ^ (n + 1) * (Real.cos x - cmnC (n + 1) x))
      · intro x
        exact ((Real.hasDerivAt_sin x).sub (cmn_hasDerivAt_S (n + 1) x)).const_mul _
      · simp [cmnS]
      · intro x hx; exact ih x hx
    apply cmn_nonneg_of_deriv _ (fun x => (-1) ^ (n + 1) * (Real.sin x - cmnS (n + 1) x))
    · intro x
      have h := ((Real.hasDerivAt_cos x).sub (cmn_hasDerivAt_C (n + 1) x)).const_mul
        ((-1 : ℝ) ^ (n + 1 + 1))
      convert h using 1
      rw [pow_succ _ (n + 1)]
      ring
    · simp [cmn_C_zero]
    · intro x hx; exact hE x hx


theorem cmn_C8_le_one (u : ℝ) : cmnC 8 u ≤ 1 := by
  have hE : ∀ v : ℝ, cmnC 8 (-v) = cmnC 8 v := by
    intro v; unfold cmnC
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(even_two_mul j).neg_pow]
  have key : ∀ v : ℝ, 0 ≤ v → cmnC 8 v ≤ 1 := by
    intro v hv
    have h := cmn_chain 7 v hv
    have h1 : (-1 : ℝ) ^ (7 + 1) = 1 := by norm_num
    rw [h1, one_mul] at h
    linarith [Real.cos_le_one v]
  rcases le_total 0 u with hu | hu
  · exact key u hu
  · have := key (-u) (by linarith)
    rwa [hE] at this

theorem cmn_sq_deriv (x0 x : ℝ) : HasDerivAt (fun x : ℝ => (x - x0) ^ 2 / 2) (x - x0) x := by
  have h := ((hasDerivAt_id' x).sub_const x0).mul ((hasDerivAt_id' x).sub_const x0)
  have e : (fun y : ℝ => (y - x0) ^ 2 / 2) = fun y => ((y - x0) * (y - x0)) / 2 := by funext y; ring
  rw [e]; convert h.div_const 2 using 1; ring

/-- `x ↦ T₁₆(x) + (x - x₀)²/2` is convex (`T₁₆'' = -T₁₄ ≥ -1`). -/
theorem cmn_T16_convex (x0 : ℝ) : ConvexOn ℝ univ (fun x => cjT16 x + (x - x0) ^ 2 / 2) := by
  have hT : ∀ x, cjT16 x = cmnC 9 x := fun x => rfl
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ (f' := fun x => -cmnS 8 x + (x - x0))
    (f'' := fun x => -cmnC 8 x + 1) ?_ ?_ ?_ ?_
  · have : ∀ x, HasDerivAt (fun x => cjT16 x + (x - x0) ^ 2 / 2) (-cmnS 8 x + (x - x0)) x := by
      intro x
      have h1 := cmn_hasDerivAt_C 8 x
      have h2 := cmn_sq_deriv x0 x
      have h3 := h1.add h2
      simp only [hT]
      exact h3
    exact fun x _ => (this x).continuousAt.continuousWithinAt
  · intro x _
    have h1 := cmn_hasDerivAt_C 8 x
    have h2 := cmn_sq_deriv x0 x
    have h3 := h1.add h2
    simp only [hT]
    exact h3.hasDerivWithinAt
  · intro x _
    have h1 := (cmn_hasDerivAt_S 8 x).neg
    have h2 := (hasDerivAt_id x).sub_const x0
    have h3 := h1.add h2
    simp only [id] at h3
    exact h3.hasDerivWithinAt
  · intro x _
    have := cmn_C8_le_one x
    linarith

/-! ### Double integrals over `[-1,1]²` and the convexified main-lobe function -/

def cmnI2 (H : ℝ → ℝ → ℝ) : ℝ := ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, H s t

theorem cmn_I2_inner (H : ℝ → ℝ → ℝ) (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (s : ℝ) :
    IntervalIntegrable (fun t => H s t) volume (-1) 1 :=
  (hH.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _

theorem cmn_I2_outer (H : ℝ → ℝ → ℝ) (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) :
    IntervalIntegrable (fun s => ∫ t in (-1 : ℝ)..1, H s t) volume (-1) 1 :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH _ _).intervalIntegrable _ _

theorem cmn_I2_add (H1 H2 : ℝ → ℝ → ℝ) (h1 : Continuous (fun p : ℝ × ℝ => H1 p.1 p.2))
    (h2 : Continuous (fun p : ℝ × ℝ => H2 p.1 p.2)) :
    cmnI2 (fun s t => H1 s t + H2 s t) = cmnI2 H1 + cmnI2 H2 := by
  unfold cmnI2
  rw [← intervalIntegral.integral_add (cmn_I2_outer H1 h1) (cmn_I2_outer H2 h2)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact intervalIntegral.integral_add (cmn_I2_inner H1 h1 s) (cmn_I2_inner H2 h2 s)

theorem cmn_I2_mul (c : ℝ) (H : ℝ → ℝ → ℝ) : cmnI2 (fun s t => c * H s t) = c * cmnI2 H := by
  unfold cmnI2
  simp only [intervalIntegral.integral_const_mul]

theorem cmn_I2_mono (H1 H2 : ℝ → ℝ → ℝ) (h1 : Continuous (fun p : ℝ × ℝ => H1 p.1 p.2))
    (h2 : Continuous (fun p : ℝ × ℝ => H2 p.1 p.2)) (h : ∀ s t, H1 s t ≤ H2 s t) : cmnI2 H1 ≤ cmnI2 H2 := by
  unfold cmnI2
  refine intervalIntegral.integral_mono_on (by norm_num) (cmn_I2_outer H1 h1) (cmn_I2_outer H2 h2) fun s _ => ?_
  exact intervalIntegral.integral_mono_on (by norm_num) (cmn_I2_inner H1 h1 s) (cmn_I2_inner H2 h2 s)
    fun t _ => h s t

theorem cmn_I2_sum (H : ℕ → ℝ → ℝ → ℝ) (hH : ∀ j, Continuous (fun p : ℝ × ℝ => H j p.1 p.2)) (n : ℕ) :
    cmnI2 (fun s t => ∑ j ∈ Finset.range n, H j s t) = ∑ j ∈ Finset.range n, cmnI2 (H j) := by
  induction n with
  | zero => simp [cmnI2]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [cmn_I2_add _ _ (continuous_finsetSum _ fun j _ => hH j) (hH n), ih]

/-- Phase difference `φ_y(s) - φ_y(t)`. -/
def cmnDl (y : Θ) (s t : ℝ) : ℝ := cdPhi y s - cdPhi y t

theorem cmn_Dl_cont (y : Θ) : Continuous (fun p : ℝ × ℝ => cmnDl y p.1 p.2) := by
  unfold cmnDl cdPhi; fun_prop

theorem cmn_Dl_lin (p q : Θ) (a b s t : ℝ) : cmnDl (a • p + b • q) s t = a * cmnDl p s t + b * cmnDl q s t := by
  simp only [cmnDl, cdPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cmn_Dl_sub (p q : Θ) (s t : ℝ) : cmnDl (p - q) s t = cmnDl p s t - cmnDl q s t := by
  simp only [cmnDl, cdPhi, Pi.sub_apply]; ring

theorem cmn_T16_cont : Continuous cjT16 := by
  unfold cjT16; fun_prop

theorem cmn_P16_I2 (y : Θ) : cjP16 y = (1 / 4) * cmnI2 (fun s t => cjT16 (cmnDl y s t)) := by
  have hc : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ =>
      (-1) ^ j / ((2 * j).factorial : ℝ) * cmnDl y p.1 p.2 ^ (2 * j)) := by
    intro j; exact continuous_const.mul ((cmn_Dl_cont y).pow _)
  have e : (fun s t => cjT16 (cmnDl y s t)) = fun s t => ∑ j ∈ Finset.range 9,
      (-1) ^ j / ((2 * j).factorial : ℝ) * cmnDl y s t ^ (2 * j) := by
    funext s t; unfold cjT16
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, cmn_I2_sum _ hc, Finset.mul_sum]
  unfold cjP16
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cmn_I2_mul, ← cj_Dmom_eq]
  simp only [cmnI2, cmnDl]
  ring

open Polynomial in
theorem cmn_Dmom2 (d : Θ) : cjDmom 2 d = 2 * cdV d := by
  have m0 : cjm 0 d = 1 := by rw [cj_m_eval]; simp
  have m1 : cjm 1 d = d 1 / 3 := by
    rw [cj_m_eval]
    simp [Finset.sum_range_succ, coeff_X, coeff_X_pow]
    ring
  have m2 : cjm 2 d = d 0 ^ 2 / 3 + d 1 ^ 2 / 5 + d 2 ^ 2 / 7 + 2 * d 0 * d 2 / 5 := by
    rw [cj_m_eval]
    have hp : (C (d 0) * X + C (d 1) * X ^ 2 + C (d 2) * X ^ 3) ^ 2 =
        C (d 0 ^ 2) * X ^ 2 + C (2 * d 0 * d 1) * X ^ 3 + C (d 1 ^ 2 + 2 * d 0 * d 2) * X ^ 4 +
          C (2 * d 1 * d 2) * X ^ 5 + C (d 2 ^ 2) * X ^ 6 := by
      simp only [C_add, C_mul, C_pow, C_ofNat]
      ring
    rw [hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C_mul_X_pow]
    norm_num
    ring
  unfold cjDmom
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [m0, m1, m2, cdV]
  ring

theorem cmn_V_I2 (d : Θ) : cdV d = (1 / 8) * cmnI2 (fun s t => cmnDl d s t ^ 2) := by
  have h := cj_Dmom_eq 2 d
  rw [cmn_Dmom2] at h
  simp only [cmnI2, cmnDl]
  linarith

/-- Convexified main-lobe function `F(y) = P16(y) + cdV(y - y_c)`. -/
def cmnF (yc y : Θ) : ℝ := cjP16 y + cdV (y - yc)

theorem cmn_F_I2 (yc y : Θ) :
    cmnF yc y = (1 / 4) * cmnI2 (fun s t => cjT16 (cmnDl y s t) + (cmnDl y s t - cmnDl yc s t) ^ 2 / 2) := by
  unfold cmnF
  rw [cmn_P16_I2, cmn_V_I2]
  have hc1 : Continuous (fun p : ℝ × ℝ => cjT16 (cmnDl y p.1 p.2)) := cmn_T16_cont.comp (cmn_Dl_cont y)
  have hc2 : Continuous (fun p : ℝ × ℝ => (cmnDl y p.1 p.2 - cmnDl yc p.1 p.2) ^ 2 / 2) :=
    (((cmn_Dl_cont y).sub (cmn_Dl_cont yc)).pow 2).div_const 2
  rw [cmn_I2_add _ _ hc1 hc2]
  have e : (fun s t => cmnDl (y - yc) s t ^ 2) = fun s t => 2 * ((cmnDl y s t - cmnDl yc s t) ^ 2 / 2) := by
    funext s t; rw [cmn_Dl_sub]; ring
  rw [e, cmn_I2_mul]
  ring

theorem cmn_F_convex (yc p q : Θ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    cmnF yc ((1 - θ) • p + θ • q) ≤ (1 - θ) * cmnF yc p + θ * cmnF yc q := by
  rw [cmn_F_I2, cmn_F_I2, cmn_F_I2]
  set Hf : Θ → ℝ → ℝ → ℝ := fun y s t => cjT16 (cmnDl y s t) + (cmnDl y s t - cmnDl yc s t) ^ 2 / 2 with hHf
  have hc : ∀ y, Continuous (fun p : ℝ × ℝ => Hf y p.1 p.2) := fun y =>
    (cmn_T16_cont.comp (cmn_Dl_cont y)).add ((((cmn_Dl_cont y).sub (cmn_Dl_cont yc)).pow 2).div_const 2)
  have hpt : ∀ s t, Hf ((1 - θ) • p + θ • q) s t ≤ (1 - θ) * Hf p s t + θ * Hf q s t := by
    intro s t
    have hcv := (cmn_T16_convex (cmnDl yc s t)).2 (Set.mem_univ (cmnDl p s t)) (Set.mem_univ (cmnDl q s t))
      (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
    simp only [smul_eq_mul] at hcv
    simp only [hHf, cmn_Dl_lin]
    exact hcv
  have hmono := cmn_I2_mono _ _ (hc _) ((continuous_const.mul (hc p)).add (continuous_const.mul (hc q))) hpt
  rw [cmn_I2_add (fun s t => (1 - θ) * Hf p s t) (fun s t => θ * Hf q s t)
    (continuous_const.mul (hc p)) (continuous_const.mul (hc q)), cmn_I2_mul, cmn_I2_mul] at hmono
  nlinarith

theorem cmn_V_convex (p q : Θ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    cdV ((1 - θ) • p + θ • q) ≤ (1 - θ) * cdV p + θ * cdV q := by
  simp only [cdV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1' : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg h1' (sq_nonneg (p 0 - q 0 + 3 * (p 2 - q 2) / 5)),
    mul_nonneg h1' (sq_nonneg (p 1 - q 1)), mul_nonneg h1' (sq_nonneg (p 2 - q 2))]

/-! ### Coordinatewise convexity on parameter boxes -/

/-- `g` is convex along every coordinate line. -/
def CmnCC (g : Θ → ℝ) : Prop :=
  ∀ (w : Θ) (k : Fin 3) (x z θ : ℝ), 0 ≤ θ → θ ≤ 1 →
    g (Function.update w k ((1 - θ) * x + θ * z)) ≤
      (1 - θ) * g (Function.update w k x) + θ * g (Function.update w k z)

theorem cmn_seg (g : Θ → ℝ) (hg : CmnCC g) (k : Fin 3) (w : Θ) (l h K : ℝ) (hl : l ≤ w k) (hh : w k ≤ h)
    (h1 : g (Function.update w k l) ≤ K) (h2 : g (Function.update w k h) ≤ K) : g w ≤ K := by
  by_cases hlh : l = h
  · have : w = Function.update w k l := by
      funext j
      by_cases hj : j = k
      · subst hj; simp; linarith
      · simp [hj]
    rw [this]; exact h1
  · have hlt : 0 < h - l := by
      have : l < h := lt_of_le_of_ne (hl.trans hh) hlh
      linarith
    set θ := (w k - l) / (h - l) with hθ
    have ht0 : 0 ≤ θ := div_nonneg (by linarith) hlt.le
    have ht1 : θ ≤ 1 := by rw [hθ, div_le_one hlt]; linarith
    have hw : w = Function.update w k ((1 - θ) * l + θ * h) := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp only [Function.update_self]
        rw [hθ]; field_simp; ring
      · simp [hj]
    have := hg w k l h θ ht0 ht1
    rw [← hw] at this
    nlinarith

theorem cmn_corner (g : Θ → ℝ) (hg : CmnCC g) (a b : Θ) (K : ℝ)
    (hK : ∀ e : Fin 3 → Bool, g (fun k => if e k then b k else a k) ≤ K)
    (w : Θ) (hw : ∀ k, a k ≤ w k ∧ w k ≤ b k) : g w ≤ K := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have key : ∀ (a0 a1 a2 : Bool), g (Function.update (Function.update (Function.update w 0
      (if a0 then b 0 else a 0)) 1 (if a1 then b 1 else a 1)) 2 (if a2 then b 2 else a 2)) ≤ K := by
    intro a0 a1 a2
    have := hK (fun i => if i = 0 then a0 else if i = 1 then a1 else a2)
    convert this using 2
    funext j
    fin_cases j <;> simp
  refine cmn_seg g hg 0 w (a 0) (b 0) _ h0.1 h0.2 ?_ ?_
  · refine cmn_seg g hg 1 _ (a 1) (b 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cmn_seg g hg 2 _ (a 2) (b 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false false false
      · simpa using key false false true
    · refine cmn_seg g hg 2 _ (a 2) (b 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false true false
      · simpa using key false true true
  · refine cmn_seg g hg 1 _ (a 1) (b 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cmn_seg g hg 2 _ (a 2) (b 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true false false
      · simpa using key true false true
    · refine cmn_seg g hg 2 _ (a 2) (b 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true true false
      · simpa using key true true true

theorem cmn_faceMap_aff (i : Fin 3) (s : Bool) (w : Θ) (k : Fin 3) (x z θ : ℝ) :
    cmFaceMap i s (Function.update w k ((1 - θ) * x + θ * z)) =
      (1 - θ) • cmFaceMap i s (Function.update w k x) + θ • cmFaceMap i s (Function.update w k z) := by
  funext m
  simp only [cmFaceMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [Function.update] <;> split_ifs <;> ring

theorem cmn_CC_of_convex (F : Θ → ℝ)
    (hF : ∀ p q : Θ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → F ((1 - θ) • p + θ • q) ≤ (1 - θ) * F p + θ * F q)
    (i : Fin 3) (s : Bool) : CmnCC (fun w => F (cmFaceMap i s w)) := by
  intro w k x z θ h0 h1
  simp only
  rw [cmn_faceMap_aff]
  exact hF _ _ θ h0 h1

theorem cmn_V_nonneg (y : Θ) : 0 ≤ cdV y := by unfold cdV; positivity

theorem cmn_max_eq (a b : ℚ) : cmnMax a b = max a b := by
  unfold cmnMax; rw [max_def]

theorem cmn_min_eq (a b : ℚ) : cmnMin a b = min a b := by
  unfold cmnMin; rw [min_def]

/-! ### (P) bound -/

theorem cmn_HZ (T Q : ℤ) (L : List ℤ) :
    (((cmnHZ T Q L).1 : ℤ) : ℝ) = ∑ j ∈ Finset.range L.length,
      ((L.getD j 0 : ℤ) : ℝ) * (T : ℝ) ^ j * (Q : ℝ) ^ (L.length - 1 - j) ∧
    (((cmnHZ T Q L).2 : ℤ) : ℝ) = (Q : ℝ) ^ L.length := by
  induction L with
  | nil => simp [cmnHZ]
  | cons e L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [cmnHZ]
    push_cast
    rw [ih1, ih2, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero]
    refine ⟨?_, by ring⟩
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < L.length := Finset.mem_range.mp hj
    rw [show L.length - (j + 1) = L.length - 1 - j by omega, pow_succ]
    ring

theorem cmn_PZ_length (i : Fin 3) (s : Bool) (v0 v1 : ℚ) : (cmnPZ i s v0 v1).length = 9 := by
  simp [cmnPZ]

theorem cmn_P16_eq (i : Fin 3) (s : Bool) (t v0 v1 : ℚ) :
    ((cmnP16 i s t v0 v1 : ℚ) : ℝ) = cjP16 ((t : ℝ) • cmnFR i s (v0 : ℝ) (v1 : ℝ)) := by
  rw [cm_P16_smul]
  unfold cmnP16
  push_cast
  rw [(cmn_HZ _ _ _).1, cmn_PZ_length]
  have hL : (cmnLL : ℝ) ≠ 0 := by norm_num [cmnLL]
  have hd : (t.den : ℝ) ≠ 0 := by positivity
  have hD : ((v0.den : ℝ) * (v1.den : ℝ)) ≠ 0 := by positivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [cmn_PZ_eq i s v0 v1 j hj']
  have ht : (t : ℝ) = (t.num : ℝ) / (t.den : ℝ) := Rat.cast_def t
  have hpow : (t.den : ℝ) ^ 16 = ((t.den : ℝ) * (t.den : ℝ)) ^ j * ((t.den : ℝ) * (t.den : ℝ)) ^ (9 - 1 - j) := by
    rw [← pow_add, ← sq, ← pow_mul]; congr 1; omega
  rw [ht, hpow, div_pow, pow_mul]
  have hf : ((16 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem cmn_Fc_eq (i : Fin 3) (s : Bool) (yc : CmnQ3) (t v0 v1 : ℚ) :
    ((cmnFc i s yc t v0 v1 : ℚ) : ℝ) = cmnF (cmnR yc) ((t : ℝ) • cmnFR i s (v0 : ℝ) (v1 : ℝ)) := by
  unfold cmnFc cmnF
  push_cast
  rw [cmn_P16_eq, cmn_V_eq, cmn_R_sub, cmn_R_sm, cmn_face_R]

theorem cmn_Wp_ge (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) (b0 b1 b2 : Bool) :
    cmnFc i s (cmnSm ((t0 + t1) / 2) (cmnFace i s ((l0 + h0) / 2) ((l1 + h1) / 2)))
        (if b0 then t1 else t0) (if b1 then h0 else l0) (if b2 then h1 else l1) ≤
      cmnWp i s t0 t1 l0 h0 l1 h1 := by
  simp only [cmnWp, cmn_max_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [le_max_iff]

theorem cmn_Wp_sound (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) (w : Θ)
    (hw : ∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) :
    ‖cdG (cmFaceMap i s w)‖ ^ 2 ≤ ((cmnWp i s t0 t1 l0 h0 l1 h1 : ℚ) : ℝ) := by
  set ycQ := cmnSm ((t0 + t1) / 2) (cmnFace i s ((l0 + h0) / 2) ((l1 + h1) / 2)) with hyc
  have hA := cj_normSq_le_P16 (cmFaceMap i s w)
  have hB : cjP16 (cmFaceMap i s w) ≤ cmnF (cmnR ycQ) (cmFaceMap i s w) := by
    unfold cmnF; linarith [cmn_V_nonneg (cmFaceMap i s w - cmnR ycQ)]
  have hC := cmn_corner (fun w => cmnF (cmnR ycQ) (cmFaceMap i s w))
    (cmn_CC_of_convex _ (cmn_F_convex (cmnR ycQ)) i s) _ _ ((cmnWp i s t0 t1 l0 h0 l1 h1 : ℚ) : ℝ) ?_ w hw
  · linarith
  · intro e
    show cmnF (cmnR ycQ) (cmFaceMap i s _) ≤ _
    rw [cmn_faceMap_smul]
    have := cmn_Wp_ge i s t0 t1 l0 h0 l1 h1 (e 0) (e 1) (e 2)
    have hc := cmn_Fc_eq i s ycQ (if e 0 then t1 else t0) (if e 1 then h0 else l0) (if e 2 then h1 else l1)
    rw [← hyc] at this
    have hq : ((cmnFc i s ycQ (if e 0 then t1 else t0) (if e 1 then h0 else l0) (if e 2 then h1 else l1) : ℚ) : ℝ)
        ≤ ((cmnWp i s t0 t1 l0 h0 l1 h1 : ℚ) : ℝ) := by exact_mod_cast this
    rw [hc] at hq
    convert hq using 3 <;> cases e 0 <;> cases e 1 <;> cases e 2 <;> simp

/-! ### (S) bound -/

theorem cmn_Lmin_eq (lo hi p : CmnQ3) :
    ((cmnLmin lo hi p : ℚ) : ℝ) = cmLmin (cmnR lo) (cmnR hi) (cmnR p) := by
  simp only [cmnLmin, cmLmin, Fin.sum_univ_three, cmnR, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_nonneg]
  push_cast
  split_ifs <;> simp_all

theorem cmn_Lmax_eq (lo hi p : CmnQ3) :
    ((cmnLmax lo hi p : ℚ) : ℝ) = cmLmax (cmnR lo) (cmnR hi) (cmnR p) := by
  simp only [cmnLmax, cmLmax, Fin.sum_univ_three, cmnR, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_nonneg]
  push_cast
  split_ifs <;> simp_all

theorem cmn_DC_eq (v : ℚ) : cmnR (cmnDC v) = cmDC (v : ℝ) := by
  funext k; fin_cases k <;> simp [cmnR, cmnDC, cmDC] <;> ring

theorem cmn_DDC_eq (v : ℚ) : cmnR (cmnDDC v) = cmDDC (v : ℝ) := by
  funext k; fin_cases k <;> simp [cmnR, cmnDDC, cmDDC]

theorem cmn_IC_eq (x1 x2 : ℚ) : cmnR (cmnIC x1 x2) = cmIC (x1 : ℝ) (x2 : ℝ) := by
  funext k; fin_cases k <;> simp [cmnR, cmnIC, cmIC] <;> ring

theorem cmn_pieceB_sound (lo hi : CmnQ3) (α β ℓ : ℚ) (h : cmnPieceB lo hi α β ℓ = true) :
    CmBoxPiece (cmnR lo) (cmnR hi) (α : ℝ) (β : ℝ) (ℓ : ℝ) := by
  have eLn : ∀ p, cmLmin (cmnR lo) (cmnR hi) (cmnR p) = ((cmnLmin lo hi p : ℚ) : ℝ) :=
    fun p => (cmn_Lmin_eq lo hi p).symm
  have eLx : ∀ p, cmLmax (cmnR lo) (cmnR hi) (cmnR p) = ((cmnLmax lo hi p : ℚ) : ℝ) :=
    fun p => (cmn_Lmax_eq lo hi p).symm
  have eDC : ∀ v : ℚ, cmDC (v : ℝ) = cmnR (cmnDC v) := fun v => (cmn_DC_eq v).symm
  have eDDC : ∀ v : ℚ, cmDDC (v : ℝ) = cmnR (cmnDDC v) := fun v => (cmn_DDC_eq v).symm
  have eIC : ∀ x1 x2 : ℚ, cmIC (x1 : ℝ) (x2 : ℝ) = cmnR (cmnIC x1 x2) := fun x1 x2 => (cmn_IC_eq x1 x2).symm
  have eIC1 : cmIC (α : ℝ) ((α : ℝ) + (ℓ : ℝ)) = cmnR (cmnIC α (α + ℓ)) := by rw [← eIC]; push_cast; rfl
  have eIC2 : cmIC ((β : ℝ) - (ℓ : ℝ)) (β : ℝ) = cmnR (cmnIC (β - ℓ) β) := by rw [← eIC]; push_cast; rfl
  simp only [cmnPieceB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hab, hl⟩, hrest⟩ := h
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hl, ?_⟩
  simp only [eDC, eDDC, eIC1, eIC2, eLn, eLx]
  rcases hrest with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · left; exact_mod_cast (by linarith : β - α ≤ ℓ)
  · right; left
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩
  · right; right; left
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3
    refine ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, ?_⟩
    have : ((2 : ℚ) : ℝ) ≤ ((-cmnLmax lo hi (cmnIC α (α + ℓ)) : ℚ) : ℝ) := by exact_mod_cast d
    push_cast at this; linarith
  · right; right; right; left
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h4
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩
  · right; right; right; right; left
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h5
    refine ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, ?_⟩
    have : ((2 : ℚ) : ℝ) ≤ ((-cmnLmax lo hi (cmnIC (β - ℓ) β) : ℚ) : ℝ) := by exact_mod_cast d
    push_cast at this; linarith
  · right; right; right; right; right
    obtain ⟨a, b⟩ := h6
    rw [cmn_min_eq] at a b
    refine ⟨((min (cmnLmin lo hi (cmnDDC α)) (cmnLmin lo hi (cmnDDC β)) : ℚ) : ℝ), by exact_mod_cast a, ?_, ?_⟩
    · have : ((16 : ℚ) : ℝ) ≤ ((min (cmnLmin lo hi (cmnDDC α)) (cmnLmin lo hi (cmnDDC β)) * (ℓ * ℓ) : ℚ) : ℝ) := by
        exact_mod_cast b
      push_cast at this ⊢; nlinarith
    · left
      constructor
      · exact_mod_cast min_le_left _ _
      · exact_mod_cast min_le_right _ _
  · right; right; right; right; right
    obtain ⟨a, b⟩ := h7
    rw [cmn_min_eq] at a b
    refine ⟨((min (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β)) : ℚ) : ℝ), by exact_mod_cast a, ?_, ?_⟩
    · have : ((16 : ℚ) : ℝ) ≤ ((min (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β)) * (ℓ * ℓ) : ℚ) : ℝ) := by
        exact_mod_cast b
      push_cast at this ⊢; nlinarith
    · right
      have m1 := min_le_left (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β))
      have m2 := min_le_right (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β))
      constructor
      · have : ((min (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β)) : ℚ) : ℝ) ≤
            ((-cmnLmax lo hi (cmnDDC α) : ℚ) : ℝ) := by exact_mod_cast m1
        push_cast at this ⊢; linarith
      · have : ((min (-cmnLmax lo hi (cmnDDC α)) (-cmnLmax lo hi (cmnDDC β)) : ℚ) : ℝ) ≤
            ((-cmnLmax lo hi (cmnDDC β) : ℚ) : ℝ) := by exact_mod_cast m2
        push_cast at this ⊢; linarith

theorem cmn_verS_sound (lo hi : CmnQ3) : ∀ (n : ℕ) (α : ℚ) (L : List ℕ) (σ : ℚ) (r : List ℕ),
    cmnVerS lo hi n α L = some (σ, r) →
    ∃ p ℓ : ℕ → ℝ, p 0 = α ∧ p n = 1 ∧ (∀ k < n, CmBoxPiece (cmnR lo) (cmnR hi) (p k) (p (k + 1)) (ℓ k)) ∧
      ∑ k ∈ Finset.range n, ℓ k = (σ : ℝ) := by
  intro n
  induction n with
  | zero => intro α L σ r h; simp [cmnVerS] at h
  | succ n ih =>
    intro α L σ r h
    rcases n with _ | n
    · rcases L with _ | ⟨l, L⟩
      · simp [cmnVerS] at h
      · simp only [cmnVerS] at h
        split_ifs at h with hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hσ, -⟩ := h
        refine ⟨fun k => if k = 0 then (α : ℝ) else 1, fun _ => ((cmnGr l : ℚ) : ℝ), by simp, by simp, ?_, ?_⟩
        · intro k hk
          have : k = 0 := by omega
          subst this
          simpa using cmn_pieceB_sound lo hi α 1 (cmnGr l) hp
        · simp [hσ]
    · rcases L with _ | ⟨l, _ | ⟨b, L⟩⟩
      · simp [cmnVerS] at h
      · simp [cmnVerS] at h
      · simp only [cmnVerS] at h
        split_ifs at h with hp
        cases hrec : cmnVerS lo hi (n + 1) (cmnGr b - 1) L with
        | none => rw [hrec] at h; simp at h
        | some val =>
          obtain ⟨σ', r'⟩ := val
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hσ, -⟩ := h
          obtain ⟨p, ℓ, hp0, hpn, hpc, hps⟩ := ih _ _ _ _ hrec
          refine ⟨fun k => if k = 0 then (α : ℝ) else p (k - 1),
            fun k => if k = 0 then ((cmnGr l : ℚ) : ℝ) else ℓ (k - 1), by simp, ?_, ?_, ?_⟩
          · simp [hpn]
          · intro k hk
            rcases k with _ | k
            · simp only [ite_true, Nat.zero_add, one_ne_zero, ite_false, Nat.sub_self]
              rw [hp0]
              have := cmn_pieceB_sound lo hi α (cmnGr b - 1) (cmnGr l) hp
              push_cast at this ⊢
              exact this
            · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
              have := hpc k (by omega)
              simpa using this
          · rw [Finset.sum_range_succ', ← hσ]
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
            push_cast
            rw [hps]; ring

theorem cmn_prod_lo (t0 t1 l w0 w1 : ℝ) (ht0 : 0 ≤ t0) (h1 : t0 ≤ w0) (h2 : w0 ≤ t1) (h3 : l ≤ w1) :
    min (t0 * l) (t1 * l) ≤ w0 * w1 := by
  rcases le_total 0 l with hl | hl
  · calc min (t0 * l) (t1 * l) ≤ t0 * l := min_le_left _ _
      _ ≤ w0 * l := by nlinarith
      _ ≤ w0 * w1 := by nlinarith
  · calc min (t0 * l) (t1 * l) ≤ t1 * l := min_le_right _ _
      _ ≤ w0 * l := by nlinarith
      _ ≤ w0 * w1 := by nlinarith

theorem cmn_prod_hi (t0 t1 h w0 w1 : ℝ) (ht0 : 0 ≤ t0) (h1 : t0 ≤ w0) (h2 : w0 ≤ t1) (h3 : w1 ≤ h) :
    w0 * w1 ≤ max (t0 * h) (t1 * h) := by
  rcases le_total 0 h with hl | hl
  · calc w0 * w1 ≤ w0 * h := by nlinarith
      _ ≤ t1 * h := by nlinarith
      _ ≤ max (t0 * h) (t1 * h) := le_max_right _ _
  · calc w0 * w1 ≤ w0 * h := by nlinarith
      _ ≤ t0 * h := by nlinarith
      _ ≤ max (t0 * h) (t1 * h) := le_max_left _ _

theorem cmn_in_of (t0 t1 l0 h0 l1 h1 : ℝ) (w : Θ)
    (h : t0 ≤ w 0 ∧ w 0 ≤ t1 ∧ ![l0, l1] 0 ≤ w 1 ∧ w 1 ≤ ![h0, h1] 0 ∧ ![l0, l1] 1 ≤ w 2 ∧ w 2 ≤ ![h0, h1] 1) :
    ∀ k, ![t0, l0, l1] k ≤ w k ∧ w k ≤ ![t1, h0, h1] k := by
  intro k; fin_cases k <;> simp_all

theorem cmn_min_cast (a b : ℚ) : ((cmnMin a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rw [cmn_min_eq]; push_cast; rfl

theorem cmn_max_cast (a b : ℚ) : ((cmnMax a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rw [cmn_max_eq]; push_cast; rfl

theorem cmn_box_mem (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) (ht0 : 0 ≤ t0) (w : Θ)
    (hw : ∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) :
    cmFaceMap i s w ∈ cmBox (cmnR (cmnBox i s t0 t1 l0 h0 l1 h1).1) (cmnR (cmnBox i s t0 t1 l0 h0 l1 h1).2) := by
  have ht0' : (0 : ℝ) ≤ t0 := by exact_mod_cast ht0
  obtain ⟨a0, b0⟩ := hw 0
  obtain ⟨a1, b1⟩ := hw 1
  obtain ⟨a2, b2⟩ := hw 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at a0 b0 a1 b1 a2 b2
  intro k
  simp only [cmnBox, cmn_R_place, cmFaceMap]
  by_cases hk : k = i
  · simp only [hk, ite_true]
    cases s <;> simp [cmSg] <;> constructor <;> linarith
  · simp only [hk, ite_false]
    by_cases hk2 : k = cmOth i 0
    · simp only [hk2, ite_true, cmn_min_cast, cmn_max_cast]
      push_cast
      exact ⟨cmn_prod_lo _ _ _ _ _ ht0' a0 b0 a1, cmn_prod_hi _ _ _ _ _ ht0' a0 b0 b1⟩
    · simp only [hk2, ite_false, cmn_min_cast, cmn_max_cast]
      push_cast
      exact ⟨cmn_prod_lo _ _ _ _ _ ht0' a0 b0 a2, cmn_prod_hi _ _ _ _ _ ht0' a0 b0 b2⟩

theorem cmn_S_sound (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ) (ht0 : 0 ≤ t0) (n : ℕ) (L : List ℕ)
    (σ : ℚ) (r : List ℕ)
    (h : cmnVerS (cmnBox i s t0 t1 l0 h0 l1 h1).1 (cmnBox i s t0 t1 l0 h0 l1 h1).2 n (-1) L = some (σ, r))
    (w : Θ) (hw : ∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) :
    ‖cdG (cmFaceMap i s w)‖ ≤ (σ : ℝ) / 2 := by
  obtain ⟨p, ℓ, hp0, hpn, hpc, hps⟩ := cmn_verS_sound _ _ n (-1) L σ r h
  have hsup := cm_box_sup_pieces _ _ n p ℓ (by rw [hp0]; push_cast; ring) hpn hpc
  have := hsup _ (cmn_box_mem i s t0 t1 l0 h0 l1 h1 ht0 w hw)
  rw [hps] at this
  linarith

theorem cmn_FR_mid (i : Fin 3) (s : Bool) (a b c d : ℝ) :
    cmnFR i s ((a + c) / 2) ((b + d) / 2) = (1 - (1 / 2 : ℝ)) • cmnFR i s a b + (1 / 2 : ℝ) • cmnFR i s c d := by
  rw [cmn_FR_eq, cmn_FR_eq, cmn_FR_eq]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem cmn_skip_sound (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℚ)
    (h : cmnSkip i s t0 t1 l0 h0 l1 h1 = true) (w : Θ)
    (hw : ∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) :
    cmFaceMap i s w ∉ cmNear := by
  set Vm := cmnMax (cmnMax (cmnV (cmnFace i s l0 l1)) (cmnV (cmnFace i s l0 h1)))
    (cmnMax (cmnV (cmnFace i s h0 l1)) (cmnV (cmnFace i s h0 h1))) with hVm
  set Vc := cmnV (cmnFace i s ((l0 + h0) / 2) ((l1 + h1) / 2)) with hVc
  have hsk : 0 ≤ t0 ∧ (t1 * t1 * Vm ≤ 1521 / 2500 ∨ 6 < t0 * t0 * (2 * Vc - Vm)) := by
    simp only [cmnSkip, ← hVm, ← hVc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h
  obtain ⟨a0, b0⟩ := hw 0
  obtain ⟨a1, b1⟩ := hw 1
  obtain ⟨a2, b2⟩ := hw 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at a0 b0 a1 b1 a2 b2
  -- `cdV ∘ u` is at most `Vm` on the face rectangle
  have hcorner : ∀ v0 v1 : ℝ, (l0 : ℝ) ≤ v0 → v0 ≤ h0 → (l1 : ℝ) ≤ v1 → v1 ≤ h1 →
      cdV (cmnFR i s v0 v1) ≤ (Vm : ℝ) := by
    intro v0 v1 c1 c2 c3 c4
    have := cmn_corner (fun w => cdV (cmFaceMap i s w)) (cmn_CC_of_convex _ cmn_V_convex i s)
      ![1, (l0 : ℝ), (l1 : ℝ)] ![1, (h0 : ℝ), (h1 : ℝ)] (Vm : ℝ) ?_ ![1, v0, v1] ?_
    · simpa [cmnFR] using this
    · intro e
      show cdV (cmFaceMap i s _) ≤ _
      rw [cmn_faceMap_smul]
      have hV : ∀ b1 b2 : Bool, cmnV (cmnFace i s (if b1 then h0 else l0) (if b2 then h1 else l1)) ≤ Vm := by
        intro b1 b2
        rw [hVm]; simp only [cmn_max_eq]
        cases b1 <;> cases b2 <;> simp [le_max_iff]
      have hq : ((cmnV (cmnFace i s (if e 1 then h0 else l0) (if e 2 then h1 else l1)) : ℚ) : ℝ) ≤ (Vm : ℝ) := by
        exact_mod_cast hV (e 1) (e 2)
      rw [cmn_V_eq, cmn_face_R] at hq
      convert hq using 2
      cases e 0 <;> cases e 1 <;> cases e 2 <;> simp
    · intro k; fin_cases k <;> simp [c1, c2, c3, c4]
  have hy : cmFaceMap i s w = w 0 • cmnFR i s (w 1) (w 2) := cmn_faceMap_smul i s w
  have hV2 : cdV (cmFaceMap i s w) = w 0 ^ 2 * cdV (cmnFR i s (w 1) (w 2)) := by
    rw [hy]; simp only [cdV, Pi.smul_apply, smul_eq_mul]; ring
  have hu := hcorner (w 1) (w 2) a1 b1 a2 b2
  have hu0 := cmn_V_nonneg (cmnFR i s (w 1) (w 2))
  have ht0 : (0 : ℝ) ≤ t0 := by exact_mod_cast hsk.1
  intro hN
  obtain ⟨hN1, hN2⟩ := hN
  rcases hsk.2 with hc | hf
  · have hc' : (t1 : ℝ) * (t1 : ℝ) * (Vm : ℝ) ≤ 1521 / 2500 := by
      have := (Rat.cast_le (K := ℝ)).mpr hc
      push_cast at this; linarith
    have hw0 : w 0 ^ 2 ≤ (t1 : ℝ) ^ 2 := by nlinarith
    have : cdV (cmFaceMap i s w) ≤ (t1 : ℝ) * t1 * Vm := by
      rw [hV2]; nlinarith
    have hR : cdRc ^ 2 = 1521 / 2500 := by norm_num [cdRc]
    linarith
  · have hf' : 6 < (t0 : ℝ) * (t0 : ℝ) * (2 * (Vc : ℝ) - (Vm : ℝ)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hf
      push_cast at this; linarith
    -- reflection: `cdV u(v) ≥ 2 cdV u(v_c) - cdV u(2 v_c - v) ≥ 2 Vc - Vm`
    have hrefl : cdV (cmnFR i s (((l0 : ℝ) + h0) / 2) (((l1 : ℝ) + h1) / 2)) ≤
        (1 - (1 / 2 : ℝ)) * cdV (cmnFR i s (w 1) (w 2)) +
          (1 / 2 : ℝ) * cdV (cmnFR i s (l0 + h0 - w 1) (l1 + h1 - w 2)) := by
      have e := cmn_FR_mid i s (w 1) (w 2) (l0 + h0 - w 1) (l1 + h1 - w 2)
      have e2 : (w 1 + (↑l0 + ↑h0 - w 1)) / 2 = ((l0 : ℝ) + h0) / 2 := by ring
      have e3 : (w 2 + (↑l1 + ↑h1 - w 2)) / 2 = ((l1 : ℝ) + h1) / 2 := by ring
      rw [e2, e3] at e
      rw [e]
      exact cmn_V_convex _ _ _ (by norm_num) (by norm_num)
    have hVc' : (Vc : ℝ) = cdV (cmnFR i s (((l0 : ℝ) + h0) / 2) (((l1 : ℝ) + h1) / 2)) := by
      rw [hVc, cmn_V_eq, cmn_face_R]; push_cast; ring_nf
    have hr2 := hcorner (l0 + h0 - w 1) (l1 + h1 - w 2) (by linarith) (by linarith) (by linarith) (by linarith)
    have hlow : 2 * (Vc : ℝ) - Vm ≤ cdV (cmnFR i s (w 1) (w 2)) := by
      rw [hVc']; linarith
    have hpos : 0 < 2 * (Vc : ℝ) - Vm := by
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith [mul_nonneg ht0 ht0]
    have hw0 : (t0 : ℝ) ^ 2 ≤ w 0 ^ 2 := by nlinarith
    have : (t0 : ℝ) * t0 * (2 * Vc - Vm) ≤ cdV (cmFaceMap i s w) := by
      rw [hV2]; nlinarith
    have h6 : cmV1 = 6 := rfl
    linarith

/-! ### Leaf integrals and the tree walk -/

theorem cmn_leaf_int (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 : ℝ) (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hl0 : -1 ≤ l0) (hlh0 : l0 ≤ h0) (hh0 : h0 ≤ 1) (hl1 : -1 ≤ l1) (_hlh1 : l1 ≤ h1) (hh1 : h1 ≤ 1)
    (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ w : Θ, (∀ k, ![t0, l0, l1] k ≤ w k ∧ w k ≤ ![t1, h0, h1] k) → ‖cdG (cmFaceMap i s w)‖ ^ 2 ≤ W)
    (m : ℕ) :
    ∫⁻ y in cmNear ∩ cmCell i s t0 t1 ![l0, l1] ![h0, h1], cmF (2 * m) y ≤
      ENNReal.ofReal (t1 ^ 2 * (t1 - t0) * (h0 - l0) * (h1 - l1) * W ^ m) := by
  set A : Set Θ := {w | t0 ≤ w 0 ∧ w 0 ≤ t1 ∧ ![l0, l1] 0 ≤ w 1 ∧ w 1 ≤ ![h0, h1] 0 ∧
    ![l0, l1] 1 ≤ w 2 ∧ w 2 ≤ ![h0, h1] 1} with hA
  have hAI : A = Set.Icc ![t0, l0, l1] ![t1, h0, h1] := by
    ext w
    simp only [hA, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp_all
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1 0, by simpa using h2 0, by simpa using h1 1, by simpa using h2 1,
        by simpa using h1 2, by simpa using h2 2⟩
  have hAm : MeasurableSet A := by rw [hAI]; exact measurableSet_Icc
  have hAD : A ⊆ cmFaceDom := by
    intro w hw
    simp only [hA, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    obtain ⟨a, b, c, d, e, f⟩ := hw
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hcell : cmCell i s t0 t1 ![l0, l1] ![h0, h1] = cmFaceMap i s '' A := rfl
  have hpt : ∀ w ∈ A, ENNReal.ofReal (w 0 ^ 2) * cmF (2 * m) (cmFaceMap i s w) ≤
      ENNReal.ofReal (t1 ^ 2 * W ^ m) := by
    intro w hw
    have hw' := cmn_in_of t0 t1 l0 h0 l1 h1 w hw
    have hG := hW w hw'
    obtain ⟨a, b, -⟩ := hw
    have e : (‖cdG (cmFaceMap i s w)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖cdG (cmFaceMap i s w)‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    unfold cmF
    rw [e, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖cdG (cmFaceMap i s w)‖ ^ (2 * m) ≤ W ^ m := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hG m
    have h2 : w 0 ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ (by linarith) b 2
    exact mul_le_mul h2 h1 (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hvol : volume A = ENNReal.ofReal ((t1 - t0) * (h0 - l0) * (h1 - l1)) := by
    rw [hAI, Real.volume_Icc_pi, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [ENNReal.ofReal_mul (by nlinarith), ENNReal.ofReal_mul (by linarith)]
  calc ∫⁻ y in cmNear ∩ cmCell i s t0 t1 ![l0, l1] ![h0, h1], cmF (2 * m) y
      ≤ ∫⁻ y in cmCell i s t0 t1 ![l0, l1] ![h0, h1], cmF (2 * m) y :=
        lintegral_mono_set Set.inter_subset_right
    _ = ∫⁻ w in A, ENNReal.ofReal (w 0 ^ 2) * cmF (2 * m) (cmFaceMap i s w) := by
        rw [hcell, cm_polar i s A hAm hAD]
    _ ≤ ∫⁻ w in A, ENNReal.ofReal (t1 ^ 2 * W ^ m) := setLIntegral_mono' hAm hpt
    _ = ENNReal.ofReal (t1 ^ 2 * (t1 - t0) * (h0 - l0) * (h1 - l1) * W ^ m) := by
        rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem cmn_rd (W : ℚ) : W ≤ cmnRd W ∧ 0 ≤ cmnRd W := by
  unfold cmnRd
  have h := Int.lt_floor_add_one (cmnMax W 0 * 4294967296)
  have hm := cmn_max_ge W 0
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    push_cast
    linarith
  · apply div_nonneg _ (by norm_num)
    push_cast
    linarith

theorem cmn_leafVal_sound (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 W : ℚ)
    (hok : cmnLeafOK t0 t1 l0 h0 l1 h1 = true)
    (hW : ∀ w : Θ, (∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) →
      ‖cdG (cmFaceMap i s w)‖ ^ 2 ≤ (W : ℝ)) :
    0 ≤ (cmnLeafVal t0 t1 l0 h0 l1 h1 W).1 ∧ 0 ≤ (cmnLeafVal t0 t1 l0 h0 l1 h1 W).2 ∧
    ∫⁻ y in cmNear ∩ cmCell i s (t0 : ℝ) (t1 : ℝ) ![(l0 : ℝ), (l1 : ℝ)] ![(h0 : ℝ), (h1 : ℝ)], cmF 20 y ≤
      ENNReal.ofReal ((cmnLeafVal t0 t1 l0 h0 l1 h1 W).1 : ℝ) ∧
    ∫⁻ y in cmNear ∩ cmCell i s (t0 : ℝ) (t1 : ℝ) ![(l0 : ℝ), (l1 : ℝ)] ![(h0 : ℝ), (h1 : ℝ)], cmF 32 y ≤
      ENNReal.ofReal ((cmnLeafVal t0 t1 l0 h0 l1 h1 W).2 : ℝ) := by
  simp only [cmnLeafOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hok
  obtain ⟨hr1, hr2⟩ := cmn_rd W
  have hv : 0 ≤ t1 * t1 * (t1 - t0) * (h0 - l0) * (h1 - l1) := by
    have : 0 ≤ t1 * t1 := mul_self_nonneg _
    have b1 : 0 ≤ t1 - t0 := by linarith
    have b2 : 0 ≤ h0 - l0 := by linarith
    have b3 : 0 ≤ h1 - l1 := by linarith
    positivity
  have hW' : ∀ w : Θ, (∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) →
      ‖cdG (cmFaceMap i s w)‖ ^ 2 ≤ ((cmnRd W : ℚ) : ℝ) := by
    intro w hw
    have := hW w hw
    have : (W : ℝ) ≤ ((cmnRd W : ℚ) : ℝ) := by exact_mod_cast hr1
    linarith
  have hr2' : (0 : ℝ) ≤ ((cmnRd W : ℚ) : ℝ) := by exact_mod_cast hr2
  have c1 : (0 : ℝ) < t0 := by exact_mod_cast a1
  have c2 : (t0 : ℝ) ≤ t1 := by exact_mod_cast a2
  have c3 : (-1 : ℝ) ≤ l0 := by exact_mod_cast a3
  have c4 : (l0 : ℝ) ≤ h0 := by exact_mod_cast a4
  have c5 : (h0 : ℝ) ≤ 1 := by exact_mod_cast a5
  have c6 : (-1 : ℝ) ≤ l1 := by exact_mod_cast a6
  have c7 : (l1 : ℝ) ≤ h1 := by exact_mod_cast a7
  have c8 : (h1 : ℝ) ≤ 1 := by exact_mod_cast a8
  have I20 := cmn_leaf_int i s t0 t1 l0 h0 l1 h1 c1 c2 c3 c4 c5 c6 c7 c8 _ hr2' hW' 10
  have I32 := cmn_leaf_int i s t0 t1 l0 h0 l1 h1 c1 c2 c3 c4 c5 c6 c7 c8 _ hr2' hW' 16
  simp only [cmnLeafVal]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · convert I20 using 2; push_cast; ring
  · convert I32 using 2; push_cast; ring

theorem cmn_I_split (C C1 C2 : Set Θ) (hC : C ⊆ C1 ∪ C2) (n : ℕ) :
    ∫⁻ y in cmNear ∩ C, cmF n y ≤ (∫⁻ y in cmNear ∩ C1, cmF n y) + ∫⁻ y in cmNear ∩ C2, cmF n y := by
  have hsub : cmNear ∩ C ⊆ (cmNear ∩ C1) ∪ (cmNear ∩ C2) := by
    rintro y ⟨hN, hy⟩
    rcases hC hy with h | h
    · exact Or.inl ⟨hN, h⟩
    · exact Or.inr ⟨hN, h⟩
  exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)

theorem cmn_cell_split_v0 (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 m : ℝ) :
    cmCell i s t0 t1 ![l0, l1] ![h0, h1] ⊆
      cmCell i s t0 t1 ![l0, l1] ![m, h1] ∪ cmCell i s t0 t1 ![m, l1] ![h0, h1] := by
  rintro y ⟨w, hw, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw
  obtain ⟨a, b, c, d, e, f⟩ := hw
  rcases le_total (w 1) m with hm | hm
  · left; exact ⟨w, ⟨a, b, c, hm, e, f⟩, rfl⟩
  · right; exact ⟨w, ⟨a, b, hm, d, e, f⟩, rfl⟩

theorem cmn_cell_split_v1 (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 m : ℝ) :
    cmCell i s t0 t1 ![l0, l1] ![h0, h1] ⊆
      cmCell i s t0 t1 ![l0, l1] ![h0, m] ∪ cmCell i s t0 t1 ![l0, m] ![h0, h1] := by
  rintro y ⟨w, hw, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw
  obtain ⟨a, b, c, d, e, f⟩ := hw
  rcases le_total (w 2) m with hm | hm
  · left; exact ⟨w, ⟨a, b, c, d, e, hm⟩, rfl⟩
  · right; exact ⟨w, ⟨a, b, c, d, hm, f⟩, rfl⟩

theorem cmn_cell_split_t (i : Fin 3) (s : Bool) (t0 t1 l0 h0 l1 h1 m : ℝ) :
    cmCell i s t0 t1 ![l0, l1] ![h0, h1] ⊆
      cmCell i s t0 m ![l0, l1] ![h0, h1] ∪ cmCell i s m t1 ![l0, l1] ![h0, h1] := by
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨a, b, c, d, e, f⟩ := hw
  rcases le_total (w 0) m with hm | hm
  · left; exact ⟨w, ⟨a, hm, c, d, e, f⟩, rfl⟩
  · right; exact ⟨w, ⟨hm, b, c, d, e, f⟩, rfl⟩

/-- The near integral over the (rational) cone cell. -/
def cmnI (i : Fin 3) (s : Bool) (n : ℕ) (t0 t1 l0 h0 l1 h1 : ℚ) : ℝ≥0∞ :=
  ∫⁻ y in cmNear ∩ cmCell i s (t0 : ℝ) (t1 : ℝ) ![(l0 : ℝ), (l1 : ℝ)] ![(h0 : ℝ), (h1 : ℝ)], cmF n y

theorem cmn_add_bound (x1 x2 : ℝ≥0∞) (a1 a2 : ℚ) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (e1 : x1 ≤ ENNReal.ofReal (a1 : ℝ)) (e2 : x2 ≤ ENNReal.ofReal (a2 : ℝ)) :
    x1 + x2 ≤ ENNReal.ofReal ((a1 + a2 : ℚ) : ℝ) := by
  have h1' : (0 : ℝ) ≤ a1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ a2 := by exact_mod_cast h2
  push_cast
  rw [ENNReal.ofReal_add h1' h2']
  exact add_le_add e1 e2

theorem cmn_walk_sound (i : Fin 3) (s : Bool) : ∀ (f : ℕ) (t0 t1 l0 h0 l1 h1 : ℚ) (c : List ℕ) (a b : ℚ)
    (r : List ℕ), cmnWalk i s f t0 t1 l0 h0 l1 h1 c = some (a, b, r) →
    0 ≤ a ∧ 0 ≤ b ∧ cmnI i s 20 t0 t1 l0 h0 l1 h1 ≤ ENNReal.ofReal (a : ℝ) ∧
      cmnI i s 32 t0 t1 l0 h0 l1 h1 ≤ ENNReal.ofReal (b : ℝ) := by
  intro f
  induction f with
  | zero => intro t0 t1 l0 h0 l1 h1 c a b r h; simp [cmnWalk] at h
  | succ f ih =>
    intro t0 t1 l0 h0 l1 h1 c a b r h
    rcases c with _ | ⟨c, rest⟩
    · simp [cmnWalk] at h
    simp only [cmnWalk] at h
    by_cases hc0 : c = 0
    · -- skip leaf
      simp only [hc0, ite_true] at h
      split_ifs at h with hsk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      have hE : ∀ n, cmnI i s n t0 t1 l0 h0 l1 h1 = 0 := by
        intro n
        have : cmNear ∩ cmCell i s (t0 : ℝ) (t1 : ℝ) ![(l0 : ℝ), (l1 : ℝ)] ![(h0 : ℝ), (h1 : ℝ)] = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro y ⟨hN, w, hw, rfl⟩
          exact cmn_skip_sound i s t0 t1 l0 h0 l1 h1 hsk w (cmn_in_of _ _ _ _ _ _ w hw) hN
        unfold cmnI; rw [this]; simp
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> simp [hE]
    simp only [hc0, ite_false] at h
    by_cases hc1 : c = 1
    · simp only [hc1, ite_true] at h
      cases hA : cmnWalk i s f t0 t1 l0 ((l0 + h0) / 2) l1 h1 rest with
      | none => rw [hA] at h; simp at h
      | some v1 =>
        obtain ⟨a1, b1, r1⟩ := v1
        rw [hA] at h
        dsimp only at h
        cases hB : cmnWalk i s f t0 t1 ((l0 + h0) / 2) h0 l1 h1 r1 with
        | none => rw [hB] at h; simp at h
        | some v2 =>
          obtain ⟨a2, b2, r2⟩ := v2
          rw [hB] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          obtain ⟨p1, q1, I1, J1⟩ := ih _ _ _ _ _ _ _ _ _ _ hA
          obtain ⟨p2, q2, I2, J2⟩ := ih _ _ _ _ _ _ _ _ _ _ hB
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · refine (cmn_I_split _ _ _ (cmn_cell_split_v0 i s _ _ _ _ _ _ (((l0 + h0) / 2 : ℚ) : ℝ)) 20).trans ?_
            exact cmn_add_bound _ _ _ _ p1 p2 I1 I2
          · refine (cmn_I_split _ _ _ (cmn_cell_split_v0 i s _ _ _ _ _ _ (((l0 + h0) / 2 : ℚ) : ℝ)) 32).trans ?_
            exact cmn_add_bound _ _ _ _ q1 q2 J1 J2
    simp only [hc1, ite_false] at h
    by_cases hc2 : c = 2
    · simp only [hc2, ite_true] at h
      cases hA : cmnWalk i s f t0 t1 l0 h0 l1 ((l1 + h1) / 2) rest with
      | none => rw [hA] at h; simp at h
      | some v1 =>
        obtain ⟨a1, b1, r1⟩ := v1
        rw [hA] at h
        dsimp only at h
        cases hB : cmnWalk i s f t0 t1 l0 h0 ((l1 + h1) / 2) h1 r1 with
        | none => rw [hB] at h; simp at h
        | some v2 =>
          obtain ⟨a2, b2, r2⟩ := v2
          rw [hB] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          obtain ⟨p1, q1, I1, J1⟩ := ih _ _ _ _ _ _ _ _ _ _ hA
          obtain ⟨p2, q2, I2, J2⟩ := ih _ _ _ _ _ _ _ _ _ _ hB
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · refine (cmn_I_split _ _ _ (cmn_cell_split_v1 i s _ _ _ _ _ _ (((l1 + h1) / 2 : ℚ) : ℝ)) 20).trans ?_
            exact cmn_add_bound _ _ _ _ p1 p2 I1 I2
          · refine (cmn_I_split _ _ _ (cmn_cell_split_v1 i s _ _ _ _ _ _ (((l1 + h1) / 2 : ℚ) : ℝ)) 32).trans ?_
            exact cmn_add_bound _ _ _ _ q1 q2 J1 J2
    simp only [hc2, ite_false] at h
    by_cases hc3 : c = 3
    · simp only [hc3, ite_true] at h
      cases hA : cmnWalk i s f t0 ((t0 + t1) / 2) l0 h0 l1 h1 rest with
      | none => rw [hA] at h; simp at h
      | some v1 =>
        obtain ⟨a1, b1, r1⟩ := v1
        rw [hA] at h
        dsimp only at h
        cases hB : cmnWalk i s f ((t0 + t1) / 2) t1 l0 h0 l1 h1 r1 with
        | none => rw [hB] at h; simp at h
        | some v2 =>
          obtain ⟨a2, b2, r2⟩ := v2
          rw [hB] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          obtain ⟨p1, q1, I1, J1⟩ := ih _ _ _ _ _ _ _ _ _ _ hA
          obtain ⟨p2, q2, I2, J2⟩ := ih _ _ _ _ _ _ _ _ _ _ hB
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · refine (cmn_I_split _ _ _ (cmn_cell_split_t i s _ _ _ _ _ _ (((t0 + t1) / 2 : ℚ) : ℝ)) 20).trans ?_
            exact cmn_add_bound _ _ _ _ p1 p2 I1 I2
          · refine (cmn_I_split _ _ _ (cmn_cell_split_t i s _ _ _ _ _ _ (((t0 + t1) / 2 : ℚ) : ℝ)) 32).trans ?_
            exact cmn_add_bound _ _ _ _ q1 q2 J1 J2
    simp only [hc3, ite_false] at h
    by_cases hok : cmnLeafOK t0 t1 l0 h0 l1 h1 = true
    swap
    · simp [hok] at h
    simp only [hok, ↓reduceIte] at h
    by_cases hc4 : c = 4
    · -- (P) leaf
      simp only [hc4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact cmn_leafVal_sound i s t0 t1 l0 h0 l1 h1 _ hok
        (fun w hw => cmn_Wp_sound i s t0 t1 l0 h0 l1 h1 w hw)
    simp only [hc4, ↓reduceIte] at h
    by_cases hc56 : c = 5 ∨ c = 6
    swap
    · simp [hc56] at h
    simp only [hc56, ↓reduceIte] at h
    -- (S) or min leaf
    have ht0 : 0 ≤ t0 := by
      simp only [cmnLeafOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact le_of_lt hok.1.1.1.1.1.1.1
    rcases rest with _ | ⟨n, rest'⟩
    · simp at h
    simp only at h
    cases hV : cmnVerS (cmnBox i s t0 t1 l0 h0 l1 h1).1 (cmnBox i s t0 t1 l0 h0 l1 h1).2 n (-1) rest' with
    | none => rw [hV] at h; simp at h
    | some v =>
      obtain ⟨σ, r''⟩ := v
      rw [hV] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      have hS : ∀ w : Θ, (∀ k, ![(t0 : ℝ), (l0 : ℝ), (l1 : ℝ)] k ≤ w k ∧ w k ≤ ![(t1 : ℝ), (h0 : ℝ), (h1 : ℝ)] k) →
          ‖cdG (cmFaceMap i s w)‖ ^ 2 ≤ ((σ * σ / 4 : ℚ) : ℝ) := by
        intro w hw
        have h1 := cmn_S_sound i s t0 t1 l0 h0 l1 h1 ht0 n rest' σ r'' hV w hw
        have h0 := norm_nonneg (cdG (cmFaceMap i s w))
        push_cast
        nlinarith
      apply cmn_leafVal_sound i s t0 t1 l0 h0 l1 h1 _ hok
      intro w hw
      split_ifs
      · exact hS w hw
      · rw [cmn_min_cast]
        exact le_min (hS w hw) (cmn_Wp_sound i s t0 t1 l0 h0 l1 h1 w hw)

theorem cm_chk_near_sound (i : Fin 3) (s : Bool) (K : ℕ) (t0 t1 : ℕ) (lo hi : Fin 2 → ℤ) (cert : List ℕ)
    (S20 S32 : ℕ) (h : cmChkNear i s K t0 t1 lo hi cert S20 S32 = true) :
    (∫⁻ y in cmNear ∩ cmCell i s ((t0 : ℝ) / 2 ^ K) ((t1 : ℝ) / 2 ^ K) (fun j => (lo j : ℝ) / 2 ^ K)
        (fun j => (hi j : ℝ) / 2 ^ K), cmF 20 y ≤ ENNReal.ofReal ((S20 : ℝ) / 2 ^ K)) ∧
      ∫⁻ y in cmNear ∩ cmCell i s ((t0 : ℝ) / 2 ^ K) ((t1 : ℝ) / 2 ^ K) (fun j => (lo j : ℝ) / 2 ^ K)
        (fun j => (hi j : ℝ) / 2 ^ K), cmF 32 y ≤ ENNReal.ofReal ((S32 : ℝ) / 2 ^ K) := by
  unfold cmChkNear at h
  cases hw : cmnWalk i s 200 ((t0 : ℚ) / 2 ^ K) ((t1 : ℚ) / 2 ^ K) ((lo 0 : ℚ) / 2 ^ K) ((hi 0 : ℚ) / 2 ^ K)
      ((lo 1 : ℚ) / 2 ^ K) ((hi 1 : ℚ) / 2 ^ K) cert with
  | none => rw [hw] at h; simp at h
  | some v =>
    obtain ⟨a, b, r⟩ := v
    rw [hw] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨-, -, I20, I32⟩ := cmn_walk_sound i s _ _ _ _ _ _ _ _ _ _ _ hw
    have et0 : (((t0 : ℚ) / 2 ^ K : ℚ) : ℝ) = (t0 : ℝ) / 2 ^ K := by push_cast; ring
    have et1 : (((t1 : ℚ) / 2 ^ K : ℚ) : ℝ) = (t1 : ℝ) / 2 ^ K := by push_cast; ring
    have elo : ![(((lo 0 : ℚ) / 2 ^ K : ℚ) : ℝ), (((lo 1 : ℚ) / 2 ^ K : ℚ) : ℝ)] = fun j => (lo j : ℝ) / 2 ^ K := by
      funext j; fin_cases j <;> simp
    have ehi : ![(((hi 0 : ℚ) / 2 ^ K : ℚ) : ℝ), (((hi 1 : ℚ) / 2 ^ K : ℚ) : ℝ)] = fun j => (hi j : ℝ) / 2 ^ K := by
      funext j; fin_cases j <;> simp
    unfold cmnI at I20 I32
    rw [et0, et1, elo, ehi] at I20 I32
    have ha' : (a : ℝ) ≤ (S20 : ℝ) / 2 ^ K := by
      have := (Rat.cast_le (K := ℝ)).mpr ha
      push_cast at this; exact this
    have hb' : (b : ℝ) ≤ (S32 : ℝ) / 2 ^ K := by
      have := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast at this; exact this
    exact ⟨I20.trans (ENNReal.ofReal_le_ofReal ha'), I32.trans (ENNReal.ofReal_le_ofReal hb')⟩

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjBox
import GwPaper.CjPiece
import GwPaper.CjP16
import GwPaper.CjMomEval

/-!
# CjChkCode: the kernel checker for the sup certificate and its soundness (package)

The BODY of `cjChkSup` is NOT frozen (the skeleton placeholder `false` was sound but useless). The implemented body is
`false || cjchkRec d ⟨K, lo 0, lo 1, lo 2, hi 0, hi 1, hi 2⟩` (the leading `false ||` is definitionally neutral; it
keeps the skeleton text of the definition as a prefix). `cj_chk_sup_sound` is the frozen statement.
Leaves (`CjSupSlab*`): `cj_chk_sup_sound K lo hi d (by decide +kernel)`.

## Checker (`cjchkRec`, integers only, exact)
A box is `CjchkBox = ⟨K, a0, b0, c0, a1, b1, c1⟩` = `[a0, a1] × [b0, b1] × [c0, c1] / 2^K`. Recursion on the depth `d`
(`Nat.rec`): `leaf x || (d > 0 && rec kid1 && rec kid2)`, the kids halve the side with the largest Lipschitz weight
`6Δa : 4Δb : 3Δc` (scale `K+1`, corners doubled). `leaf x = inner || (far && lemS) || p16`:
* `cjchkInner`: `cdV ≤ 8613/10000` at the 8 vertices (`cj_box_inner`).
* `cjchkLemS` (Lemma S, BOX-UNIFORM, no Lipschitz loss): an untrusted proposal (`cjchkPropose`: bisection for the
  roots of `φ'` at the centre, brackets around them / around the inflection points of the whole box / at `±1` when
  `φ'(±1)` may vanish on the box, widths from the spread of `φ'` over the box) returns pieces `(V2, L, t)` (scale
  `N = 4096`); `cjchkChain` re-checks every piece for ALL points of the box: the six piece types of `CjPieceOK`
  (`t = 0` trivial, `1..4` monotone with 2-sublevel, `5, 6` root type). Conditions are linear in `y = (a, b, c)`, so
  `φ' > 0` on box × piece reduces to two exact quadratic-positivity tests in `v` (vertices `(a0, b0, c0)`,
  `(a0, b1, c0)`; `cjchkPosQ`), `φ''` signs to linear tests at the piece ends, the sublevel condition to the minimum
  of a linear form over the box (`cjchkMinLin`). Accept if `Σ L ≤ 7045` (`½ Σ ℓ ≤ 7045/8192 < 43/50`). Soundness:
  `cj_piece_bound` piece by piece and `intervalIntegral.integral_add_adjacent_intervals` along the chain.
  Lemma S is only tried if `cdV(centre) ≥ 1` (`cjchkFar`, a cost filter).
* `cjchkP16`: `cjP16(m) ≤ U²` at the centre `m` with `U = 43/50 - (Δa/4 + Δb/6 + Δc/8)` (`cj_box_center`,
  `cj_normSq_le_P16`), tried when `cdV(m) ≤ 6`. `cjP16(m)` is evaluated exactly: the coefficients of
  `(A + B X + C X²)^k` (integer lists, one fused pass per factor, `cjchkGo`) give `M_k = LC 2^{Qk} cjm_k(m)`
  (`cj_m_eval`, `φ = X (A + B X + C X²)`, weights `cjchkWL`, `LC = lcm(1,3,…,49)`), then
  `cjchkPval = 16! LC² 2^{16Q} cjP16(m)` from the binomial sums (Pascal rows `cjchkRow`).

## Python mirror and measured costs
An exact Python mirror reproduces the checker exactly (checked against `#eval`
on 360 boxes) and prints node counts and the minimal depth per slab (argument `K`), e.g. slab 0: 293 nodes,
`d = 12`; slab 9: 477 nodes, `d = 17`; slab 17: 149 nodes, `d = 13`; all 18 slabs succeed (≤ 529 nodes).
Kernel (2026-12-23): about 50 ms per Lemma-S node, 150-200 ms per `P16` evaluation. Memory is per
declaration: slab 17 in one `decide +kernel` ≈ 9 s / ≈ 2 GB; slab 0 ≈ 24 s / ≈ 3.3 GB; slab 9 in one declaration is
killed by the 6 GB cap. Its mode `plan K [BUDGET]` cuts a slab along the checker's own tree into parts of
at most BUDGET cost units (default 1000 ≈ 3.5 GB) and prints the Lean text (`cjchkPath`, `cj_chk_good_of_rec`,
`cj_chk_good_split`, `cj_chk_cert_of_good`; see the API section). Tested on slab 9: 9 parts, 62 s, all within the cap;
the frozen slab statement then follows by `convert h using 1 <;> (funext i; fin_cases i <;> norm_num)`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr
/-! ## The integer kernel checker (definitions) -/

/-- A box `[a0, a1] × [b0, b1] × [c0, c1]` at scale `2^K` (integer corners). -/
structure CjchkBox where
  K : ℕ
  a0 : ℤ
  b0 : ℤ
  c0 : ℤ
  a1 : ℤ
  b1 : ℤ
  c1 : ℤ

/-- `2^K N² φ'_{(A,B,C)/2^K}(V/N)` with `N = 4096`. -/
def cjchkDN (A B C V : ℤ) : ℤ := A * 16777216 + 2 * B * 4096 * V + 3 * C * V * V

/-- `2^K N φ''_{(·,B,C)/2^K}(V/N)`. -/
def cjchkDD (B C V : ℤ) : ℤ := 2 * B * 4096 + 6 * C * V

/-- Exact test `c0 + c1 v + c2 v² > 0` for all real `v ∈ [V1, V2]`. -/
def cjchkPosQ (c0 c1 c2 V1 V2 : ℤ) : Bool :=
  decide (0 < c0 + c1 * V1 + c2 * V1 * V1) && decide (0 < c0 + c1 * V2 + c2 * V2 * V2) &&
    (decide (c2 ≤ 0) || decide (0 ≤ 2 * c2 * V1 + c1) || decide (2 * c2 * V2 + c1 ≤ 0) ||
      decide (c1 * c1 < 4 * c0 * c2))

/-- `φ' > 0` on the box and on `[V1/N, V2/N]`. -/
def cjchkDpos (x : CjchkBox) (V1 V2 : ℤ) : Bool :=
  cjchkPosQ (x.a0 * 16777216) (2 * x.b0 * 4096) (3 * x.c0) V1 V2 &&
    cjchkPosQ (x.a0 * 16777216) (2 * x.b1 * 4096) (3 * x.c0) V1 V2

/-- `φ' < 0` on the box and on `[V1/N, V2/N]`. -/
def cjchkDneg (x : CjchkBox) (V1 V2 : ℤ) : Bool :=
  cjchkPosQ (-(x.a1 * 16777216)) (-(2 * x.b1 * 4096)) (-(3 * x.c1)) V1 V2 &&
    cjchkPosQ (-(x.a1 * 16777216)) (-(2 * x.b0 * 4096)) (-(3 * x.c1)) V1 V2

/-- `φ'' ≥ 0` on the box and on `[V1/N, V2/N]`. -/
def cjchkDDpos (x : CjchkBox) (V1 V2 : ℤ) : Bool :=
  decide (0 ≤ cjchkDD x.b0 x.c0 V1) && decide (0 ≤ cjchkDD x.b0 x.c0 V2) &&
    decide (0 ≤ cjchkDD x.b0 x.c1 V1) && decide (0 ≤ cjchkDD x.b0 x.c1 V2)

/-- `φ'' ≤ 0` on the box and on `[V1/N, V2/N]`. -/
def cjchkDDneg (x : CjchkBox) (V1 V2 : ℤ) : Bool :=
  decide (cjchkDD x.b1 x.c1 V1 ≤ 0) && decide (cjchkDD x.b1 x.c1 V2 ≤ 0) &&
    decide (cjchkDD x.b1 x.c0 V1 ≤ 0) && decide (cjchkDD x.b1 x.c0 V2 ≤ 0)

/-- Minimum over the box of `kA a + kB b + kC c` (scale `2^K`). -/
def cjchkMinLin (x : CjchkBox) (kA kB kC : ℤ) : ℤ :=
  min (kA * x.a0) (kA * x.a1) + min (kB * x.b0) (kB * x.b1) + min (kC * x.c0) (kC * x.c1)

/-- `2^K` as an integer. -/
def cjchkS (x : CjchkBox) : ℤ := ((2 ^ x.K : ℕ) : ℤ)

/-- `2 ≤ φ(W2/N) - φ(W1/N)` (or `2 ≤ φ(W1/N) - φ(W2/N)` if `neg`) on the whole box. -/
def cjchkSub (x : CjchkBox) (W1 W2 : ℤ) (neg : Bool) : Bool :=
  let kA := 16777216 * (W2 - W1)
  let kB := 4096 * (W2 * W2 - W1 * W1)
  let kC := W2 * W2 * W2 - W1 * W1 * W1
  decide (2 * cjchkS x * 68719476736 ≤
    (if neg then cjchkMinLin x (-kA) (-kB) (-kC) else cjchkMinLin x kA kB kC))

/-- Monotonicity conditions of the piece types `1..4`. -/
def cjchkMono (x : CjchkBox) (t : ℕ) (V1 V2 : ℤ) : Bool :=
  if t = 1 then cjchkDpos x V1 V2 && cjchkDDpos x V1 V2
  else if t = 2 then cjchkDneg x V1 V2 && cjchkDDneg x V1 V2
  else if t = 3 then cjchkDpos x V1 V2 && cjchkDDneg x V1 V2
  else cjchkDneg x V1 V2 && cjchkDDpos x V1 V2

/-- Sublevel conditions of the piece types `1..4`. -/
def cjchkSubT (x : CjchkBox) (t : ℕ) (V1 V2 L : ℤ) : Bool :=
  if t = 1 then cjchkSub x V1 (V1 + L) false
  else if t = 2 then cjchkSub x V1 (V1 + L) true
  else if t = 3 then cjchkSub x (V2 - L) V2 false
  else cjchkSub x (V2 - L) V2 true

/-- Lower bound of `2^K N φ''` on box × piece (positive orientation). -/
def cjchkLamP (x : CjchkBox) (V1 V2 : ℤ) : ℤ :=
  min (min (cjchkDD x.b0 x.c0 V1) (cjchkDD x.b0 x.c0 V2)) (min (cjchkDD x.b0 x.c1 V1) (cjchkDD x.b0 x.c1 V2))

/-- Lower bound of `-2^K N φ''` on box × piece (negative orientation). -/
def cjchkLamN (x : CjchkBox) (V1 V2 : ℤ) : ℤ :=
  min (min (-cjchkDD x.b1 x.c1 V1) (-cjchkDD x.b1 x.c1 V2)) (min (-cjchkDD x.b1 x.c0 V1) (-cjchkDD x.b1 x.c0 V2))

/-- `16 · 2^K N³`. -/
def cjchkTgt (x : CjchkBox) : ℤ := 16 * cjchkS x * 68719476736

/-- The piece `[V1/N, V2/N]` with bound `L/N` and type `t` is a `CjPieceOK` piece at every point of the box. -/
def cjchkPiece (x : CjchkBox) (V1 V2 L : ℤ) (t : ℕ) : Bool :=
  decide (V1 ≤ V2) && decide (0 ≤ L) &&
    (if t = 0 then decide (V2 - V1 ≤ L)
     else if t ≤ 4 then cjchkMono x t V1 V2 && cjchkSubT x t V1 V2 L
     else
       let lam := if t = 5 then cjchkLamP x V1 V2 else cjchkLamN x V1 V2
       decide (0 < lam) && decide (cjchkTgt x ≤ lam * L * L))

/-- A chain of pieces from `S/N` to `1` with total bound at most `B/N`. -/
def cjchkChain (x : CjchkBox) (l : List (ℤ × ℤ × ℕ)) : ℤ → ℤ → Bool :=
  List.rec (motive := fun _ => ℤ → ℤ → Bool) (fun S B => decide (S = 4096) && decide (0 ≤ B))
    (fun p _ ih S B => cjchkPiece x S p.1 p.2.1 p.2.2 && ih p.1 (B - p.2.1)) l

/-! ### Untrusted proposal of the pieces (its output is re-checked by `cjchkChain`) -/

/-- Bisection keeping `p hi` (untrusted). -/
def cjchkBis (p : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ :=
  Nat.rec (motive := fun _ => ℤ → ℤ → ℤ) (fun _ hi => hi)
    (fun _ ih lo hi => let mid := (lo + hi) / 2; if p mid then ih lo mid else ih mid hi)

/-- Root bisection of `f` keeping the sign `pos` at `lo` (untrusted). -/
def cjchkRootBis (f : ℤ → ℤ) (pos : Bool) : ℕ → ℤ → ℤ → ℤ :=
  Nat.rec (motive := fun _ => ℤ → ℤ → ℤ) (fun lo _ => lo)
    (fun _ ih lo hi => let mid := (lo + hi) / 2; if decide (0 < f mid) = pos then ih mid hi else ih lo mid)

/-- A sign change of `f` on `[l, r]`, located by bisection (untrusted). -/
def cjchkFindRoot (f : ℤ → ℤ) (l r : ℤ) : Option ℤ :=
  let fl := f l
  let fr := f r
  if (decide (fl < 0) && decide (0 < fr)) || (decide (0 < fl) && decide (fr < 0)) then
    some (cjchkRootBis f (decide (0 < fl)) 14 l r)
  else none

def cjchkAbs (z : ℤ) : ℤ := if z < 0 then -z else z

/-- Interval of the inflection points `-b/(3c)` (scale `N`) for `b ≥ b0 ≥ 0`, `c ≥ c0 ≥ 0`, `c1 > 0`. -/
def cjchkInflBr (b0 c0 b1 c1 : ℤ) : ℤ × ℤ :=
  (if c0 = 0 then -4096 else (-b1 * 4096) / (3 * c0) - 1, -((b0 * 4096) / (3 * c1)) + 1)

/-- Pieces from brackets: regular piece up to the bracket, special piece on the bracket (clamped, monotone). -/
def cjchkPieces (regP spP : ℤ → ℤ → ℤ × ℤ × ℕ) (br : List (ℤ × ℤ)) : ℤ → List (ℤ × ℤ × ℕ) :=
  List.rec (motive := fun _ => ℤ → List (ℤ × ℤ × ℕ)) (fun cur => [regP cur (max cur 4096)])
    (fun p _ ih cur =>
      let l := max cur (max (-4096) (min 4096 p.1))
      let r := max l (max (-4096) (min 4096 p.2))
      regP cur l :: spP l r :: ih r) br

def cjchkOptL (o : Option (ℤ × ℤ)) : List (ℤ × ℤ) :=
  match o with
  | none => []
  | some p => [p]

/-- The proposed Lemma-S pieces for the box (untrusted heuristics). -/
def cjchkPropose (x : CjchkBox) : List (ℤ × ℤ × ℕ) :=
  let Am := x.a0 + x.a1
  let Bm := x.b0 + x.b1
  let Cm := x.c0 + x.c1
  let dm : ℤ → ℤ := fun V => cjchkDN Am Bm Cm V
  let ddm : ℤ → ℤ := fun V => cjchkDD Bm Cm V
  let spr : ℤ → ℤ := fun R =>
    (x.a1 - x.a0) * 16777216 + 2 * cjchkAbs R * 4096 * (x.b1 - x.b0) + 3 * R * R * (x.c1 - x.c0)
  let cc := 3 * cjchkAbs Cm
  let rootw : ℤ → ℤ := fun R =>
    let dd := cjchkAbs (ddm R)
    let sp := 2 * spr R
    cjchkBis (fun D => decide (sp ≤ D * dd + cc * D * D)) 14 0 8192 + 2
  let V0 := if Cm = 0 then 0 else (-Bm * 4096) / (3 * Cm)
  let hasV0 : Bool := decide (Cm ≠ 0) && decide (-4096 < V0) && decide (V0 < 4096)
  let r1 := if hasV0 then cjchkFindRoot dm (-4096) V0 else cjchkFindRoot dm (-4096) 4096
  let r2 := if hasV0 then cjchkFindRoot dm V0 4096 else none
  let infl0 : Option (ℤ × ℤ) :=
    if decide (0 ≤ x.b0) && decide (0 ≤ x.c0) && decide (0 < x.c1) then
      some (cjchkInflBr x.b0 x.c0 x.b1 x.c1)
    else if decide (x.b1 ≤ 0) && decide (x.c1 ≤ 0) && decide (x.c0 < 0) then
      some (cjchkInflBr (-x.b1) (-x.c1) (-x.b0) (-x.c0))
    else if decide (x.c0 = 0) && decide (x.c1 = 0) && (decide (0 ≤ x.b0) || decide (x.b1 ≤ 0)) then none
    else some (-4096, 4096)
  let infl1 : Option (ℤ × ℤ) :=
    match infl0 with
    | none => none
    | some p => if decide (-4096 < p.2) && decide (p.1 < 4096) then some p else none
  let infl : Option (ℤ × ℤ) :=
    if hasV0 && decide (cjchkAbs (dm V0) ≤ spr V0) then
      let w := rootw V0
      match infl1 with
      | none => some (V0 - w, V0 + w)
      | some p => some (min p.1 (V0 - w), max p.2 (V0 + w))
    else infl1
  let rb : Option ℤ → List (ℤ × ℤ) := fun o =>
    match o with
    | none => []
    | some r => let w := rootw r; [(r - w, r + w)]
  let useA : Bool :=
    match infl, r1 with
    | some p, some r => hasV0 || decide (r < (p.1 + p.2) / 2)
    | _, _ => true
  let mid : List (ℤ × ℤ) :=
    if useA then rb r1 ++ cjchkOptL infl ++ rb r2 else cjchkOptL infl ++ rb r1 ++ rb r2
  let brL : List (ℤ × ℤ) :=
    if cjchkAbs (dm (-4096)) ≤ spr (-4096) then let w := rootw (-4096); [(-4096 - w, -4096 + w)] else []
  let brR : List (ℤ × ℤ) :=
    if cjchkAbs (dm 4096) ≤ spr 4096 then let w := rootw 4096; [(4096 - w, 4096 + w)] else []
  let T := cjchkTgt x
  let regP : ℤ → ℤ → ℤ × ℤ × ℕ := fun V1 V2 =>
    let Lt := V2 - V1
    if Lt = 0 then (V2, 0, 0) else
    let md := (V1 + V2) / 2
    let t : ℕ := if 0 < dm md then (if 0 ≤ ddm md then 1 else 3) else (if 0 ≤ ddm md then 4 else 2)
    if cjchkMono x t V1 V2 && cjchkSubT x t V1 V2 Lt then
      (V2, cjchkBis (fun L => cjchkSubT x t V1 V2 L) 10 0 Lt, t)
    else (V2, Lt, 0)
  let spP : ℤ → ℤ → ℤ × ℤ × ℕ := fun V1 V2 =>
    let Lt := V2 - V1
    if Lt = 0 then (V2, 0, 0) else
    let t : ℕ := if 0 ≤ ddm ((V1 + V2) / 2) then 5 else 6
    let lam := if t = 5 then cjchkLamP x V1 V2 else cjchkLamN x V1 V2
    if decide (0 < lam) && decide (T ≤ lam * Lt * Lt) then
      let L := cjchkBis (fun L => decide (T ≤ lam * L * L)) 14 0 Lt
      if L < Lt then (V2, L, t) else (V2, Lt, 0)
    else (V2, Lt, 0)
  cjchkPieces regP spP (brL ++ mid ++ brR) (-4096)

/-- Lemma S on the whole box: `½ Σ ℓ ≤ 7045/8192 ≤ 43/50`. -/
def cjchkLemS (x : CjchkBox) : Bool := cjchkChain x (cjchkPropose x) (-4096) 7045

/-! ### Inner test -/

def cjchkVtx (K : ℕ) (A B C : ℤ) : Bool :=
  let u := 5 * A + 3 * C
  decide (10000 * (21 * (u * u) + 140 * (B * B) + 36 * (C * C)) ≤ 8613 * 1575 * ((4 ^ K : ℕ) : ℤ))

def cjchkInner (x : CjchkBox) : Bool :=
  cjchkVtx x.K x.a0 x.b0 x.c0 && cjchkVtx x.K x.a0 x.b0 x.c1 && cjchkVtx x.K x.a0 x.b1 x.c0 &&
    cjchkVtx x.K x.a0 x.b1 x.c1 && cjchkVtx x.K x.a1 x.b0 x.c0 && cjchkVtx x.K x.a1 x.b0 x.c1 &&
    cjchkVtx x.K x.a1 x.b1 x.c0 && cjchkVtx x.K x.a1 x.b1 x.c1

/-! ### `P16` at the centre -/

/-- `lcm(1, 3, 5, …, 49)`. -/
def cjchkLC : ℕ := 96845140757687397075

def cjchkNth (l : List ℤ) : ℕ → ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun a _ ih n => Nat.casesOn (motive := fun _ => ℤ) n a (fun k => ih k)) l

def cjchkAdd (l : List ℤ) : List ℤ → List ℤ :=
  List.rec (motive := fun _ => List ℤ → List ℤ) (fun m => m)
    (fun a _ ih m => List.casesOn (motive := fun _ => List ℤ) m (a :: ih []) (fun b bs => (a + b) :: ih bs)) l

/-- Multiplication of a coefficient list by `A + B X + C X²` (one pass, carrying two previous coefficients). -/
def cjchkGo (A B C : ℤ) (l : List ℤ) : ℤ → ℤ → List ℤ :=
  List.rec (motive := fun _ => ℤ → ℤ → List ℤ) (fun u w => [B * u + C * w, C * u])
    (fun x _ ih u w => (A * x + B * u + C * w) :: ih x u) l

/-- Weights `LC · (1 + (-1)^n) / (2 (n + 1))`, `n ≤ 48`. -/
def cjchkWL : List ℤ := [96845140757687397075, 0, 32281713585895799025, 0, 19369028151537479415, 0, 13835020108241056725, 0, 10760571195298599675, 0, 8804103705244308825, 0, 7449626212129799775, 0, 6456342717179159805, 0, 5696772985746317475, 0, 5097112671457231425, 0, 4611673369413685575, 0, 4210658293812495525, 0, 3873805630307495883, 0, 3586857065099533225, 0, 3339487612334048175, 0, 3124036798635077325, 0, 2934701235081436275, 0, 2767004021648211345, 0, 2617436236694253975, 0, 2483208737376599925, 0, 2362076603846034075, 0, 2252212575760172025, 0, 2152114239059719935, 0, 2060534909738029725, 0, 1976431444034436675]

def cjchkDot (l : List ℤ) : List ℤ → ℤ :=
  List.rec (motive := fun _ => List ℤ → ℤ) (fun _ => 0)
    (fun a _ ih m => List.casesOn (motive := fun _ => ℤ) m 0 (fun b bs => a * b + ih bs)) l

def cjchkTail (l : List ℤ) : List ℤ := List.casesOn (motive := fun _ => List ℤ) l [] (fun _ t => t)

/-- After `k` steps: (coefficients of `(A + B X + C X²)^k`, `[M_{k-1}, …, M_0]`, weights shifted by `k`),
`M_j = LC · 2^{Qj} · cjm j` at the point `(A, B, C)/2^Q`. -/
def cjchkMoms (A B C : ℤ) : ℕ → List ℤ × List ℤ × List ℤ :=
  Nat.rec (motive := fun _ => List ℤ × List ℤ × List ℤ) ([1], [], cjchkWL)
    (fun _ ih => (cjchkGo A B C ih.1 0 0, cjchkDot ih.1 ih.2.2 :: ih.2.1, cjchkTail ih.2.2))

/-- Pascal row `n`. -/
def cjchkRow : ℕ → List ℤ :=
  Nat.rec (motive := fun _ => List ℤ) [1] (fun _ ih => cjchkAdd ih (0 :: ih))

def cjchkNsum (f : ℕ → ℤ) : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 0 (fun n ih => ih + f n)

def cjchkSgn (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- `Σ_k C(n,k) (-1)^k M_k M_{n-k}` with `M` stored reversed (`M_k` at index `16 - k`). -/
def cjchkD (M : List ℤ) (n : ℕ) : ℤ :=
  let row := cjchkRow n
  cjchkNsum (fun k => cjchkNth row k * cjchkSgn k * cjchkNth M (16 - k) * cjchkNth M (16 - (n - k))) (n + 1)

/-- `cjP16 ((A, B, C)/2^Q) = cjchkPval Q A B C / (16! LC² 2^{16 Q})`. -/
def cjchkPval (Q : ℕ) (A B C : ℤ) : ℤ :=
  let M := (cjchkMoms A B C 17).2.1
  cjchkNsum (fun j => cjchkSgn j * ((Nat.factorial 16 / Nat.factorial (2 * j) : ℕ) : ℤ) *
    ((2 ^ (Q * (16 - 2 * j)) : ℕ) : ℤ) * cjchkD M (2 * j)) 9

def cjchkP16 (x : CjchkBox) : Bool :=
  let Am := x.a0 + x.a1
  let Bm := x.b0 + x.b1
  let Cm := x.c0 + x.c1
  let u := 5 * Am + 3 * Cm
  let s := cjchkS x
  let Un := 43 * 24 * s - 50 * (6 * (x.a1 - x.a0) + 4 * (x.b1 - x.b0) + 3 * (x.c1 - x.c0))
  let Ud := 1200 * s
  decide (21 * (u * u) + 140 * (Bm * Bm) + 36 * (Cm * Cm) ≤ 37800 * (s * s)) && decide (0 ≤ Un) &&
    decide (cjchkPval (x.K + 1) Am Bm Cm * (Ud * Ud) ≤
      Un * Un * ((Nat.factorial 16 : ℕ) : ℤ) * ((cjchkLC : ℕ) : ℤ) * ((cjchkLC : ℕ) : ℤ) *
        ((2 ^ (16 * (x.K + 1)) : ℕ) : ℤ))

/-! ### Recursion -/

/-- Lemma S is only tried away from the main lobe (`cdV` of the centre at least `1`; a pure cost filter). -/
def cjchkFar (x : CjchkBox) : Bool :=
  let Am := x.a0 + x.a1
  let Bm := x.b0 + x.b1
  let Cm := x.c0 + x.c1
  let u := 5 * Am + 3 * Cm
  let s := cjchkS x
  decide (6300 * (s * s) ≤ 21 * (u * u) + 140 * (Bm * Bm) + 36 * (Cm * Cm))

def cjchkLeaf (x : CjchkBox) : Bool := cjchkInner x || (cjchkFar x && cjchkLemS x) || cjchkP16 x

def cjchkDir (x : CjchkBox) : ℕ :=
  if decide (4 * (x.b1 - x.b0) ≤ 6 * (x.a1 - x.a0)) && decide (3 * (x.c1 - x.c0) ≤ 6 * (x.a1 - x.a0)) then 0
  else if 3 * (x.c1 - x.c0) ≤ 4 * (x.b1 - x.b0) then 1 else 2

def cjchkKid1 (x : CjchkBox) : CjchkBox :=
  let d := cjchkDir x
  ⟨x.K + 1, 2 * x.a0, 2 * x.b0, 2 * x.c0, if d = 0 then x.a0 + x.a1 else 2 * x.a1,
    if d = 1 then x.b0 + x.b1 else 2 * x.b1, if d = 2 then x.c0 + x.c1 else 2 * x.c1⟩

def cjchkKid2 (x : CjchkBox) : CjchkBox :=
  let d := cjchkDir x
  ⟨x.K + 1, if d = 0 then x.a0 + x.a1 else 2 * x.a0, if d = 1 then x.b0 + x.b1 else 2 * x.b0,
    if d = 2 then x.c0 + x.c1 else 2 * x.c0, 2 * x.a1, 2 * x.b1, 2 * x.c1⟩

def cjchkRec : ℕ → CjchkBox → Bool :=
  Nat.rec (motive := fun _ => CjchkBox → Bool) cjchkLeaf
    (fun _ ih x => cjchkLeaf x || (ih (cjchkKid1 x) && ih (cjchkKid2 x)))

/-- The kernel checker (body NOT frozen; see the header). -/
def cjChkSup (_K : ℕ) (_lo _hi : Fin 3 → ℤ) (_d : ℕ) : Bool := false
  || cjchkRec _d ⟨_K, _lo 0, _lo 1, _lo 2, _hi 0, _hi 1, _hi 2⟩

/-! ## Soundness -/

/-- Points of the box (scaled form). -/
def cjchkMem (x : CjchkBox) (y : Θ) : Prop :=
  (x.a0 : ℝ) ≤ 2 ^ x.K * y 0 ∧ 2 ^ x.K * y 0 ≤ x.a1 ∧ (x.b0 : ℝ) ≤ 2 ^ x.K * y 1 ∧
    2 ^ x.K * y 1 ≤ x.b1 ∧ (x.c0 : ℝ) ≤ 2 ^ x.K * y 2 ∧ 2 ^ x.K * y 2 ≤ x.c1

/-- The box is certified. -/
def cjchkGood (x : CjchkBox) : Prop :=
  ∀ y : Θ, cjchkMem x y → cdV y ≤ 8613 / 10000 ∨ ‖cdG y‖ ≤ 43 / 50

private lemma cjchk_S_cast (x : CjchkBox) : ((cjchkS x : ℤ) : ℝ) = 2 ^ x.K := by
  simp [cjchkS]

/-! ### Elementary real lemmas -/

private lemma cjchk_posQ (c0 c1 c2 V1 V2 : ℤ) (h : cjchkPosQ c0 c1 c2 V1 V2 = true) (w : ℝ)
    (h1 : (V1 : ℝ) ≤ w) (h2 : w ≤ V2) : 0 < (c0 : ℝ) + c1 * w + c2 * w * w := by
  simp only [cjchkPosQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq1, hq2⟩, hc⟩ := h
  have q1 : (0 : ℝ) < c0 + c1 * V1 + c2 * V1 * V1 := by exact_mod_cast hq1
  have q2 : (0 : ℝ) < c0 + c1 * V2 + c2 * V2 * V2 := by exact_mod_cast hq2
  rcases le_or_gt (c2 : ℝ) 0 with hc2 | hc2
  · rcases eq_or_lt_of_le (h1.trans h2) with hV | hV
    · have hw : w = V1 := le_antisymm (hV ▸ h2) h1
      rw [hw]; exact q1
    · have key : ((V2 : ℝ) - V1) * (c0 + c1 * w + c2 * w * w) =
          (V2 - w) * (c0 + c1 * V1 + c2 * V1 * V1) + (w - V1) * (c0 + c1 * V2 + c2 * V2 * V2) +
            c2 * ((w - V1) * (w - V2)) * (V2 - V1) := by ring
      have e1 : 0 ≤ (c2 : ℝ) * ((w - V1) * (w - V2)) * (V2 - V1) := by
        apply mul_nonneg _ (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos hc2
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have e2 : 0 < ((V2 : ℝ) - w) * (c0 + c1 * V1 + c2 * V1 * V1) +
          (w - V1) * (c0 + c1 * V2 + c2 * V2 * V2) := by
        rcases eq_or_lt_of_le h1 with h1' | h1'
        · rw [← h1']; nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.2 h2) q1.le]
      have : 0 < ((V2 : ℝ) - V1) * (c0 + c1 * w + c2 * w * w) := by rw [key]; linarith
      exact pos_of_mul_pos_right this (by linarith)
  · have hc2' : ¬ (c2 ≤ 0) := by
      intro h; have : (c2 : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    rcases hc with ((hc | hc) | hc) | hc
    · exact absurd hc hc2'
    · have hc' : (0 : ℝ) ≤ 2 * c2 * V1 + c1 := by exact_mod_cast hc
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) hc']
    · have hc' : (2 * c2 * V2 + c1 : ℝ) ≤ 0 := by exact_mod_cast hc
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hc')]
    · have hc' : (c1 * c1 : ℝ) < 4 * c0 * c2 := by exact_mod_cast hc
      have : 0 < 4 * (c2 : ℝ) * (c0 + c1 * w + c2 * w * w) := by
        nlinarith [sq_nonneg (2 * (c2 : ℝ) * w + c1)]
      exact pos_of_mul_pos_right this (by linarith)

private lemma cjchk_lowD (a0 b0 b1 c0 Y0 Y1 Y2 w : ℝ) (ha : a0 ≤ Y0) (hb0 : b0 ≤ Y1) (hb1 : Y1 ≤ b1)
    (hc : c0 ≤ Y2) (q1 : 0 < a0 * 16777216 + 2 * b0 * 4096 * w + 3 * c0 * w * w)
    (q2 : 0 < a0 * 16777216 + 2 * b1 * 4096 * w + 3 * c0 * w * w) :
    0 < Y0 * 16777216 + 2 * Y1 * 4096 * w + 3 * Y2 * w * w := by
  have e2 : 3 * c0 * w * w ≤ 3 * Y2 * w * w := by nlinarith [mul_self_nonneg w]
  rcases le_total 0 w with hw | hw
  · nlinarith [mul_le_mul_of_nonneg_right hb0 hw]
  · nlinarith [mul_le_mul_of_nonpos_right hb1 hw]

private lemma cjchk_upD (a1 b0 b1 c1 Y0 Y1 Y2 w : ℝ) (ha : Y0 ≤ a1) (hb0 : b0 ≤ Y1) (hb1 : Y1 ≤ b1)
    (hc : Y2 ≤ c1) (q1 : 0 < -(a1 * 16777216) + -(2 * b1 * 4096) * w + -(3 * c1) * w * w)
    (q2 : 0 < -(a1 * 16777216) + -(2 * b0 * 4096) * w + -(3 * c1) * w * w) :
    Y0 * 16777216 + 2 * Y1 * 4096 * w + 3 * Y2 * w * w < 0 := by
  have e2 : 3 * Y2 * w * w ≤ 3 * c1 * w * w := by nlinarith [mul_self_nonneg w]
  rcases le_total 0 w with hw | hw
  · nlinarith [mul_le_mul_of_nonneg_right hb1 hw]
  · nlinarith [mul_le_mul_of_nonpos_right hb0 hw]

private lemma cjchk_lin (f0 f1 V1 V2 w m : ℝ) (h1 : m ≤ f0 + f1 * V1) (h2 : m ≤ f0 + f1 * V2)
    (hw1 : V1 ≤ w) (hw2 : w ≤ V2) : m ≤ f0 + f1 * w := by
  rcases le_total 0 f1 with hf | hf
  · nlinarith [mul_le_mul_of_nonneg_left hw1 hf]
  · nlinarith [mul_le_mul_of_nonpos_left hw2 hf]

private lemma cjchk_lin' (f0 f1 V1 V2 w m : ℝ) (h1 : f0 + f1 * V1 ≤ m) (h2 : f0 + f1 * V2 ≤ m)
    (hw1 : V1 ≤ w) (hw2 : w ≤ V2) : f0 + f1 * w ≤ m := by
  have := cjchk_lin (-f0) (-f1) V1 V2 w (-m) (by linarith) (by linarith) hw1 hw2
  linarith

private lemma cjchk_lowDD (b0 c0 c1 Y1 Y2 w m : ℝ) (hb : b0 ≤ Y1) (hc0 : c0 ≤ Y2) (hc1 : Y2 ≤ c1)
    (h1 : m ≤ 2 * b0 * 4096 + 6 * c0 * w) (h2 : m ≤ 2 * b0 * 4096 + 6 * c1 * w) :
    m ≤ 2 * Y1 * 4096 + 6 * Y2 * w := by
  rcases le_total 0 w with hw | hw
  · nlinarith [mul_le_mul_of_nonneg_right hc0 hw]
  · nlinarith [mul_le_mul_of_nonpos_right hc1 hw]

private lemma cjchk_upDD (b1 c0 c1 Y1 Y2 w m : ℝ) (hb : Y1 ≤ b1) (hc0 : c0 ≤ Y2) (hc1 : Y2 ≤ c1)
    (h1 : 2 * b1 * 4096 + 6 * c1 * w ≤ m) (h2 : 2 * b1 * 4096 + 6 * c0 * w ≤ m) :
    2 * Y1 * 4096 + 6 * Y2 * w ≤ m := by
  rcases le_total 0 w with hw | hw
  · nlinarith [mul_le_mul_of_nonneg_right hc1 hw]
  · nlinarith [mul_le_mul_of_nonpos_right hc0 hw]

private lemma cjchk_minmul (k lo hi Y : ℝ) (h1 : lo ≤ Y) (h2 : Y ≤ hi) : min (k * lo) (k * hi) ≤ k * Y := by
  rcases le_total 0 k with hk | hk
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left h1 hk)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left h2 hk)

/-! ### Box conditions -/

section box
variable (x : CjchkBox) (y : Θ)

private lemma cjchk_w {V1 V2 : ℤ} {v : ℝ} (hv : v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096)) :
    (V1 : ℝ) ≤ 4096 * v ∧ 4096 * v ≤ V2 := by
  obtain ⟨h1, h2⟩ := hv
  constructor
  · rw [div_le_iff₀ (by norm_num)] at h1; linarith
  · rw [le_div_iff₀ (by norm_num)] at h2; linarith

private lemma cjchk_dphi_scale (v : ℝ) :
    2 ^ x.K * 16777216 * cjDPhi y v =
      (2 ^ x.K * y 0) * 16777216 + 2 * (2 ^ x.K * y 1) * 4096 * (4096 * v) +
        3 * (2 ^ x.K * y 2) * (4096 * v) * (4096 * v) := by
  unfold cjDPhi; ring

private lemma cjchk_ddphi_scale (v : ℝ) :
    2 ^ x.K * 4096 * cjDDPhi y v = 2 * (2 ^ x.K * y 1) * 4096 + 6 * (2 ^ x.K * y 2) * (4096 * v) := by
  unfold cjDDPhi; ring

private lemma cjchk_dpos {V1 V2 : ℤ} (h : cjchkDpos x V1 V2 = true) (hy : cjchkMem x y) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), 0 < cjDPhi y v := by
  intro v hv
  obtain ⟨hw1, hw2⟩ := cjchk_w hv
  simp only [cjchkDpos, Bool.and_eq_true] at h
  have q1 := cjchk_posQ _ _ _ _ _ h.1 (4096 * v) hw1 hw2
  have q2 := cjchk_posQ _ _ _ _ _ h.2 (4096 * v) hw1 hw2
  push_cast at q1 q2
  obtain ⟨ha0, -, hb0, hb1, hc0, -⟩ := hy
  have key := cjchk_lowD _ _ _ _ _ _ _ (4096 * v) ha0 hb0 hb1 hc0 q1 q2
  rw [← cjchk_dphi_scale] at key
  have hs : (0 : ℝ) < 2 ^ x.K * 16777216 := by positivity
  exact pos_of_mul_pos_right key hs.le

private lemma cjchk_dneg {V1 V2 : ℤ} (h : cjchkDneg x V1 V2 = true) (hy : cjchkMem x y) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), cjDPhi y v < 0 := by
  intro v hv
  obtain ⟨hw1, hw2⟩ := cjchk_w hv
  simp only [cjchkDneg, Bool.and_eq_true] at h
  have q1 := cjchk_posQ _ _ _ _ _ h.1 (4096 * v) hw1 hw2
  have q2 := cjchk_posQ _ _ _ _ _ h.2 (4096 * v) hw1 hw2
  push_cast at q1 q2
  obtain ⟨-, ha1, hb0, hb1, -, hc1⟩ := hy
  have key := cjchk_upD _ _ _ _ _ _ _ (4096 * v) ha1 hb0 hb1 hc1 q1 q2
  rw [← cjchk_dphi_scale] at key
  have hs : (0 : ℝ) < 2 ^ x.K * 16777216 := by positivity
  by_contra hc
  push Not at hc
  have := mul_nonneg hs.le hc
  linarith

private lemma cjchk_DD_cast (B C V : ℤ) : ((cjchkDD B C V : ℤ) : ℝ) = 2 * (B : ℝ) * 4096 + 6 * C * V := by
  simp [cjchkDD]

private lemma cjchk_ddlow {V1 V2 : ℤ} (m : ℝ) (hy : cjchkMem x y)
    (h1 : m ≤ (cjchkDD x.b0 x.c0 V1 : ℝ)) (h2 : m ≤ (cjchkDD x.b0 x.c0 V2 : ℝ))
    (h3 : m ≤ (cjchkDD x.b0 x.c1 V1 : ℝ)) (h4 : m ≤ (cjchkDD x.b0 x.c1 V2 : ℝ)) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), m ≤ 2 ^ x.K * 4096 * cjDDPhi y v := by
  intro v hv
  obtain ⟨hw1, hw2⟩ := cjchk_w hv
  rw [cjchk_DD_cast] at h1 h2 h3 h4
  obtain ⟨-, -, hb0, -, hc0, hc1⟩ := hy
  rw [cjchk_ddphi_scale]
  exact cjchk_lowDD _ _ _ _ _ _ _ hb0 hc0 hc1 (cjchk_lin _ _ _ _ _ _ h1 h2 hw1 hw2)
    (cjchk_lin _ _ _ _ _ _ h3 h4 hw1 hw2)

private lemma cjchk_ddup {V1 V2 : ℤ} (m : ℝ) (hy : cjchkMem x y)
    (h1 : (cjchkDD x.b1 x.c1 V1 : ℝ) ≤ m) (h2 : (cjchkDD x.b1 x.c1 V2 : ℝ) ≤ m)
    (h3 : (cjchkDD x.b1 x.c0 V1 : ℝ) ≤ m) (h4 : (cjchkDD x.b1 x.c0 V2 : ℝ) ≤ m) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), 2 ^ x.K * 4096 * cjDDPhi y v ≤ m := by
  intro v hv
  obtain ⟨hw1, hw2⟩ := cjchk_w hv
  rw [cjchk_DD_cast] at h1 h2 h3 h4
  obtain ⟨-, -, -, hb1, hc0, hc1⟩ := hy
  rw [cjchk_ddphi_scale]
  exact cjchk_upDD _ _ _ _ _ _ _ hb1 hc0 hc1 (cjchk_lin' _ _ _ _ _ _ h1 h2 hw1 hw2)
    (cjchk_lin' _ _ _ _ _ _ h3 h4 hw1 hw2)

private lemma cjchk_ddpos {V1 V2 : ℤ} (h : cjchkDDpos x V1 V2 = true) (hy : cjchkMem x y) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), 0 ≤ cjDDPhi y v := by
  intro v hv
  simp only [cjchkDDpos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have := cjchk_ddlow x y 0 hy (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast h4) v hv
  have hs : (0 : ℝ) < 2 ^ x.K * 4096 := by positivity
  by_contra hc; push Not at hc
  have := mul_neg_of_pos_of_neg hs hc
  linarith

private lemma cjchk_ddneg {V1 V2 : ℤ} (h : cjchkDDneg x V1 V2 = true) (hy : cjchkMem x y) :
    ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), cjDDPhi y v ≤ 0 := by
  intro v hv
  simp only [cjchkDDneg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have := cjchk_ddup x y 0 hy (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast h4) v hv
  have hs : (0 : ℝ) < 2 ^ x.K * 4096 := by positivity
  by_contra hc; push Not at hc
  have := mul_pos hs hc
  linarith

private lemma cjchk_minLin (kA kB kC : ℤ) (hy : cjchkMem x y) :
    ((cjchkMinLin x kA kB kC : ℤ) : ℝ) ≤ kA * (2 ^ x.K * y 0) + kB * (2 ^ x.K * y 1) + kC * (2 ^ x.K * y 2) := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hy
  simp only [cjchkMinLin, Int.cast_add, Int.cast_min, Int.cast_mul]
  have := cjchk_minmul (kA : ℝ) _ _ _ ha0 ha1
  have := cjchk_minmul (kB : ℝ) _ _ _ hb0 hb1
  have := cjchk_minmul (kC : ℝ) _ _ _ hc0 hc1
  linarith

private lemma cjchk_phi_scale (W1 W2 : ℤ) :
    2 ^ x.K * 68719476736 * (cdPhi y ((W2 : ℝ) / 4096) - cdPhi y ((W1 : ℝ) / 4096)) =
      ((16777216 * (W2 - W1) : ℤ) : ℝ) * (2 ^ x.K * y 0) + ((4096 * (W2 * W2 - W1 * W1) : ℤ) : ℝ) * (2 ^ x.K * y 1) +
        ((W2 * W2 * W2 - W1 * W1 * W1 : ℤ) : ℝ) * (2 ^ x.K * y 2) := by
  unfold cdPhi; push_cast; ring

private lemma cjchk_sub_pos {W1 W2 : ℤ} (h : cjchkSub x W1 W2 false = true) (hy : cjchkMem x y) :
    2 ≤ cdPhi y ((W2 : ℝ) / 4096) - cdPhi y ((W1 : ℝ) / 4096) := by
  simp only [cjchkSub, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  have h' : ((2 * cjchkS x * 68719476736 : ℤ) : ℝ) ≤ ((cjchkMinLin x (16777216 * (W2 - W1))
      (4096 * (W2 * W2 - W1 * W1)) (W2 * W2 * W2 - W1 * W1 * W1) : ℤ) : ℝ) := by exact_mod_cast h
  have h2 := cjchk_minLin x y (16777216 * (W2 - W1)) (4096 * (W2 * W2 - W1 * W1))
    (W2 * W2 * W2 - W1 * W1 * W1) hy
  rw [← cjchk_phi_scale] at h2
  push_cast [cjchk_S_cast] at h'
  have hs : (0 : ℝ) < 2 ^ x.K * 68719476736 := by positivity
  by_contra hc; push Not at hc
  nlinarith

private lemma cjchk_sub_neg {W1 W2 : ℤ} (h : cjchkSub x W1 W2 true = true) (hy : cjchkMem x y) :
    2 ≤ cdPhi y ((W1 : ℝ) / 4096) - cdPhi y ((W2 : ℝ) / 4096) := by
  simp only [cjchkSub, ↓reduceIte, decide_eq_true_eq] at h
  have h' : ((2 * cjchkS x * 68719476736 : ℤ) : ℝ) ≤ ((cjchkMinLin x (-(16777216 * (W2 - W1)))
      (-(4096 * (W2 * W2 - W1 * W1))) (-(W2 * W2 * W2 - W1 * W1 * W1)) : ℤ) : ℝ) := by exact_mod_cast h
  have h2 := cjchk_minLin x y (-(16777216 * (W2 - W1))) (-(4096 * (W2 * W2 - W1 * W1)))
    (-(W2 * W2 * W2 - W1 * W1 * W1)) hy
  have h3 := cjchk_phi_scale x y W1 W2
  push_cast [cjchk_S_cast] at h' h2 h3
  have hs : (0 : ℝ) < 2 ^ x.K * 68719476736 := by positivity
  by_contra hc; push Not at hc
  nlinarith

end box

/-! ### Pieces and chains -/

private lemma cjchk_div_add (V L : ℤ) : (((V + L : ℤ) : ℝ) / 4096) = (V : ℝ) / 4096 + (L : ℝ) / 4096 := by
  push_cast; ring

private lemma cjchk_div_sub (V L : ℤ) : (((V - L : ℤ) : ℝ) / 4096) = (V : ℝ) / 4096 - (L : ℝ) / 4096 := by
  push_cast; ring

private lemma cjchk_piece (x : CjchkBox) (V1 V2 L : ℤ) (t : ℕ) (h : cjchkPiece x V1 V2 L t = true)
    (y : Θ) (hy : cjchkMem x y) : CjPieceOK y ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096) ((L : ℝ) / 4096) := by
  simp only [cjchkPiece, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h12, hL⟩, h⟩ := h
  have h12' : (V1 : ℝ) / 4096 ≤ (V2 : ℝ) / 4096 := by
    have : (V1 : ℝ) ≤ V2 := by exact_mod_cast h12
    linarith
  have hL' : (0 : ℝ) ≤ (L : ℝ) / 4096 := by
    have : (0 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  refine ⟨h12', hL', ?_⟩
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte, decide_eq_true_eq] at h
    left
    have : (V2 : ℝ) - V1 ≤ L := by exact_mod_cast h
    linarith [show (V2 : ℝ) / 4096 - V1 / 4096 = (V2 - V1) / 4096 by ring,
      div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 4096)]
  simp only [ht0, ↓reduceIte] at h
  by_cases ht4 : t ≤ 4
  · simp only [ht4, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨hm, hs⟩ := h
    obtain rfl | rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    · simp only [cjchkMono, cjchkSubT, ↓reduceIte, Bool.and_eq_true] at hm hs
      right; left
      refine ⟨fun v hv => ⟨cjchk_dpos x y hm.1 hy v hv, cjchk_ddpos x y hm.2 hy v hv⟩, ?_⟩
      have := cjchk_sub_pos x y hs hy
      rwa [cjchk_div_add] at this
    · simp only [cjchkMono, cjchkSubT, ↓reduceIte, Bool.and_eq_true, OfNat.ofNat_ne_one] at hm hs
      right; right; left
      refine ⟨fun v hv => ⟨cjchk_dneg x y hm.1 hy v hv, cjchk_ddneg x y hm.2 hy v hv⟩, ?_⟩
      have := cjchk_sub_neg x y hs hy
      rwa [cjchk_div_add] at this
    · simp only [cjchkMono, cjchkSubT, Bool.and_eq_true, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte] at hm hs
      right; right; right; left
      refine ⟨fun v hv => ⟨cjchk_dpos x y hm.1 hy v hv, cjchk_ddneg x y hm.2 hy v hv⟩, ?_⟩
      have := cjchk_sub_pos x y hs hy
      rwa [cjchk_div_sub] at this
    · simp only [cjchkMono, cjchkSubT, Bool.and_eq_true, show (4 : ℕ) ≠ 1 by norm_num,
        show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, ↓reduceIte] at hm hs
      right; right; right; right; left
      refine ⟨fun v hv => ⟨cjchk_dneg x y hm.1 hy v hv, cjchk_ddpos x y hm.2 hy v hv⟩, ?_⟩
      have := cjchk_sub_neg x y hs hy
      rwa [cjchk_div_sub] at this
  · simp only [ht4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlam, htg⟩ := h
    right; right; right; right; right
    set lam : ℤ := if t = 5 then cjchkLamP x V1 V2 else cjchkLamN x V1 V2 with hlamdef
    have hs : (0 : ℝ) < 2 ^ x.K * 4096 := by positivity
    have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
    have htgR : (16 : ℝ) * 2 ^ x.K * 68719476736 ≤ lam * L * L := by
      have : ((cjchkTgt x : ℤ) : ℝ) ≤ ((lam * L * L : ℤ) : ℝ) := by exact_mod_cast htg
      push_cast [cjchkTgt, cjchk_S_cast] at this
      linarith
    refine ⟨(lam : ℝ) / (2 ^ x.K * 4096), div_pos hlamR hs, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      have e : (lam : ℝ) * ((L : ℝ) / 4096) ^ 2 = lam * L * L / 16777216 := by ring
      rw [e, le_div_iff₀ (by norm_num)]
      nlinarith
    · by_cases ht5 : t = 5
      · left
        have hl : lam = cjchkLamP x V1 V2 := by rw [hlamdef, if_pos ht5]
        have hb : ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), (lam : ℝ) ≤ 2 ^ x.K * 4096 * cjDDPhi y v := by
          apply cjchk_ddlow x y _ hy <;> rw [hl] <;> unfold cjchkLamP <;> push_cast <;>
            simp only [min_le_iff, le_refl, true_or, or_true]
        intro v hv
        rw [div_le_iff₀ hs]; linarith [hb v hv]
      · right
        have hl : lam = cjchkLamN x V1 V2 := by rw [hlamdef, if_neg ht5]
        have hb : ∀ v ∈ Icc ((V1 : ℝ) / 4096) ((V2 : ℝ) / 4096), 2 ^ x.K * 4096 * cjDDPhi y v ≤ -(lam : ℝ) := by
          apply cjchk_ddup x y _ hy <;> rw [hl] <;> unfold cjchkLamN <;> push_cast <;>
            simp only [le_neg, min_le_iff, le_refl, true_or, or_true]
        intro v hv
        have h3 := hb v hv
        have h4 : (lam : ℝ) / (2 ^ x.K * 4096) ≤ -cjDDPhi y v := by rw [div_le_iff₀ hs]; linarith
        linarith

private lemma cjchk_cont (y : Θ) : Continuous fun v : ℝ => Complex.exp (Complex.I * (cdPhi y v : ℂ)) := by
  unfold cdPhi; fun_prop

private lemma cjchk_chain (x : CjchkBox) (l : List (ℤ × ℤ × ℕ)) :
    ∀ S B : ℤ, cjchkChain x l S B = true → ∀ y : Θ, cjchkMem x y →
      ‖∫ v in ((S : ℝ) / 4096)..1, Complex.exp (Complex.I * (cdPhi y v : ℂ))‖ ≤ (B : ℝ) / 4096 := by
  induction l with
  | nil =>
    intro S B h y _
    have h' : decide (S = 4096) = true ∧ decide (0 ≤ B) = true := by
      simpa [cjchkChain] using h
    simp only [decide_eq_true_eq] at h'
    obtain ⟨hS, hB⟩ := h'
    subst hS
    have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    norm_num
    positivity
  | cons p l ih =>
    intro S B h y hy
    have h' : cjchkPiece x S p.1 p.2.1 p.2.2 = true ∧ cjchkChain x l p.1 (B - p.2.1) = true := by
      have : (cjchkPiece x S p.1 p.2.1 p.2.2 && cjchkChain x l p.1 (B - p.2.1)) = true := h
      simpa using this
    have h1 := cj_piece_bound y _ _ _ (cjchk_piece x S p.1 p.2.1 p.2.2 h'.1 y hy)
    have h2 := ih p.1 (B - p.2.1) h'.2 y hy
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (p.1 : ℝ) / 4096) ((cjchk_cont y).intervalIntegrable _ _)
      ((cjchk_cont y).intervalIntegrable _ _)]
    refine (norm_add_le _ _).trans ?_
    push_cast at h2
    linarith

private lemma cjchk_lemS (x : CjchkBox) (h : cjchkLemS x = true) : cjchkGood x := by
  intro y hy
  right
  have := cjchk_chain x _ _ _ h y hy
  norm_num at this
  unfold cdG
  rw [norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  linarith

/-! ### Inner boxes -/

private lemma cjchk_vtx (K : ℕ) (A B C : ℤ) (h : cjchkVtx K A B C = true) (f : Θ)
    (h0 : f 0 = (A : ℝ) / 2 ^ K) (h1 : f 1 = (B : ℝ) / 2 ^ K) (h2 : f 2 = (C : ℝ) / 2 ^ K) :
    cdV f ≤ cjVsh := by
  simp only [cjchkVtx, decide_eq_true_eq] at h
  have h' : ((10000 * (21 * ((5 * A + 3 * C) * (5 * A + 3 * C)) + 140 * (B * B) + 36 * (C * C)) : ℤ) : ℝ) ≤
      ((8613 * 1575 * ((4 ^ K : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hs : (0 : ℝ) < 2 ^ K := by positivity
  have h4 : (4 : ℝ) ^ K = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at h'
  unfold cdV cjVsh
  rw [h0, h1, h2]
  have e : ((A : ℝ) / 2 ^ K + 3 * (C / 2 ^ K) / 5) ^ 2 / 3 + 4 * (B / 2 ^ K) ^ 2 / 45 + 4 * (C / 2 ^ K) ^ 2 / 175 =
      (21 * ((5 * A + 3 * C) * (5 * A + 3 * C)) + 140 * (B * B) + 36 * (C * C)) / (1575 * (2 ^ K) ^ 2) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

private lemma cjchk_good_of_cert (x : CjchkBox)
    (h : CjBoxSupCert ![(x.a0 : ℝ) / 2 ^ x.K, (x.b0 : ℝ) / 2 ^ x.K, (x.c0 : ℝ) / 2 ^ x.K]
      ![(x.a1 : ℝ) / 2 ^ x.K, (x.b1 : ℝ) / 2 ^ x.K, (x.c1 : ℝ) / 2 ^ x.K]) : cjchkGood x := by
  intro y hy
  apply h y
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hy
  have hs : (0 : ℝ) < 2 ^ x.K := by positivity
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    constructor <;> first
      | (rw [div_le_iff₀ hs]; linarith) | (rw [le_div_iff₀ hs]; linarith)

private lemma cjchk_inner (x : CjchkBox) (h : cjchkInner x = true) : cjchkGood x := by
  apply cjchk_good_of_cert
  apply cj_box_inner
  intro e
  simp only [cjchkInner, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h000, h001⟩, h010⟩, h011⟩, h100⟩, h101⟩, h110⟩, h111⟩ := h
  refine cjchk_vtx x.K (if e 0 then x.a1 else x.a0) (if e 1 then x.b1 else x.b0) (if e 2 then x.c1 else x.c0)
    ?_ _ ?_ ?_ ?_
  · rcases Bool.eq_false_or_eq_true (e 0) with e0 | e0 <;>
    rcases Bool.eq_false_or_eq_true (e 1) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (e 2) with e2 | e2 <;>
    simp only [e0, e1, e2, ↓reduceIte, Bool.false_eq_true] <;> assumption
  · by_cases h : e 0 <;> simp [h]
  · by_cases h : e 1 <;> simp [h]
  · by_cases h : e 2 <;> simp [h]


/-! ### `P16` boxes: exact evaluation of `cjP16` at the centre -/

open Polynomial in
/-- The real polynomial of a coefficient list. -/
private def cjchkPoly (l : List ℤ) : ℝ[X] :=
  List.rec (motive := fun _ => ℝ[X]) 0 (fun a _ ih => C (a : ℝ) + X * ih) l

private lemma cjchk_nth_zero (a : ℤ) (l : List ℤ) : cjchkNth (a :: l) 0 = a := rfl
private lemma cjchk_nth_succ (a : ℤ) (l : List ℤ) (n : ℕ) : cjchkNth (a :: l) (n + 1) = cjchkNth l n := rfl
private lemma cjchk_nth_nil (n : ℕ) : cjchkNth [] n = 0 := rfl

open Polynomial in
private lemma cjchk_poly_coeff (l : List ℤ) : ∀ n, (cjchkPoly l).coeff n = (cjchkNth l n : ℝ) := by
  induction l with
  | nil => intro n; simp [cjchkPoly, cjchkNth]
  | cons a l ih =>
    intro n
    cases n with
    | zero =>
      show (C (a : ℝ) + X * cjchkPoly l).coeff 0 = (a : ℝ)
      simp
    | succ n =>
      show (C (a : ℝ) + X * cjchkPoly l).coeff (n + 1) = (cjchkNth l n : ℝ)
      rw [coeff_add, coeff_C, coeff_X_mul, ih]; simp

open Polynomial in
private lemma cjchk_go_poly (a b c : ℤ) (l : List ℤ) : ∀ u w : ℤ,
    cjchkPoly (cjchkGo a b c l u w) =
      (C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2) * cjchkPoly l + C ((b : ℝ) * u + c * w) + X * C ((c : ℝ) * u) := by
  induction l with
  | nil =>
    intro u w
    show C (((b * u + c * w : ℤ)) : ℝ) + X * (C ((c * u : ℤ) : ℝ) + X * 0) =
      (C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2) * 0 + C ((b : ℝ) * u + c * w) + X * C ((c : ℝ) * u)
    push_cast; ring
  | cons x xs ih =>
    intro u w
    show C (((a * x + b * u + c * w : ℤ)) : ℝ) + X * cjchkPoly (cjchkGo a b c xs x u) =
      (C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2) * (C (x : ℝ) + X * cjchkPoly xs) + C ((b : ℝ) * u + c * w) +
        X * C ((c : ℝ) * u)
    rw [ih]
    push_cast
    simp only [map_add, map_mul]
    ring

private lemma cjchk_go_len (a b c : ℤ) (l : List ℤ) : ∀ u w : ℤ, (cjchkGo a b c l u w).length = l.length + 2 := by
  induction l with
  | nil => intro u w; rfl
  | cons x xs ih => intro u w; show (cjchkGo a b c xs x u).length + 1 = xs.length + 1 + 2; rw [ih]

private lemma cjchk_moms_succ (a b c : ℤ) (k : ℕ) : cjchkMoms a b c (k + 1) =
    (cjchkGo a b c (cjchkMoms a b c k).1 0 0,
      cjchkDot (cjchkMoms a b c k).1 (cjchkMoms a b c k).2.2 :: (cjchkMoms a b c k).2.1,
      cjchkTail (cjchkMoms a b c k).2.2) := rfl

open Polynomial in
private lemma cjchk_moms_poly (a b c : ℤ) (k : ℕ) :
    cjchkPoly (cjchkMoms a b c k).1 = (C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2) ^ k := by
  induction k with
  | zero => show C ((1 : ℤ) : ℝ) + X * 0 = 1; simp
  | succ k ih =>
    rw [cjchk_moms_succ, cjchk_go_poly, ih, pow_succ]
    simp only [Int.cast_zero, mul_zero, add_zero, map_zero]
    ring

private lemma cjchk_moms_len (a b c : ℤ) (k : ℕ) : (cjchkMoms a b c k).1.length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cjchk_moms_succ, cjchk_go_len, ih]; ring

private lemma cjchk_tail_nth (l : List ℤ) (i : ℕ) : cjchkNth (cjchkTail l) i = cjchkNth l (i + 1) := by
  cases l <;> rfl

private lemma cjchk_moms_wl (a b c : ℤ) (k : ℕ) :
    ∀ i, cjchkNth (cjchkMoms a b c k).2.2 i = cjchkNth cjchkWL (i + k) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; rw [cjchk_moms_succ]; simp only; rw [cjchk_tail_nth, ih]; ring_nf

/-- The integer moment `M_j`. -/
private def cjchkMval (a b c : ℤ) (j : ℕ) : ℤ := cjchkDot (cjchkMoms a b c j).1 (cjchkMoms a b c j).2.2

private lemma cjchk_moms_M (a b c : ℤ) (k : ℕ) :
    ∀ j < k, cjchkNth (cjchkMoms a b c k).2.1 (k - 1 - j) = cjchkMval a b c j := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [cjchk_moms_succ]
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have e : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [e]
      exact ih j hj
    · subst hj
      have e : j + 1 - 1 - j = 0 := by omega
      rw [e]; rfl

private lemma cjchk_dot (l : List ℤ) : ∀ m : List ℤ,
    cjchkDot l m = ∑ i ∈ Finset.range l.length, cjchkNth l i * cjchkNth m i := by
  induction l with
  | nil => intro m; rfl
  | cons a l ih =>
    intro m
    rw [List.length_cons, Finset.sum_range_succ']
    cases m with
    | nil =>
      show (0 : ℤ) = _
      simp only [cjchk_nth_nil, mul_zero, Finset.sum_const_zero, add_zero]
    | cons b m =>
      show a * b + cjchkDot l m = _
      rw [ih m]
      simp only [cjchk_nth_zero, cjchk_nth_succ]
      ring

private lemma cjchk_wl_int : ∀ n : Fin 49,
    cjchkNth cjchkWL n * ((n : ℤ) + 1) = if (n : ℕ) % 2 = 0 then ((cjchkLC : ℕ) : ℤ) else 0 := by
  decide +kernel

private lemma cjchk_wl (n : ℕ) (hn : n < 49) :
    (cjchkNth cjchkWL n : ℝ) = (cjchkLC : ℝ) * ((1 + (-1) ^ n) / (2 * ((n : ℝ) + 1))) := by
  have h := cjchk_wl_int ⟨n, hn⟩
  simp only at h
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rcases Nat.even_or_odd n with he | ho
  · have h2 : n % 2 = 0 := Nat.even_iff.1 he
    rw [if_pos h2] at h
    have h' : (cjchkNth cjchkWL n : ℝ) * ((n : ℝ) + 1) = (cjchkLC : ℝ) := by exact_mod_cast h
    rw [he.neg_one_pow]
    field_simp
    linarith
  · have h2 : ¬ n % 2 = 0 := by rw [Nat.odd_iff] at ho; omega
    rw [if_neg h2] at h
    have h' : (cjchkNth cjchkWL n : ℝ) * ((n : ℝ) + 1) = 0 := by exact_mod_cast h
    rw [ho.neg_one_pow]
    have : (cjchkNth cjchkWL n : ℝ) = 0 := by
      rcases mul_eq_zero.1 h' with h3 | h3
      · exact h3
      · exact absurd h3 hn1
    rw [this]; ring

open Polynomial in
private lemma cjchk_m (a b c : ℤ) (Q j : ℕ) (hj : j ≤ 16) (y : Θ) (h0 : y 0 = (a : ℝ) / 2 ^ Q)
    (h1 : y 1 = (b : ℝ) / 2 ^ Q) (h2 : y 2 = (c : ℝ) / 2 ^ Q) :
    cjm j y = (cjchkMval a b c j : ℝ) / ((cjchkLC : ℝ) * (2 ^ Q) ^ j) := by
  rw [cj_m_eval]
  set R : ℝ[X] := C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2 with hR
  have hP : C (y 0) * X + C (y 1) * X ^ 2 + C (y 2) * X ^ 3 = C ((1 / 2 ^ Q : ℝ)) * X * R := by
    rw [h0, h1, h2, hR]
    simp only [div_eq_mul_inv, one_mul, C_mul]
    ring
  rw [hP, mul_pow, mul_pow, ← C_pow]
  have hc : ∀ n, (C ((1 / 2 ^ Q : ℝ) ^ j) * X ^ j * R ^ j).coeff n =
      (1 / 2 ^ Q : ℝ) ^ j * (if j ≤ n then (R ^ j).coeff (n - j) else 0) := by
    intro n; rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp_rw [hc]
  have e3 : 3 * j + 1 = j + (2 * j + 1) := by ring
  rw [e3, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun n hn => by
    rw [Finset.mem_range] at hn; rw [if_neg (by omega)]; ring), zero_add]
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [← cjchk_moms_poly a b c j]
  simp_rw [cjchk_poly_coeff]
  have hlen := cjchk_moms_len a b c j
  have hw : ∀ i ∈ Finset.range (2 * j + 1), ((1 + (-1) ^ (j + i)) / (2 * (((j + i : ℕ) : ℝ) + 1))) =
      (cjchkNth (cjchkMoms a b c j).2.2 i : ℝ) / cjchkLC := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [cjchk_moms_wl, add_comm i j, cjchk_wl _ (by omega)]
    have : (cjchkLC : ℝ) ≠ 0 := by norm_num [cjchkLC]
    field_simp
  rw [Finset.sum_congr rfl (fun i hi => by rw [hw i hi])]
  unfold cjchkMval
  rw [cjchk_dot, hlen]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (cjchkLC : ℝ) ≠ 0 := by norm_num [cjchkLC]
  have hq1 : ((1 : ℝ) / 2 ^ Q) ^ j * (2 ^ Q) ^ j = 1 := by
    rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  field_simp
  linear_combination ((cjchkNth (cjchkMoms a b c j).1 i : ℝ) * (cjchkNth (cjchkMoms a b c j).2.2 i : ℝ)) * hq1

private lemma cjchk_add_nth (l : List ℤ) : ∀ m i, cjchkNth (cjchkAdd l m) i = cjchkNth l i + cjchkNth m i := by
  induction l with
  | nil => intro m i; show cjchkNth m i = 0 + cjchkNth m i; ring
  | cons a l ih =>
    intro m i
    cases m with
    | nil =>
      show cjchkNth (a :: cjchkAdd l []) i = cjchkNth (a :: l) i + cjchkNth [] i
      cases i with
      | zero => show a = a + 0; ring
      | succ i => show cjchkNth (cjchkAdd l []) i = cjchkNth l i + 0; rw [ih]; show _ + 0 = _; ring
    | cons b m =>
      show cjchkNth ((a + b) :: cjchkAdd l m) i = cjchkNth (a :: l) i + cjchkNth (b :: m) i
      cases i with
      | zero => rfl
      | succ i => exact ih m i

private lemma cjchk_row (n : ℕ) : ∀ k, cjchkNth (cjchkRow n) k = (n.choose k : ℤ) := by
  induction n with
  | zero => intro k; cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  | succ n ih =>
    intro k
    show cjchkNth (cjchkAdd (cjchkRow n) (0 :: cjchkRow n)) k = _
    rw [cjchk_add_nth]
    cases k with
    | zero => rw [ih]; simp; rfl
    | succ k =>
      show cjchkNth (cjchkRow n) (k + 1) + cjchkNth (cjchkRow n) k = _
      rw [ih, ih, Nat.choose_succ_succ']; push_cast; ring

private lemma cjchk_nsum (f : ℕ → ℤ) (n : ℕ) : cjchkNsum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => show cjchkNsum f n + f n = _; rw [ih, Finset.sum_range_succ]

private lemma cjchk_sgn (k : ℕ) : ((cjchkSgn k : ℤ) : ℝ) = (-1) ^ k := by
  unfold cjchkSgn
  rcases Nat.even_or_odd k with he | ho
  · rw [if_pos (Nat.even_iff.1 he), he.neg_one_pow]; simp
  · rw [if_neg (by rw [Nat.odd_iff] at ho; omega), ho.neg_one_pow]; simp

private lemma cjchk_Dmom (a b c : ℤ) (Q n : ℕ) (hn : n ≤ 16) (y : Θ) (h0 : y 0 = (a : ℝ) / 2 ^ Q)
    (h1 : y 1 = (b : ℝ) / 2 ^ Q) (h2 : y 2 = (c : ℝ) / 2 ^ Q) :
    cjDmom n y = (cjchkD (cjchkMoms a b c 17).2.1 n : ℝ) / ((cjchkLC : ℝ) ^ 2 * (2 ^ Q) ^ n) := by
  unfold cjDmom cjchkD
  rw [cjchk_nsum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk' : k ≤ n := by omega
  rw [cjchk_m a b c Q k (by omega) y h0 h1 h2, cjchk_m a b c Q (n - k) (by omega) y h0 h1 h2]
  have e1 : 16 - k = 17 - 1 - k := by omega
  have e2 : 16 - (n - k) = 17 - 1 - (n - k) := by omega
  rw [e1, e2, cjchk_moms_M a b c 17 k (by omega), cjchk_moms_M a b c 17 (n - k) (by omega), cjchk_row,
    cjchk_sgn]
  have hq : ((2 : ℝ) ^ Q) ^ n = (2 ^ Q) ^ k * (2 ^ Q) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hq]
  have : (cjchkLC : ℝ) ≠ 0 := by norm_num [cjchkLC]
  field_simp
  simp only [Int.cast_natCast]
  ring

private lemma cjchk_P16 (a b c : ℤ) (Q : ℕ) (y : Θ) (h0 : y 0 = (a : ℝ) / 2 ^ Q)
    (h1 : y 1 = (b : ℝ) / 2 ^ Q) (h2 : y 2 = (c : ℝ) / 2 ^ Q) :
    cjP16 y = (cjchkPval Q a b c : ℝ) / ((Nat.factorial 16 : ℝ) * (cjchkLC : ℝ) ^ 2 * (2 ^ Q) ^ 16) := by
  unfold cjP16 cjchkPval
  rw [cjchk_nsum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hdvd : Nat.factorial (2 * j) ∣ Nat.factorial 16 := Nat.factorial_dvd_factorial (by omega)
  have hcast : (((Nat.factorial 16 / Nat.factorial (2 * j) : ℕ) : ℤ) : ℝ) =
      (Nat.factorial 16 : ℝ) / (Nat.factorial (2 * j) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_div hdvd (by positivity)]
  have hcast2 : (((2 ^ (Q * (16 - 2 * j)) : ℕ) : ℤ) : ℝ) = ((2 : ℝ) ^ Q) ^ (16 - 2 * j) := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  simp only [Int.cast_mul]
  rw [hcast, hcast2, cjchk_Dmom a b c Q (2 * j) (by omega) y h0 h1 h2, cjchk_sgn]
  have hq : ((2 : ℝ) ^ Q) ^ 16 = (2 ^ Q) ^ (2 * j) * (2 ^ Q) ^ (16 - 2 * j) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hq]
  have : (cjchkLC : ℝ) ≠ 0 := by norm_num [cjchkLC]
  have : ((Nat.factorial (2 * j) : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((Nat.factorial 16 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma cjchk_alg (P F L q Un D : ℝ) (hF : 0 < F) (hL : 0 < L) (hq : 0 < q) (hD : 0 < D)
    (h : P * (D * D) ≤ Un * Un * F * L * L * q ^ 16) : P / (F * L ^ 2 * q ^ 16) ≤ (Un / D) ^ 2 := by
  have h1 : 0 < F * L ^ 2 * q ^ 16 := by positivity
  rw [div_le_iff₀ h1, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

private lemma cjchk_p16 (x : CjchkBox) (h : cjchkP16 x = true) : cjchkGood x := by
  simp only [cjchkP16, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hUn⟩, hP⟩ := h
  have hF0 : (0 : ℝ) < (Nat.factorial 16 : ℝ) := by exact_mod_cast Nat.factorial_pos 16
  have hL0 : (0 : ℝ) < (cjchkLC : ℝ) := by
    have : 0 < cjchkLC := by unfold cjchkLC; norm_num
    exact_mod_cast this
  generalize hF : Nat.factorial 16 = F at hP hF0
  generalize hLC : cjchkLC = LCn at hP hL0
  generalize hPv : cjchkPval (x.K + 1) (x.a0 + x.a1) (x.b0 + x.b1) (x.c0 + x.c1) = Pv at hP
  have hs : (0 : ℝ) < 2 ^ x.K := by positivity
  have hUnR : (0 : ℝ) ≤ 43 * 24 * 2 ^ x.K - 50 * (6 * ((x.a1 : ℝ) - x.a0) + 4 * ((x.b1 : ℝ) - x.b0) +
      3 * ((x.c1 : ℝ) - x.c0)) := by
    have := (Int.cast_le (R := ℝ)).2 hUn
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add, cjchk_S_cast] at this
    linarith
  have hPR : (Pv : ℝ) * ((1200 * 2 ^ x.K) * (1200 * 2 ^ x.K)) ≤
      (43 * 24 * 2 ^ x.K - 50 * (6 * ((x.a1 : ℝ) - x.a0) + 4 * ((x.b1 : ℝ) - x.b0) + 3 * ((x.c1 : ℝ) - x.c0))) *
      (43 * 24 * 2 ^ x.K - 50 * (6 * ((x.a1 : ℝ) - x.a0) + 4 * ((x.b1 : ℝ) - x.b0) + 3 * ((x.c1 : ℝ) - x.c0))) *
        (F : ℝ) * (LCn : ℝ) * (LCn : ℝ) * (2 ^ (x.K + 1)) ^ 16 := by
    have := (Int.cast_le (R := ℝ)).2 hP
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_natCast, cjchk_S_cast,
      Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow] at this
    have e : (2 : ℝ) ^ (16 * (x.K + 1)) = ((2 : ℝ) ^ (x.K + 1)) ^ 16 := by
      rw [← pow_mul, mul_comm (x.K + 1) 16]
    rw [e] at this
    linarith
  apply cjchk_good_of_cert
  set U : ℝ := (43 * 24 * 2 ^ x.K - 50 * (6 * ((x.a1 : ℝ) - x.a0) + 4 * ((x.b1 : ℝ) - x.b0) +
      3 * ((x.c1 : ℝ) - x.c0))) / (1200 * 2 ^ x.K) with hUdef
  have hU0 : 0 ≤ U := div_nonneg hUnR (by positivity)
  apply cj_box_center _ _ U
  · set m : Θ := fun i => (![(x.a0 : ℝ) / 2 ^ x.K, (x.b0 : ℝ) / 2 ^ x.K, (x.c0 : ℝ) / 2 ^ x.K] i +
        ![(x.a1 : ℝ) / 2 ^ x.K, (x.b1 : ℝ) / 2 ^ x.K, (x.c1 : ℝ) / 2 ^ x.K] i) / 2 with hmdef
    have e2 : (2 : ℝ) ^ (x.K + 1) = 2 * 2 ^ x.K := by rw [pow_succ]; ring
    have hm0 : m 0 = ((x.a0 + x.a1 : ℤ) : ℝ) / 2 ^ (x.K + 1) := by
      simp only [hmdef, Matrix.cons_val_zero]; push_cast; rw [e2]; field_simp
    have hm1 : m 1 = ((x.b0 + x.b1 : ℤ) : ℝ) / 2 ^ (x.K + 1) := by
      simp only [hmdef, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; rw [e2]; field_simp
    have hm2 : m 2 = ((x.c0 + x.c1 : ℤ) : ℝ) / 2 ^ (x.K + 1) := by
      simp only [hmdef]; simp; rw [e2]; field_simp
    have hP16 := cjchk_P16 _ _ _ (x.K + 1) m hm0 hm1 hm2
    rw [hPv, hF, hLC] at hP16
    have hn := cj_normSq_le_P16 m
    have key : cjP16 m ≤ U ^ 2 := by
      rw [hP16, hUdef]
      exact cjchk_alg _ _ _ _ _ _ hF0 hL0 (by positivity) (by positivity) hPR
    have h2 : ‖cdG m‖ ^ 2 ≤ U ^ 2 := hn.trans key
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hU0 two_ne_zero).1 h2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hUdef]
    field_simp
    ring_nf
    linarith

/-! ### Recursion -/

private lemma cjchk_leaf (x : CjchkBox) (h : cjchkLeaf x = true) : cjchkGood x := by
  simp only [cjchkLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨-, h⟩) | h
  · exact cjchk_inner x h
  · exact cjchk_lemS x h
  · exact cjchk_p16 x h

private lemma cjchk_split (x : CjchkBox) (h1 : cjchkGood (cjchkKid1 x)) (h2 : cjchkGood (cjchkKid2 x)) :
    cjchkGood x := by
  intro y hy
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hy
  have e : (2 : ℝ) ^ (x.K + 1) = 2 * 2 ^ x.K := by rw [pow_succ]; ring
  have hD : cjchkDir x = 0 ∨ cjchkDir x = 1 ∨ cjchkDir x = 2 ∨
      (cjchkDir x ≠ 0 ∧ cjchkDir x ≠ 1 ∧ cjchkDir x ≠ 2) := by omega
  rcases hD with hd | hd | hd | ⟨hd0, hd1, hd2⟩
  · rcases le_total (2 ^ (x.K + 1) * y 0) ((x.a0 + x.a1 : ℤ) : ℝ) with h | h
    · apply h1 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid1, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · apply h2 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid2, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rcases le_total (2 ^ (x.K + 1) * y 1) ((x.b0 + x.b1 : ℤ) : ℝ) with h | h
    · apply h1 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid1, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · apply h2 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid2, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rcases le_total (2 ^ (x.K + 1) * y 2) ((x.c0 + x.c1 : ℤ) : ℝ) with h | h
    · apply h1 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid1, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · apply h2 y
      simp (config := {decide := true}) only [cjchkMem, cjchkKid2, hd, ↓reduceIte]
      push_cast at h ⊢; rw [e] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · apply h1 y
    simp only [cjchkMem, cjchkKid1, hd0, hd1, hd2, ↓reduceIte]
    push_cast; rw [e]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma cjchk_rec (d : ℕ) : ∀ x : CjchkBox, cjchkRec d x = true → cjchkGood x := by
  induction d with
  | zero => exact cjchk_leaf
  | succ n ih =>
    intro x h
    have h' : (cjchkLeaf x || (cjchkRec n (cjchkKid1 x) && cjchkRec n (cjchkKid2 x))) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with h' | ⟨h1, h2⟩
    · exact cjchk_leaf x h'
    · exact cjchk_split x (ih _ h1) (ih _ h2)

/-! ## API for leaves split into several declarations

A leaf box `x0` can be cut along the checker's own splitting tree: `cjchkPath p x0` is the sub-box reached by the
path `p` (`false` = `cjchkKid1`, `true` = `cjchkKid2`). Prove each part with
`cj_chk_good_of_rec d _ (by decide +kernel)` (one declaration each), glue with `cj_chk_good_split`, and conclude
with `cj_chk_cert_of_good`. The Python mirror prints such a cut and the Lean text. -/

/-- The sub-box reached along a path of the splitting tree. -/
def cjchkPath (p : List Bool) : CjchkBox → CjchkBox :=
  List.rec (motive := fun _ => CjchkBox → CjchkBox) (fun x => x)
    (fun b _ ih x => ih (if b then cjchkKid2 x else cjchkKid1 x)) p

theorem cj_chk_good_of_rec (d : ℕ) (x : CjchkBox) (h : cjchkRec d x = true) : cjchkGood x :=
  cjchk_rec d x h

private lemma cjchk_path_append (p : List Bool) (b : Bool) :
    ∀ x, cjchkPath (p ++ [b]) x = if b then cjchkKid2 (cjchkPath p x) else cjchkKid1 (cjchkPath p x) := by
  induction p with
  | nil => intro x; rfl
  | cons a p ih => intro x; exact ih _

theorem cj_chk_good_split (x : CjchkBox) (p : List Bool) (h1 : cjchkGood (cjchkPath (p ++ [false]) x))
    (h2 : cjchkGood (cjchkPath (p ++ [true]) x)) : cjchkGood (cjchkPath p x) := by
  rw [cjchk_path_append] at h1 h2
  exact cjchk_split _ h1 h2

theorem cj_chk_cert_of_good (K : ℕ) (a0 b0 c0 a1 b1 c1 : ℤ) (h : cjchkGood ⟨K, a0, b0, c0, a1, b1, c1⟩) :
    CjBoxSupCert ![(a0 : ℝ) / 2 ^ K, (b0 : ℝ) / 2 ^ K, (c0 : ℝ) / 2 ^ K]
      ![(a1 : ℝ) / 2 ^ K, (b1 : ℝ) / 2 ^ K, (c1 : ℝ) / 2 ^ K] := by
  intro y hy
  apply h y
  have hs : (0 : ℝ) < 2 ^ K := by positivity
  obtain ⟨ha0, ha1⟩ := hy 0
  obtain ⟨hb0, hb1⟩ := hy 1
  obtain ⟨hc0, hc1⟩ := hy 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ha0 ha1 hb0 hb1 hc0 hc1
  rw [div_le_iff₀ hs] at ha0 hb0 hc0
  rw [le_div_iff₀ hs] at ha1 hb1 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

theorem cj_chk_sup_sound (K : ℕ) (lo hi : Fin 3 → ℤ) (d : ℕ) (h : cjChkSup K lo hi d = true) :
    CjBoxSupCert (fun i => (lo i : ℝ) / 2 ^ K) (fun i => (hi i : ℝ) / 2 ^ K) := by
  have h' : cjchkRec d ⟨K, lo 0, lo 1, lo 2, hi 0, hi 1, hi 2⟩ = true := by simpa [cjChkSup] using h
  have hg := cjchk_rec d _ h'
  intro y hy
  apply hg y
  have hs : (0 : ℝ) < 2 ^ K := by positivity
  obtain ⟨ha0, ha1⟩ := hy 0
  obtain ⟨hb0, hb1⟩ := hy 1
  obtain ⟨hc0, hc1⟩ := hy 2
  rw [div_le_iff₀ hs] at ha0 hb0 hc0
  rw [le_div_iff₀ hs] at ha1 hb1 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

end GwPaper.Cr

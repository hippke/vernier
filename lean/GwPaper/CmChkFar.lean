-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmBoxLb
import GwPaper.CmBoxInt
import GwPaper.CmBoxSplit
import GwPaper.CmBoxV

/-!
# CmChkFar: kernel checker for the far box trees (package; the DEF BODY is not frozen)

`cmChkFar K lo hi cert S20 S32 = true` certifies, for the box `B = [lo/2^K, hi/2^K]` (integer corners, scale `2^K`):
`∫_{cmFar ∩ B} ‖G‖^20 ≤ S20/2^K` and `∫_{cmFar ∩ B} ‖G‖^32 ≤ S32/2^K` (`cm_chk_far_sound`, frozen; the leaves
`CmFarSlab*` are plain integral facts and do not depend on the body).

The skeleton placeholder body `false` is replaced by the real checker below (the signature of `cmChkFar` and the
soundness theorem are frozen, the body is not).

## Implemented checker (exact)
* `cert = J :: fuel :: words`. `J`: breakpoints of the Lemma-S pieces on the grid `v ∈ 2^-J ℤ`, field width `J + 2`
  bits. `fuel`: bound on the tree depth (`depth + 1` suffices). `words`: the preorder field stream, packed (a word with
  `k` fields `f₀ … f_{k-1}` is `2^(k(J+2)) + Σ fᵢ 2^(i(J+2))`, read from the low end, `cmcfRd`). Codes:
  `0` leaf: all 8 corners have `cdV ≤ 6`, contributes `(0, 0)` (`cm_box_far_empty`);
  `1/2/3` split coordinate `0/1/2` at the floor midpoint (`cm_box_split`);
  `4` leaf with `U = 1` (`cd_norm_G_le_one`);
  `5 f1 … f6 g0 g2 g4 g6` leaf with the seven pieces of `LbBox`: breakpoints `-1 ≤ p1 ≤ … ≤ p6 ≤ 1`,
  `pᵢ = fᵢ/2^J - 1`, i.e. `[-1, sa]` (type 4: `φ' > 0, φ'' ≤ 0`), `[sa, sb]` (root range, trivial), `[sb, mm]`
  (type 3), `[mm, mp]` (`φ''` gap, trivial), `[mp, rlo]` (type 5), `[rlo, rhi]` (trivial), `[rhi, 1]` (type 2),
  candidate lengths `ℓ = (g - 1)/2^J` for the typed pieces. The generator finds them by bisection exactly as `LbBox`;
  the kernel only VERIFIES the `CmBoxPiece` disjunct of each typed piece (`cmcfSide`, `cmcfSubT`, corner forms
  `cmLmin/cmLmax` with cleared denominators) and falls back to the trivial `ℓ = β - α` if it fails, so a bad
  certificate costs tightness, never soundness. `U = ½ Σ ℓ` (`cm_box_sup_pieces`); the leaf adds
  `⌈vol · U^20⌉`, `⌈vol · U^32⌉` at scale `2^K` (`cm_box_lint`, `cmcfCon`).
* Arithmetic: all hot arithmetic is on pairs of naturals (`CmcfZ`, value `p - q`) with explicit `Nat.add/mul/ble`,
  boxes as natural corners with fixed offsets `|lo i|` (`CmcfB`); the kernel evaluates this with GMP. Signed `Int`
  arithmetic was about 5-10x more expensive in time and kernel memory (measured 2026-12-23).
* Soundness: `cmcf_len_piece` (one verified piece), `cmcf_fin_sup` (the seven pieces), `cmcf_near_empty`,
  `cmcf_con_le` (rounding up), `cmcf_step_sound` / `cmcf_walk_sound` (induction on the fuel), `cmcf_root_box`.
* Measured cost (loaded machine, 2026-12-24): the slab-0 tree at the prototype's resolution (4695 leaves,
  `K = 34`, `J = 16`, 502 words of 100 fields): 7.4 s of kernel time, peak 1.54 GB anonymous memory (5.76 GB RSS
  including the memory-mapped oleans), i.e. about 0.27 MB per leaf: keep one `decide +kernel` at ≲ 4000 leaves.
* Usage in a leaf: `cm_chk_far_sound K lo hi cert S20 S32 (by decide +kernel)` with `lo, hi` given as
  `![…]` integer vectors; rewrite `cmSlab k` (or a sub-box from `cm_box_split`) to the `cmBox (lo/2^K) (hi/2^K)` form.

## Reference algorithm (float prototype)
The certificate generator follows `LbBox`: `φ''`-sign regions `v ≥ -b₀/(3c₁)` (`φ'' ≥ 0`, rounded up to the grid) and
`v ≤ -b₁/(3c₀)` (`φ'' ≤ 0`, rounded down and clipped to `[-1, 1]`) with the gap as a trivial piece; in each region
the root range of `φ'` over the box by bisection of `dmax/dmin` (`cmLmax/cmLmin` of `cmDC v`); sublevel lengths by
bisection of `2 ≤ cmLmin (cmIC …)` resp. `2 ≤ -cmLmax (cmIC …)`. With `J = 16` the integer sums agree with the float
prototype (slab 0: quarter `0.2099` / `0.00453` against `0.8089/4`, `0.01806/4`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## The checker

All arithmetic is on pairs of naturals (`CmcfZ`, value `p - q`) with explicit `Nat.add`/`Nat.mul`/`Nat.ble`, so that
the kernel evaluates it with its GMP-accelerated `Nat` primitives (signed `Int` arithmetic costs about ten times more
time and kernel memory, measured on 2026-12-23). -/

/-- A signed integer `p - q` as a pair of naturals. -/
structure CmcfZ where
  p : ℕ
  q : ℕ

/-- Value of a pair. -/
def CmcfZ.v (x : CmcfZ) : ℤ := (x.p : ℤ) - x.q

def cmcfC (k : ℕ) : CmcfZ := ⟨k, 0⟩
def cmcfAdd (x y : CmcfZ) : CmcfZ := ⟨Nat.add x.p y.p, Nat.add x.q y.q⟩
def cmcfSub (x y : CmcfZ) : CmcfZ := ⟨Nat.add x.p y.q, Nat.add x.q y.p⟩
def cmcfNeg (x : CmcfZ) : CmcfZ := ⟨x.q, x.p⟩
def cmcfMul (x y : CmcfZ) : CmcfZ :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.q y.q), Nat.add (Nat.mul x.p y.q) (Nat.mul x.q y.p)⟩
def cmcfSc (k : ℕ) (x : CmcfZ) : CmcfZ := ⟨Nat.mul k x.p, Nat.mul k x.q⟩
def cmcfSq (x : CmcfZ) : CmcfZ :=
  ⟨Nat.add (Nat.mul x.p x.p) (Nat.mul x.q x.q), Nat.mul 2 (Nat.mul x.p x.q)⟩
/-- `0 ≤ x`. -/
def cmcfNN (x : CmcfZ) : Bool := Nat.ble x.q x.p
/-- `x ≤ y`. -/
def cmcfLe (x y : CmcfZ) : Bool := Nat.ble (Nat.add x.p y.q) (Nat.add y.p x.q)
/-- `x < y`. -/
def cmcfLt (x y : CmcfZ) : Bool := Nat.blt (Nat.add x.p y.q) (Nat.add y.p x.q)

/-- `p0 (x - ox) + p1 (y - oy) + p2 (z - oz)` as a pair. -/
def cmcfLin (p0 p1 p2 : CmcfZ) (x ox y oy z oz : ℕ) : CmcfZ :=
  ⟨Nat.add (Nat.add (Nat.add (Nat.mul p0.p x) (Nat.mul p0.q ox)) (Nat.add (Nat.mul p1.p y) (Nat.mul p1.q oy)))
      (Nat.add (Nat.mul p2.p z) (Nat.mul p2.q oz)),
    Nat.add (Nat.add (Nat.add (Nat.mul p0.p ox) (Nat.mul p0.q x)) (Nat.add (Nat.mul p1.p oy) (Nat.mul p1.q y)))
      (Nat.add (Nat.mul p2.p oz) (Nat.mul p2.q z))⟩

/-- A box with natural corners and offsets: coordinate `i` ranges over `[lo - o, hi - o]` (real box: divide by the
scale `S = 2^K`). -/
structure CmcfB where
  a0 : ℕ
  a1 : ℕ
  b0 : ℕ
  b1 : ℕ
  c0 : ℕ
  c1 : ℕ
  oa : ℕ
  ob : ℕ
  oc : ℕ

/-- `S · t · min_{box} (p · y)` for coefficients `p / t` (`cmLmin` with cleared denominators). -/
def CmcfB.L (bx : CmcfB) (p0 p1 p2 : CmcfZ) : CmcfZ :=
  cmcfLin p0 p1 p2 (bif cmcfNN p0 then bx.a0 else bx.a1) bx.oa (bif cmcfNN p1 then bx.b0 else bx.b1) bx.ob
    (bif cmcfNN p2 then bx.c0 else bx.c1) bx.oc

/-- `cmLmax` with cleared denominators. -/
def CmcfB.H (bx : CmcfB) (p0 p1 p2 : CmcfZ) : CmcfZ :=
  cmcfLin p0 p1 p2 (bif cmcfNN p0 then bx.a1 else bx.a0) bx.oa (bif cmcfNN p1 then bx.b1 else bx.b0) bx.ob
    (bif cmcfNN p2 then bx.c1 else bx.c0) bx.oc

/-- `φ'` at `v = m/N`: coefficients `(N², 2mN, 3m²)/N²` (`cmDC`). -/
def cmcfDCL (bx : CmcfB) (N : ℕ) (m : CmcfZ) : CmcfZ :=
  bx.L (cmcfC (Nat.mul N N)) (cmcfSc (Nat.mul 2 N) m) (cmcfSc 3 (cmcfSq m))
def cmcfDCH (bx : CmcfB) (N : ℕ) (m : CmcfZ) : CmcfZ :=
  bx.H (cmcfC (Nat.mul N N)) (cmcfSc (Nat.mul 2 N) m) (cmcfSc 3 (cmcfSq m))
/-- `φ''` at `v = m/N`: coefficients `(0, 2N, 6m)/N` (`cmDDC`). -/
def cmcfDDL (bx : CmcfB) (N : ℕ) (m : CmcfZ) : CmcfZ := bx.L (cmcfC 0) (cmcfC (Nat.mul 2 N)) (cmcfSc 6 m)
def cmcfDDH (bx : CmcfB) (N : ℕ) (m : CmcfZ) : CmcfZ := bx.H (cmcfC 0) (cmcfC (Nat.mul 2 N)) (cmcfSc 6 m)
/-- `φ(w/N) - φ(u/N)`: coefficients `((w-u)N², (w²-u²)N, w³-u³)/N³` (`cmIC`). -/
def cmcfICL (bx : CmcfB) (N : ℕ) (u w : CmcfZ) : CmcfZ :=
  bx.L (cmcfSc (Nat.mul N N) (cmcfSub w u)) (cmcfSc N (cmcfSub (cmcfSq w) (cmcfSq u)))
    (cmcfSub (cmcfMul w (cmcfSq w)) (cmcfMul u (cmcfSq u)))
def cmcfICH (bx : CmcfB) (N : ℕ) (u w : CmcfZ) : CmcfZ :=
  bx.H (cmcfSc (Nat.mul N N) (cmcfSub w u)) (cmcfSc N (cmcfSub (cmcfSq w) (cmcfSq u)))
    (cmcfSub (cmcfMul w (cmcfSq w)) (cmcfMul u (cmcfSq u)))

/-- Sublevel condition of a monotone piece `[α, β]` (grid `1/N`) of type `typ`, length `l/N`, `q = 2 S N³`:
types 2, 3 measure from `α`, types 4, 5 from `β` (the `CmBoxPiece` disjuncts 2-5). -/
def cmcfSubT (bx : CmcfB) (N q : ℕ) (typ : ℕ) (α β : CmcfZ) (l : ℕ) : Bool :=
  match typ with
  | 2 => cmcfLe (cmcfC q) (cmcfICL bx N α ⟨Nat.add α.p l, α.q⟩)
  | 3 => cmcfLe (cmcfC q) (cmcfNeg (cmcfICH bx N α ⟨Nat.add α.p l, α.q⟩))
  | 4 => cmcfLe (cmcfC q) (cmcfICL bx N ⟨β.p, Nat.add β.q l⟩ β)
  | 5 => cmcfLe (cmcfC q) (cmcfNeg (cmcfICH bx N ⟨β.p, Nat.add β.q l⟩ β))
  | _ => false

/-- Sign conditions of a monotone piece of type `typ`. -/
def cmcfSide (bx : CmcfB) (N : ℕ) (typ : ℕ) (α β : CmcfZ) : Bool :=
  match typ with
  | 2 => cmcfLt (cmcfC 0) (cmcfDCL bx N α) && cmcfNN (cmcfDDL bx N α) && cmcfNN (cmcfDDL bx N β)
  | 3 => cmcfLt (cmcfDCH bx N α) (cmcfC 0) && cmcfLe (cmcfDDH bx N α) (cmcfC 0) &&
      cmcfLe (cmcfDDH bx N β) (cmcfC 0)
  | 4 => cmcfLt (cmcfC 0) (cmcfDCL bx N β) && cmcfLe (cmcfDDH bx N α) (cmcfC 0) &&
      cmcfLe (cmcfDDH bx N β) (cmcfC 0)
  | 5 => cmcfLt (cmcfDCH bx N β) (cmcfC 0) && cmcfNN (cmcfDDL bx N α) && cmcfNN (cmcfDDL bx N β)
  | _ => false

/-- Verified length (grid `1/N`) of the piece `[a/N - 1, b/N - 1]`: `g - 1` if `g ≠ 0` and the piece passes its
test with that length, else the trivial `b - a`. -/
def cmcfLen (bx : CmcfB) (N q : ℕ) (typ : ℕ) (a b g : ℕ) : ℕ :=
  bif !(Nat.beq g 0) && cmcfSide bx N typ ⟨a, N⟩ ⟨b, N⟩ && cmcfSubT bx N q typ ⟨a, N⟩ ⟨b, N⟩ (Nat.sub g 1)
  then Nat.sub g 1 else Nat.sub b a

/-- Seven pieces with breakpoints `0 ≤ f1 ≤ … ≤ f6 ≤ 2N` (value `fᵢ/N - 1`) of types `4, 0, 3, 0, 5, 0, 2`
(0 = trivial) and certificate lengths `g0, g2, g4, g6`; returns `u = Σ ℓ` with `‖G‖ ≤ u/(2N)` on the box. -/
def cmcfFin (bx : CmcfB) (N q f1 f2 f3 f4 f5 f6 g0 g2 g4 g6 : ℕ) : Option ℕ :=
  bif Nat.ble f1 f2 && Nat.ble f2 f3 && Nat.ble f3 f4 && Nat.ble f4 f5 && Nat.ble f5 f6 &&
      Nat.ble f6 (Nat.mul 2 N) then
    some (cmcfLen bx N q 4 0 f1 g0 + (f2 - f1) + cmcfLen bx N q 3 f2 f3 g2 + (f4 - f3) +
      cmcfLen bx N q 5 f4 f5 g4 + (f6 - f5) + cmcfLen bx N q 2 f6 (Nat.mul 2 N) g6)
  else none

/-- Corner test `cdV (x, y, z)/S ≤ 6`, times `1575 S²`. -/
def cmcfCV (S : ℕ) (x y z : CmcfZ) : Bool :=
  cmcfLe (cmcfAdd (cmcfAdd (cmcfSc 21 (cmcfSq (cmcfAdd (cmcfSc 5 x) (cmcfSc 3 z)))) (cmcfSc 140 (cmcfSq y)))
      (cmcfSc 36 (cmcfSq z))) (cmcfC (Nat.mul 9450 (Nat.mul S S)))

/-- All 8 corners have `cdV ≤ 6` (the box misses `cmFar`). -/
def cmcfNear (S : ℕ) (bx : CmcfB) : Bool :=
  cmcfCV S ⟨bx.a0, bx.oa⟩ ⟨bx.b0, bx.ob⟩ ⟨bx.c0, bx.oc⟩ && cmcfCV S ⟨bx.a0, bx.oa⟩ ⟨bx.b0, bx.ob⟩ ⟨bx.c1, bx.oc⟩ &&
    cmcfCV S ⟨bx.a0, bx.oa⟩ ⟨bx.b1, bx.ob⟩ ⟨bx.c0, bx.oc⟩ && cmcfCV S ⟨bx.a0, bx.oa⟩ ⟨bx.b1, bx.ob⟩ ⟨bx.c1, bx.oc⟩ &&
    cmcfCV S ⟨bx.a1, bx.oa⟩ ⟨bx.b0, bx.ob⟩ ⟨bx.c0, bx.oc⟩ && cmcfCV S ⟨bx.a1, bx.oa⟩ ⟨bx.b0, bx.ob⟩ ⟨bx.c1, bx.oc⟩ &&
    cmcfCV S ⟨bx.a1, bx.oa⟩ ⟨bx.b1, bx.ob⟩ ⟨bx.c0, bx.oc⟩ && cmcfCV S ⟨bx.a1, bx.oa⟩ ⟨bx.b1, bx.ob⟩ ⟨bx.c1, bx.oc⟩

/-- Rounding up `X / D`. -/
def cmcfCeil (X D : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add X D) 1) D

/-- Contribution `(⌈vol · U^20⌉, ⌈vol · U^32⌉)` at scale `S` of a box with `U = u/(2N)`. -/
def cmcfCon (S N : ℕ) (bx : CmcfB) (u : ℕ) : ℕ × ℕ :=
  (cmcfCeil (Nat.mul (Nat.mul (Nat.mul (Nat.sub bx.a1 bx.a0) (Nat.sub bx.b1 bx.b0)) (Nat.sub bx.c1 bx.c0))
      (Nat.pow u 20)) (Nat.mul (Nat.mul S S) (Nat.pow (Nat.mul 2 N) 20)),
    cmcfCeil (Nat.mul (Nat.mul (Nat.mul (Nat.sub bx.a1 bx.a0) (Nat.sub bx.b1 bx.b0)) (Nat.sub bx.c1 bx.c0))
      (Nat.pow u 32)) (Nat.mul (Nat.mul S S) (Nat.pow (Nat.mul 2 N) 32)))

/-- Box with ordered corners. -/
def cmcfOrd (bx : CmcfB) : Bool := Nat.ble bx.a0 bx.a1 && Nat.ble bx.b0 bx.b1 && Nat.ble bx.c0 bx.c1

/-- Leaf with Lemma-S pieces from the certificate data. -/
def cmcfLeafF (S N : ℕ) (bx : CmcfB) (f1 f2 f3 f4 f5 f6 g0 g2 g4 g6 : ℕ) : Option (ℕ × ℕ) :=
  bif cmcfOrd bx then
    match cmcfFin bx N (Nat.mul (Nat.mul 2 S) (Nat.mul (Nat.mul N N) N)) f1 f2 f3 f4 f5 f6 g0 g2 g4 g6 with
    | some u => some (cmcfCon S N bx u)
    | none => none
  else none

/-- Certificate stream: the current word (fields of `b` bits below a sentinel bit) and the remaining words. -/
abbrev CmcfSt := ℕ × List ℕ

/-- Read one `b`-bit field from the stream (fetching the next word when the current one is exhausted). The value
read does not matter for soundness. -/
def cmcfRd (b : ℕ) (st : CmcfSt) : ℕ × CmcfSt :=
  bif Nat.ble st.1 1 then
    (match st.2 with
     | [] => (0, (1, []))
     | w :: r => (Nat.land w (Nat.sub (Nat.shiftLeft 1 b) 1), (Nat.shiftRight w b, r)))
  else (Nat.land st.1 (Nat.sub (Nat.shiftLeft 1 b) 1), (Nat.shiftRight st.1 b, st.2))

/-- Combine the results of two sub-trees. -/
def cmcfJoin (o : Option (CmcfSt × ℕ × ℕ)) (k : CmcfSt → Option (CmcfSt × ℕ × ℕ)) :
    Option (CmcfSt × ℕ × ℕ) :=
  match o with
  | none => none
  | some (r, x, y) =>
    match k r with
    | none => none
    | some (r', x', y') => some (r', x + x', y + y')

/-- One step of the tree walk (`Bool` dispatch for fast kernel evaluation; `ih` walks the sub-trees). Codes (fields
of the stream): `0` leaf missing `cmFar` (corner test), `1, 2, 3` split coordinate `0, 1, 2` at the (floor)
midpoint, `4` leaf with the trivial bound `U = 1`, `5 f1 … f6 g0 g2 g4 g6` leaf with Lemma-S pieces (`cmcfLeafF`).
Returns the rest of the stream and the two sums. -/
def cmcfStep (S N b : ℕ) (ih : CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ)) (st : CmcfSt) (bx : CmcfB) :
    Option (CmcfSt × ℕ × ℕ) :=
  let r0 := cmcfRd b st
  bif Nat.beq r0.1 0 then (bif cmcfOrd bx && cmcfNear S bx then some (r0.2, 0, 0) else none)
  else bif Nat.beq r0.1 1 then
    cmcfJoin (ih r0.2 { bx with a1 := Nat.div (Nat.add bx.a0 bx.a1) 2 })
      (fun st' => ih st' { bx with a0 := Nat.div (Nat.add bx.a0 bx.a1) 2 })
  else bif Nat.beq r0.1 2 then
    cmcfJoin (ih r0.2 { bx with b1 := Nat.div (Nat.add bx.b0 bx.b1) 2 })
      (fun st' => ih st' { bx with b0 := Nat.div (Nat.add bx.b0 bx.b1) 2 })
  else bif Nat.beq r0.1 3 then
    cmcfJoin (ih r0.2 { bx with c1 := Nat.div (Nat.add bx.c0 bx.c1) 2 })
      (fun st' => ih st' { bx with c0 := Nat.div (Nat.add bx.c0 bx.c1) 2 })
  else bif Nat.beq r0.1 4 then
    (bif cmcfOrd bx then some (r0.2, cmcfCon S N bx (Nat.mul 2 N)) else none)
  else bif Nat.beq r0.1 5 then
    (let r1 := cmcfRd b r0.2
     let r2 := cmcfRd b r1.2
     let r3 := cmcfRd b r2.2
     let r4 := cmcfRd b r3.2
     let r5 := cmcfRd b r4.2
     let r6 := cmcfRd b r5.2
     let r7 := cmcfRd b r6.2
     let r8 := cmcfRd b r7.2
     let r9 := cmcfRd b r8.2
     let r10 := cmcfRd b r9.2
     match cmcfLeafF S N bx r1.1 r2.1 r3.1 r4.1 r5.1 r6.1 r7.1 r8.1 r9.1 r10.1 with
     | some t => some (r10.2, t)
     | none => none)
  else none

/-- The walk with fuel `fuel` (`Nat.rec`, so that `cmcfWalk S N b (f + 1) = cmcfStep S N b (cmcfWalk S N b f)`);
the fuel bounds the depth of the tree. -/
def cmcfWalk (S N b : ℕ) (fuel : ℕ) : CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ)) (fun _ _ => none)
    (fun _ ih => cmcfStep S N b ih) fuel

/-- Root box of the certificate: offsets `|lo i|`. -/
def cmcfRoot (lo hi : Fin 3 → ℤ) : CmcfB :=
  ⟨(lo 0 + (lo 0).natAbs).toNat, (hi 0 + (lo 0).natAbs).toNat, (lo 1 + (lo 1).natAbs).toNat,
    (hi 1 + (lo 1).natAbs).toNat, (lo 2 + (lo 2).natAbs).toNat, (hi 2 + (lo 2).natAbs).toNat,
    (lo 0).natAbs, (lo 1).natAbs, (lo 2).natAbs⟩

/-- The root box represents `[lo, hi]` exactly. -/
def cmcfRootOK (lo hi : Fin 3 → ℤ) (bx : CmcfB) : Bool :=
  decide ((bx.a0 : ℤ) - bx.oa = lo 0 ∧ (bx.a1 : ℤ) - bx.oa = hi 0 ∧ (bx.b0 : ℤ) - bx.ob = lo 1 ∧
    (bx.b1 : ℤ) - bx.ob = hi 1 ∧ (bx.c0 : ℤ) - bx.oc = lo 2 ∧ (bx.c1 : ℤ) - bx.oc = hi 2)

/-- Far box-tree checker. Certificate `cert = J :: fuel :: words`: `J` sets the grid `2^-J` of the piece
breakpoints in `v` and the field width `J + 2` bits; `fuel` bounds the depth of the tree; `words` is the preorder
stream of `cmcfStep` codes and leaf data, packed into naturals (`k` fields `f₀, …, f_{k-1}` of a word `w` are
`w = 2^(k(J+2)) + Σ fᵢ 2^(i(J+2))`, read from the low end). -/
def cmChkFar (_K : ℕ) (_lo _hi : Fin 3 → ℤ) (_cert : List ℕ) (_S20 _S32 : ℕ) : Bool :=
  match _cert with
  | J :: fuel :: words =>
    cmcfRootOK _lo _hi (cmcfRoot _lo _hi) &&
      match cmcfWalk (2 ^ _K) (2 ^ J) (J + 2) fuel (1, words) (cmcfRoot _lo _hi) with
      | some (_, t20, t32) => Nat.ble t20 _S20 && Nat.ble t32 _S32
      | none => false
  | _ => false

/-! ## Soundness -/

section Sound

@[simp] lemma cmcf_v_mk (p q : ℕ) : (CmcfZ.v ⟨p, q⟩ : ℤ) = (p : ℤ) - q := rfl
@[simp] lemma cmcf_v_C (k : ℕ) : (cmcfC k).v = k := by simp [cmcfC, CmcfZ.v]
@[simp] lemma cmcf_v_add (x y : CmcfZ) : (cmcfAdd x y).v = x.v + y.v := by
  simp only [cmcfAdd, CmcfZ.v, Nat.add_eq]; push_cast; ring
@[simp] lemma cmcf_v_sub (x y : CmcfZ) : (cmcfSub x y).v = x.v - y.v := by
  simp only [cmcfSub, CmcfZ.v, Nat.add_eq]; push_cast; ring
@[simp] lemma cmcf_v_neg (x : CmcfZ) : (cmcfNeg x).v = -x.v := by
  simp only [cmcfNeg, CmcfZ.v]; ring
@[simp] lemma cmcf_v_mul (x y : CmcfZ) : (cmcfMul x y).v = x.v * y.v := by
  simp only [cmcfMul, CmcfZ.v, Nat.add_eq, Nat.mul_eq]; push_cast; ring
@[simp] lemma cmcf_v_sc (k : ℕ) (x : CmcfZ) : (cmcfSc k x).v = k * x.v := by
  simp only [cmcfSc, CmcfZ.v, Nat.mul_eq]; push_cast; ring
@[simp] lemma cmcf_v_sq (x : CmcfZ) : (cmcfSq x).v = x.v * x.v := by
  simp only [cmcfSq, CmcfZ.v, Nat.add_eq, Nat.mul_eq]; push_cast; ring

lemma cmcf_nn_iff (x : CmcfZ) : cmcfNN x = true ↔ 0 ≤ x.v := by
  simp only [cmcfNN, Nat.ble_eq, CmcfZ.v]; omega
lemma cmcf_le_iff (x y : CmcfZ) : cmcfLe x y = true ↔ x.v ≤ y.v := by
  simp only [cmcfLe, Nat.ble_eq, CmcfZ.v, Nat.add_eq]; omega
lemma cmcf_lt_iff (x y : CmcfZ) : cmcfLt x y = true ↔ x.v < y.v := by
  simp only [cmcfLt, Nat.blt_eq, CmcfZ.v, Nat.add_eq]; omega

lemma cmcf_v_lin (p0 p1 p2 : CmcfZ) (x ox y oy z oz : ℕ) :
    (cmcfLin p0 p1 p2 x ox y oy z oz).v =
      p0.v * ((x : ℤ) - ox) + p1.v * ((y : ℤ) - oy) + p2.v * ((z : ℤ) - oz) := by
  simp only [cmcfLin, CmcfZ.v, Nat.add_eq, Nat.mul_eq]; push_cast; ring

/-- Real corner vector of pairs. -/
def cmcfR (x y z : CmcfZ) (s : ℝ) : Θ := ![(x.v : ℝ) / s, (y.v : ℝ) / s, (z.v : ℝ) / s]

def CmcfB.rlo (bx : CmcfB) (s : ℝ) : Θ := cmcfR ⟨bx.a0, bx.oa⟩ ⟨bx.b0, bx.ob⟩ ⟨bx.c0, bx.oc⟩ s
def CmcfB.rhi (bx : CmcfB) (s : ℝ) : Θ := cmcfR ⟨bx.a1, bx.oa⟩ ⟨bx.b1, bx.ob⟩ ⟨bx.c1, bx.oc⟩ s

lemma cmcf_nn_real (p : CmcfZ) {t : ℝ} (ht : 0 < t) : (0 ≤ (p.v : ℝ) / t) ↔ cmcfNN p = true := by
  rw [cmcf_nn_iff, le_div_iff₀ ht, zero_mul, Int.cast_nonneg_iff]

lemma cmcf_term (p : CmcfZ) (x y o : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (P X Y : ℝ)
    (hP : P = (p.v : ℝ) / t) (hX : X = (((x : ℤ) - o : ℤ) : ℝ) / s) (hY : Y = (((y : ℤ) - o : ℤ) : ℝ) / s) :
    P * (if 0 ≤ P then X else Y) =
      ((p.v * (((bif cmcfNN p then x else y : ℕ) : ℤ) - o) : ℤ) : ℝ) / (s * t) := by
  subst hP hX hY
  have hs' := hs.ne'; have ht' := ht.ne'
  by_cases h : cmcfNN p = true
  · rw [h]; simp only [Bool.cond_true]
    split_ifs with hc
    · field_simp; push_cast; ring
    · exact absurd ((cmcf_nn_real p ht).2 h) hc
  · rw [Bool.not_eq_true] at h
    rw [h]; simp only [Bool.cond_false]
    split_ifs with hc
    · exact absurd ((cmcf_nn_real p ht).1 hc) (by simp [h])
    · field_simp; push_cast; ring

lemma cmcf_L_eq (bx : CmcfB) (p0 p1 p2 : CmcfZ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cmLmin (bx.rlo s) (bx.rhi s) ![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] =
      ((bx.L p0 p1 p2).v : ℝ) / (s * t) := by
  unfold cmLmin
  rw [Fin.sum_univ_three,
    cmcf_term p0 bx.a0 bx.a1 bx.oa hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 0)
      (bx.rlo s 0) (bx.rhi s 0) rfl rfl rfl,
    cmcf_term p1 bx.b0 bx.b1 bx.ob hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 1)
      (bx.rlo s 1) (bx.rhi s 1) rfl rfl rfl,
    cmcf_term p2 bx.c0 bx.c1 bx.oc hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 2)
      (bx.rlo s 2) (bx.rhi s 2) rfl rfl rfl,
    ← add_div, ← add_div, CmcfB.L, cmcf_v_lin]
  push_cast; ring

lemma cmcf_H_eq (bx : CmcfB) (p0 p1 p2 : CmcfZ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cmLmax (bx.rlo s) (bx.rhi s) ![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] =
      ((bx.H p0 p1 p2).v : ℝ) / (s * t) := by
  unfold cmLmax
  rw [Fin.sum_univ_three,
    cmcf_term p0 bx.a1 bx.a0 bx.oa hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 0)
      (bx.rhi s 0) (bx.rlo s 0) rfl rfl rfl,
    cmcf_term p1 bx.b1 bx.b0 bx.ob hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 1)
      (bx.rhi s 1) (bx.rlo s 1) rfl rfl rfl,
    cmcf_term p2 bx.c1 bx.c0 bx.oc hs ht (![(p0.v : ℝ) / t, (p1.v : ℝ) / t, (p2.v : ℝ) / t] 2)
      (bx.rhi s 2) (bx.rlo s 2) rfl rfl rfl,
    ← add_div, ← add_div, CmcfB.H, cmcf_v_lin]
  push_cast; ring

lemma cmcf_dc_vec (N : ℕ) (hN : 0 < N) (m : CmcfZ) :
    cmDC ((m.v : ℝ) / N) = ![((cmcfC (Nat.mul N N)).v : ℝ) / ((N : ℝ) * N),
      ((cmcfSc (Nat.mul 2 N) m).v : ℝ) / ((N : ℝ) * N), ((cmcfSc 3 (cmcfSq m)).v : ℝ) / ((N : ℝ) * N)] := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  funext i; fin_cases i <;> simp [cmDC, Nat.mul_eq] <;> field_simp

lemma cmcf_ddc_vec (N : ℕ) (hN : 0 < N) (m : CmcfZ) :
    cmDDC ((m.v : ℝ) / N) = ![((cmcfC 0).v : ℝ) / (N : ℝ),
      ((cmcfC (Nat.mul 2 N)).v : ℝ) / (N : ℝ), ((cmcfSc 6 m).v : ℝ) / (N : ℝ)] := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  funext i; fin_cases i <;> simp [cmDDC, Nat.mul_eq] <;> field_simp

lemma cmcf_ic_vec (N : ℕ) (hN : 0 < N) (u w : CmcfZ) :
    cmIC ((u.v : ℝ) / N) ((w.v : ℝ) / N) = ![((cmcfSc (Nat.mul N N) (cmcfSub w u)).v : ℝ) / ((N : ℝ) * N * N),
      ((cmcfSc N (cmcfSub (cmcfSq w) (cmcfSq u))).v : ℝ) / ((N : ℝ) * N * N),
      ((cmcfSub (cmcfMul w (cmcfSq w)) (cmcfMul u (cmcfSq u))).v : ℝ) / ((N : ℝ) * N * N)] := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  funext i; fin_cases i <;> simp [cmIC, Nat.mul_eq] <;> field_simp

end Sound

lemma cmcf_add_l {N : ℕ} (a l : ℕ) :
    (CmcfZ.v ⟨a, N⟩ : ℝ) / N + (l : ℝ) / N = (CmcfZ.v ⟨Nat.add a l, N⟩ : ℝ) / N := by
  simp only [cmcf_v_mk, Nat.add_eq]; push_cast; ring
lemma cmcf_sub_l {N : ℕ} (b l : ℕ) :
    (CmcfZ.v ⟨b, N⟩ : ℝ) / N - (l : ℝ) / N = (CmcfZ.v ⟨b, Nat.add N l⟩ : ℝ) / N := by
  simp only [cmcf_v_mk, Nat.add_eq]; push_cast; ring

section Sound2

variable (bx : CmcfB) {S N : ℕ} (hS : 0 < S) (hN : 0 < N)
include hS hN

lemma cmcf_dcl_eq (m : CmcfZ) :
    cmLmin (bx.rlo S) (bx.rhi S) (cmDC ((m.v : ℝ) / N)) = ((cmcfDCL bx N m).v : ℝ) / (S * (N * N)) := by
  rw [cmcf_dc_vec N hN m, cmcf_L_eq bx _ _ _ (by positivity) (by positivity)]; rfl
lemma cmcf_dch_eq (m : CmcfZ) :
    cmLmax (bx.rlo S) (bx.rhi S) (cmDC ((m.v : ℝ) / N)) = ((cmcfDCH bx N m).v : ℝ) / (S * (N * N)) := by
  rw [cmcf_dc_vec N hN m, cmcf_H_eq bx _ _ _ (by positivity) (by positivity)]; rfl
lemma cmcf_ddl_eq (m : CmcfZ) :
    cmLmin (bx.rlo S) (bx.rhi S) (cmDDC ((m.v : ℝ) / N)) = ((cmcfDDL bx N m).v : ℝ) / (S * N) := by
  rw [cmcf_ddc_vec N hN m, cmcf_L_eq bx _ _ _ (by positivity) (by positivity)]; rfl
lemma cmcf_ddh_eq (m : CmcfZ) :
    cmLmax (bx.rlo S) (bx.rhi S) (cmDDC ((m.v : ℝ) / N)) = ((cmcfDDH bx N m).v : ℝ) / (S * N) := by
  rw [cmcf_ddc_vec N hN m, cmcf_H_eq bx _ _ _ (by positivity) (by positivity)]; rfl
lemma cmcf_icl_eq (u w : CmcfZ) :
    cmLmin (bx.rlo S) (bx.rhi S) (cmIC ((u.v : ℝ) / N) ((w.v : ℝ) / N)) =
      ((cmcfICL bx N u w).v : ℝ) / (S * (N * N * N)) := by
  rw [cmcf_ic_vec N hN u w, cmcf_L_eq bx _ _ _ (by positivity) (by positivity)]; rfl
lemma cmcf_ich_eq (u w : CmcfZ) :
    cmLmax (bx.rlo S) (bx.rhi S) (cmIC ((u.v : ℝ) / N) ((w.v : ℝ) / N)) =
      ((cmcfICH bx N u w).v : ℝ) / (S * (N * N * N)) := by
  rw [cmcf_ic_vec N hN u w, cmcf_H_eq bx _ _ _ (by positivity) (by positivity)]; rfl

/-- Soundness of one verified piece. -/
lemma cmcf_len_piece (q : ℕ) (hq : (q : ℝ) = 2 * S * (N * N * N)) (typ a b g : ℕ) (hab : a ≤ b) :
    CmBoxPiece (bx.rlo S) (bx.rhi S) ((CmcfZ.v ⟨a, N⟩ : ℝ) / N) ((CmcfZ.v ⟨b, N⟩ : ℝ) / N)
      ((cmcfLen bx N q typ a b g : ℕ) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hD1 : (0 : ℝ) < S * N := by positivity
  have hD2 : (0 : ℝ) < S * (N * N) := by positivity
  have hD3 : (0 : ℝ) < S * (N * N * N) := by positivity
  have hαβ : (CmcfZ.v ⟨a, N⟩ : ℝ) / N ≤ (CmcfZ.v ⟨b, N⟩ : ℝ) / N := by
    apply div_le_div_of_nonneg_right _ hNr.le
    simp only [cmcf_v_mk]; push_cast; exact_mod_cast (by omega : (a : ℤ) - N ≤ b - N)
  -- generic transfers
  have pos : ∀ (X : CmcfZ) (D : ℝ), 0 < D → cmcfLt (cmcfC 0) X = true → 0 < (X.v : ℝ) / D := by
    intro X D hD h
    rw [cmcf_lt_iff, cmcf_v_C] at h
    exact div_pos (by exact_mod_cast h) hD
  have neg : ∀ (X : CmcfZ) (D : ℝ), 0 < D → cmcfLt X (cmcfC 0) = true → (X.v : ℝ) / D < 0 := by
    intro X D hD h
    rw [cmcf_lt_iff, cmcf_v_C] at h
    exact div_neg_of_neg_of_pos (by exact_mod_cast h) hD
  have nn : ∀ (X : CmcfZ) (D : ℝ), 0 < D → cmcfNN X = true → 0 ≤ (X.v : ℝ) / D := by
    intro X D hD h
    rw [cmcf_nn_iff] at h
    exact div_nonneg (by exact_mod_cast h) hD.le
  have np : ∀ (X : CmcfZ) (D : ℝ), 0 < D → cmcfLe X (cmcfC 0) = true → (X.v : ℝ) / D ≤ 0 := by
    intro X D hD h
    rw [cmcf_le_iff, cmcf_v_C] at h
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hD.le
  have sl : ∀ (X : CmcfZ), cmcfLe (cmcfC q) X = true → 2 ≤ (X.v : ℝ) / (S * (N * N * N)) := by
    intro X h
    rw [cmcf_le_iff, cmcf_v_C] at h
    have h' : (q : ℝ) ≤ X.v := by exact_mod_cast h
    rw [le_div_iff₀ hD3]; linarith
  have sl' : ∀ (X : CmcfZ), cmcfLe (cmcfC q) (cmcfNeg X) = true → 2 ≤ -((X.v : ℝ) / (S * (N * N * N))) := by
    intro X h
    rw [cmcf_le_iff, cmcf_v_C, cmcf_v_neg] at h
    have h' : (q : ℝ) ≤ -(X.v : ℝ) := by exact_mod_cast h
    rw [← neg_div, le_div_iff₀ hD3]; linarith
  unfold cmcfLen
  cases hc : (!(Nat.beq g 0) && cmcfSide bx N typ ⟨a, N⟩ ⟨b, N⟩ &&
      cmcfSubT bx N q typ ⟨a, N⟩ ⟨b, N⟩ (Nat.sub g 1)) with
  | false =>
    simp only [Bool.cond_false]
    refine ⟨hαβ, by positivity, Or.inl (le_of_eq ?_)⟩
    simp only [cmcf_v_mk, Nat.sub_eq]
    rw [Nat.cast_sub hab]; push_cast; ring
  | true =>
    simp only [Bool.cond_true]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨_, hside⟩, hsub⟩ := hc
    refine ⟨hαβ, by positivity, ?_⟩
    rcases typ with _ | _ | _ | _ | _ | _ | typ
    · simp [cmcfSide] at hside
    · simp [cmcfSide] at hside
    · -- type 2
      simp only [cmcfSide, Bool.and_eq_true] at hside
      obtain ⟨⟨h1, h2⟩, h3⟩ := hside
      simp only [cmcfSubT] at hsub
      right; left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cmcf_dcl_eq bx hS hN]; exact pos _ _ hD2 h1
      · rw [cmcf_ddl_eq bx hS hN]; exact nn _ _ hD1 h2
      · rw [cmcf_ddl_eq bx hS hN]; exact nn _ _ hD1 h3
      · rw [cmcf_add_l, cmcf_icl_eq bx hS hN]; exact sl _ hsub
    · -- type 3
      simp only [cmcfSide, Bool.and_eq_true] at hside
      obtain ⟨⟨h1, h2⟩, h3⟩ := hside
      simp only [cmcfSubT] at hsub
      right; right; left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cmcf_dch_eq bx hS hN]; exact neg _ _ hD2 h1
      · rw [cmcf_ddh_eq bx hS hN]; exact np _ _ hD1 h2
      · rw [cmcf_ddh_eq bx hS hN]; exact np _ _ hD1 h3
      · rw [cmcf_add_l, cmcf_ich_eq bx hS hN]; exact sl' _ hsub
    · -- type 4
      simp only [cmcfSide, Bool.and_eq_true] at hside
      obtain ⟨⟨h1, h2⟩, h3⟩ := hside
      simp only [cmcfSubT] at hsub
      right; right; right; left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cmcf_dcl_eq bx hS hN]; exact pos _ _ hD2 h1
      · rw [cmcf_ddh_eq bx hS hN]; exact np _ _ hD1 h2
      · rw [cmcf_ddh_eq bx hS hN]; exact np _ _ hD1 h3
      · rw [cmcf_sub_l, cmcf_icl_eq bx hS hN]; exact sl _ hsub
    · -- type 5
      simp only [cmcfSide, Bool.and_eq_true] at hside
      obtain ⟨⟨h1, h2⟩, h3⟩ := hside
      simp only [cmcfSubT] at hsub
      right; right; right; right; left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cmcf_dch_eq bx hS hN]; exact neg _ _ hD2 h1
      · rw [cmcf_ddl_eq bx hS hN]; exact nn _ _ hD1 h2
      · rw [cmcf_ddl_eq bx hS hN]; exact nn _ _ hD1 h3
      · rw [cmcf_sub_l, cmcf_ich_eq bx hS hN]; exact sl' _ hsub
    · simp [cmcfSide] at hside

end Sound2

section Sound3

lemma cmcf_len_triv (bx : CmcfB) (N q a b : ℕ) : cmcfLen bx N q 0 a b 0 = b - a := rfl

/-- The verified pieces give a box-uniform bound. -/
lemma cmcf_fin_sup (bx : CmcfB) {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (q : ℕ)
    (hq : (q : ℝ) = 2 * S * (N * N * N)) (f1 f2 f3 f4 f5 f6 g0 g2 g4 g6 u : ℕ)
    (h : cmcfFin bx N q f1 f2 f3 f4 f5 f6 g0 g2 g4 g6 = some u) :
    CmBoxSup (bx.rlo S) (bx.rhi S) ((u : ℝ) / (2 * N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cmcfFin at h
  cases hc : (Nat.ble f1 f2 && Nat.ble f2 f3 && Nat.ble f3 f4 && Nat.ble f4 f5 && Nat.ble f5 f6 &&
      Nat.ble f6 (Nat.mul 2 N)) with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hc
    obtain ⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, h45⟩, h56⟩, h6⟩ := hc
    set L0 := cmcfLen bx N q 4 0 f1 g0
    set L2 := cmcfLen bx N q 3 f2 f3 g2
    set L4 := cmcfLen bx N q 5 f4 f5 g4
    set L6 := cmcfLen bx N q 2 f6 (Nat.mul 2 N) g6
    let pts : List ℕ := [0, f1, f2, f3, f4, f5, f6, Nat.mul 2 N]
    let lens : List ℕ := [L0, f2 - f1, L2, f4 - f3, L4, f6 - f5, L6]
    have key := cm_box_sup_pieces (bx.rlo S) (bx.rhi S) 7
      (fun k => (CmcfZ.v ⟨pts.getD k 0, N⟩ : ℝ) / N) (fun k => ((lens.getD k 0 : ℕ) : ℝ) / N)
      (by simp only [pts, List.getD_cons_zero, cmcf_v_mk]; field_simp; push_cast; ring)
      (by simp only [pts, List.getD_cons_succ, List.getD_cons_zero, cmcf_v_mk, Nat.mul_eq]; push_cast
          field_simp; ring)
      (by
        intro k hk
        interval_cases k
        · exact cmcf_len_piece bx hS hN q hq 4 0 f1 g0 (Nat.zero_le _)
        · have := cmcf_len_piece bx hS hN q hq 0 f1 f2 0 h12
          rwa [cmcf_len_triv] at this
        · exact cmcf_len_piece bx hS hN q hq 3 f2 f3 g2 h23
        · have := cmcf_len_piece bx hS hN q hq 0 f3 f4 0 h34
          rwa [cmcf_len_triv] at this
        · exact cmcf_len_piece bx hS hN q hq 5 f4 f5 g4 h45
        · have := cmcf_len_piece bx hS hN q hq 0 f5 f6 0 h56
          rwa [cmcf_len_triv] at this
        · exact cmcf_len_piece bx hS hN q hq 2 f6 (Nat.mul 2 N) g6 (by rw [Nat.mul_eq]; exact h6))
    convert key using 1
    rw [← h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, lens, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    field_simp
    ring

lemma cmcf_cdV (x y z : CmcfZ) {s : ℝ} (hs : 0 < s) :
    cdV (cmcfR x y z s) =
      ((21 * ((5 * x.v + 3 * z.v) * (5 * x.v + 3 * z.v)) + 140 * (y.v * y.v) + 36 * (z.v * z.v) : ℤ) : ℝ) /
        (1575 * (s * s)) := by
  have hs' := hs.ne'
  simp only [cdV, cmcfR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp
  push_cast
  ring

lemma cmcf_cv_le (x y z : CmcfZ) {S : ℕ} (hS : 0 < S) (h : cmcfCV S x y z = true) :
    cdV (cmcfR x y z S) ≤ cmV1 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  rw [cmcf_cdV x y z hSr, div_le_iff₀ (by positivity), cmV1]
  unfold cmcfCV at h
  rw [cmcf_le_iff] at h
  simp only [cmcf_v_add, cmcf_v_sc, cmcf_v_sq, cmcf_v_C, Nat.mul_eq] at h
  have h' : ((21 * ((5 * x.v + 3 * z.v) * (5 * x.v + 3 * z.v)) + 140 * (y.v * y.v) + 36 * (z.v * z.v) : ℤ) : ℝ)
      ≤ ((9450 * (S * S) : ℕ) : ℝ) := by
    exact_mod_cast (by push_cast at h ⊢; linarith)
  push_cast at h' ⊢
  linarith

lemma cmcf_near_empty (bx : CmcfB) {S : ℕ} (hS : 0 < S) (h : cmcfNear S bx = true) :
    cmFar ∩ cmBox (bx.rlo S) (bx.rhi S) = ∅ := by
  apply cm_box_far_empty
  intro e
  simp only [cmcfNear, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hc : (fun i => if e i = true then bx.rhi (S : ℝ) i else bx.rlo (S : ℝ) i) =
      cmcfR (bif e 0 then ⟨bx.a1, bx.oa⟩ else ⟨bx.a0, bx.oa⟩) (bif e 1 then ⟨bx.b1, bx.ob⟩ else ⟨bx.b0, bx.ob⟩)
        (bif e 2 then ⟨bx.c1, bx.oc⟩ else ⟨bx.c0, bx.oc⟩) S := by
    funext i
    fin_cases i
    · cases h0 : e 0 <;> simp [h0, CmcfB.rlo, CmcfB.rhi, cmcfR]
    · cases h0 : e 1 <;> simp [h0, CmcfB.rlo, CmcfB.rhi, cmcfR]
    · cases h0 : e 2 <;> simp [h0, CmcfB.rlo, CmcfB.rhi, cmcfR]
  rw [hc]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    exact cmcf_cv_le _ _ _ hS (by assumption)

lemma cmcf_ceil_le (X D : ℕ) (hD : 0 < D) : X ≤ D * cmcfCeil X D := by
  change X ≤ D * ((X + D - 1) / D)
  have h1 := Nat.div_add_mod (X + D - 1) D
  have h2 := Nat.mod_lt (X + D - 1) hD
  generalize (X + D - 1) / D = a at *
  generalize (X + D - 1) % D = b at *
  omega

/-- Real form of a leaf contribution. -/
lemma cmcf_con_le (bx : CmcfB) {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (hord : cmcfOrd bx = true) (u k : ℕ) :
    cmBoxVol (bx.rlo S) (bx.rhi S) * ((u : ℝ) / (2 * N)) ^ k ≤
      (cmcfCeil (Nat.mul (Nat.mul (Nat.mul (Nat.sub bx.a1 bx.a0) (Nat.sub bx.b1 bx.b0)) (Nat.sub bx.c1 bx.c0))
        (Nat.pow u k)) (Nat.mul (Nat.mul S S) (Nat.pow (Nat.mul 2 N) k)) : ℝ) / S := by
  simp only [cmcfOrd, Bool.and_eq_true, Nat.ble_eq] at hord
  obtain ⟨⟨ha, hb⟩, hc⟩ := hord
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set V := Nat.mul (Nat.mul (Nat.sub bx.a1 bx.a0) (Nat.sub bx.b1 bx.b0)) (Nat.sub bx.c1 bx.c0) with hV
  set D := Nat.mul (Nat.mul S S) (Nat.pow (Nat.mul 2 N) k) with hDdef
  have hD : 0 < D := by
    simp only [hDdef, Nat.mul_eq, Nat.pow_eq]; positivity
  have hc1 := cmcf_ceil_le (Nat.mul V (Nat.pow u k)) D hD
  set C := cmcfCeil (Nat.mul V (Nat.pow u k)) D with hC
  have hc2 : ((Nat.mul V (Nat.pow u k) : ℕ) : ℝ) ≤ (D : ℝ) * (C : ℝ) := by
    exact_mod_cast hc1
  have hvol : cmBoxVol (bx.rlo S) (bx.rhi S) = (V : ℝ) / (S * S * S) := by
    simp only [cmBoxVol, Fin.prod_univ_three, CmcfB.rlo, CmcfB.rhi, cmcfR, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cmcf_v_mk, hV,
      Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub hc]
    field_simp
    push_cast
    ring
  rw [hvol]
  simp only [hDdef, Nat.mul_eq, Nat.pow_eq] at hc2
  push_cast at hc2
  rw [div_pow, le_div_iff₀ hSr]
  have hpos : (0 : ℝ) < S * S * (2 * N) ^ k := by positivity
  calc (V : ℝ) / (S * S * S) * ((u : ℝ) ^ k / (2 * N) ^ k) * S
      = ((V : ℝ) * (u : ℝ) ^ k) / (S * S * (2 * N) ^ k) := by field_simp
    _ ≤ (C : ℝ) := by
        rw [div_le_iff₀ hpos]; linarith

/-- Integral bound at scale `S`. -/
def CmcfOK (bx : CmcfB) (S k t : ℕ) : Prop :=
  ∫⁻ y in cmFar ∩ cmBox (bx.rlo S) (bx.rhi S), cmF k y ≤ ENNReal.ofReal ((t : ℝ) / S)

lemma cmcf_ok_con (bx : CmcfB) {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (hord : cmcfOrd bx = true) (u : ℕ)
    (hsup : CmBoxSup (bx.rlo S) (bx.rhi S) ((u : ℝ) / (2 * N))) :
    CmcfOK bx S 20 (cmcfCon S N bx u).1 ∧ CmcfOK bx S 32 (cmcfCon S N bx u).2 := by
  have hlo : ∀ i, bx.rlo (S : ℝ) i ≤ bx.rhi (S : ℝ) i := by
    have hSr : (0 : ℝ) < S := by exact_mod_cast hS
    simp only [cmcfOrd, Bool.and_eq_true, Nat.ble_eq] at hord
    obtain ⟨⟨ha, hb⟩, hc⟩ := hord
    intro i
    fin_cases i <;>
      simp only [CmcfB.rlo, CmcfB.rhi, cmcfR, cmcf_v_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      apply div_le_div_of_nonneg_right _ hSr.le <;> push_cast <;> linarith [(by exact_mod_cast ha : (bx.a0 : ℝ) ≤ bx.a1),
        (by exact_mod_cast hb : (bx.b0 : ℝ) ≤ bx.b1), (by exact_mod_cast hc : (bx.c0 : ℝ) ≤ bx.c1)]
  have hU : (0 : ℝ) ≤ (u : ℝ) / (2 * N) := by positivity
  constructor
  · exact (cm_box_lint cmFar _ _ _ 20 hlo hU hsup).trans
      (ENNReal.ofReal_le_ofReal (cmcf_con_le bx hS hN hord u 20))
  · exact (cm_box_lint cmFar _ _ _ 32 hlo hU hsup).trans
      (ENNReal.ofReal_le_ofReal (cmcf_con_le bx hS hN hord u 32))

end Sound3

section Sound4

lemma cmcf_join_some (o : Option (CmcfSt × ℕ × ℕ)) (k : CmcfSt → Option (CmcfSt × ℕ × ℕ)) (r' : CmcfSt)
    (X Y : ℕ) (h : cmcfJoin o k = some (r', X, Y)) :
    ∃ r x y x' y', o = some (r, x, y) ∧ k r = some (r', x', y') ∧ X = x + x' ∧ Y = y + y' := by
  unfold cmcfJoin at h
  rcases o with _ | ⟨r, x, y⟩
  · simp at h
  · rcases hk : k r with _ | ⟨r2, x2, y2⟩
    · simp [hk] at h
    · simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1
      exact ⟨r, x, y, x2, y2, rfl, hk, h2.symm, h3.symm⟩

lemma cmcf_split (bx bxL bxR : CmcfB) {S : ℕ} (i : Fin 3) (t : ℝ) (hL1 : bxL.rlo S = bx.rlo S)
    (hL2 : bxL.rhi S = Function.update (bx.rhi S) i t) (hR1 : bxR.rlo S = Function.update (bx.rlo S) i t)
    (hR2 : bxR.rhi S = bx.rhi S) (k t1 t2 : ℕ) (h1 : CmcfOK bxL S k t1) (h2 : CmcfOK bxR S k t2) :
    CmcfOK bx S k (t1 + t2) := by
  unfold CmcfOK at *
  rw [hL1, hL2] at h1
  rw [hR1, hR2] at h2
  refine (cm_box_split cmFar _ _ i t k).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  push_cast
  ring_nf

lemma cmcf_upd_a1 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with a1 := m } : CmcfB).rhi s = Function.update (bx.rhi s) 0 ((CmcfZ.v ⟨m, bx.oa⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rhi, cmcfR, Function.update]
lemma cmcf_upd_a0 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with a0 := m } : CmcfB).rlo s = Function.update (bx.rlo s) 0 ((CmcfZ.v ⟨m, bx.oa⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rlo, cmcfR, Function.update]
lemma cmcf_upd_b1 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with b1 := m } : CmcfB).rhi s = Function.update (bx.rhi s) 1 ((CmcfZ.v ⟨m, bx.ob⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rhi, cmcfR, Function.update]
lemma cmcf_upd_b0 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with b0 := m } : CmcfB).rlo s = Function.update (bx.rlo s) 1 ((CmcfZ.v ⟨m, bx.ob⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rlo, cmcfR, Function.update]
lemma cmcf_upd_c1 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with c1 := m } : CmcfB).rhi s = Function.update (bx.rhi s) 2 ((CmcfZ.v ⟨m, bx.oc⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rhi, cmcfR, Function.update]
lemma cmcf_upd_c0 (bx : CmcfB) (m : ℕ) (s : ℝ) :
    ({ bx with c0 := m } : CmcfB).rlo s = Function.update (bx.rlo s) 2 ((CmcfZ.v ⟨m, bx.oc⟩ : ℝ) / s) := by
  funext j; fin_cases j <;> simp [CmcfB.rlo, cmcfR, Function.update]

/-- Soundness of the sub-tree results. -/
def CmcfSound (S : ℕ) (w : CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ)) : Prop :=
  ∀ r bx r' t20 t32, w r bx = some (r', t20, t32) → CmcfOK bx S 20 t20 ∧ CmcfOK bx S 32 t32

lemma cmcf_ok_join (bx bxL bxR : CmcfB) {S : ℕ} (i : Fin 3) (t : ℝ) (hL1 : bxL.rlo S = bx.rlo S)
    (hL2 : bxL.rhi S = Function.update (bx.rhi S) i t) (hR1 : bxR.rlo S = Function.update (bx.rlo S) i t)
    (hR2 : bxR.rhi S = bx.rhi S) (w : CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ)) (hw : CmcfSound S w)
    (r r' : CmcfSt) (t20 t32 : ℕ) (h : cmcfJoin (w r bxL) (fun r'' => w r'' bxR) = some (r', t20, t32)) :
    CmcfOK bx S 20 t20 ∧ CmcfOK bx S 32 t32 := by
  obtain ⟨r1, x, y, x', y', h1, h2, rfl, rfl⟩ := cmcf_join_some _ _ _ _ _ h
  obtain ⟨hx, hy⟩ := hw _ _ _ _ _ h1
  obtain ⟨hx', hy'⟩ := hw _ _ _ _ _ h2
  exact ⟨cmcf_split bx bxL bxR i t hL1 hL2 hR1 hR2 20 x x' hx hx',
    cmcf_split bx bxL bxR i t hL1 hL2 hR1 hR2 32 y y' hy hy'⟩

lemma cmcf_step_sound {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (b : ℕ) (w : CmcfSt → CmcfB → Option (CmcfSt × ℕ × ℕ))
    (hw : CmcfSound S w) : CmcfSound S (cmcfStep S N b w) := by
  intro st bx r' t20 t32 h
  simp only [cmcfStep] at h
  generalize cmcfRd b st = r0 at h
  obtain ⟨d, r⟩ := r0
  simp only at h
  cases h0 : Nat.beq d 0 <;> simp only [h0, Bool.cond_true, Bool.cond_false] at h
  swap
  · -- leaf missing `cmFar`
    cases hn : (cmcfOrd bx && cmcfNear S bx) <;> simp only [hn, Bool.cond_true, Bool.cond_false] at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hn
      have he := cmcf_near_empty bx hS hn.2
      unfold CmcfOK
      rw [he, setLIntegral_empty, setLIntegral_empty]
      exact ⟨zero_le, zero_le⟩
  cases h1 : Nat.beq d 1 <;> simp only [h1, Bool.cond_true, Bool.cond_false] at h
  swap
  · exact cmcf_ok_join bx { bx with a1 := Nat.div (Nat.add bx.a0 bx.a1) 2 }
      { bx with a0 := Nat.div (Nat.add bx.a0 bx.a1) 2 } 0 _ rfl
      (cmcf_upd_a1 bx (Nat.div (Nat.add bx.a0 bx.a1) 2) S) (cmcf_upd_a0 bx (Nat.div (Nat.add bx.a0 bx.a1) 2) S)
      rfl w hw r r' t20 t32 h
  cases h2 : Nat.beq d 2 <;> simp only [h2, Bool.cond_true, Bool.cond_false] at h
  swap
  · exact cmcf_ok_join bx { bx with b1 := Nat.div (Nat.add bx.b0 bx.b1) 2 }
      { bx with b0 := Nat.div (Nat.add bx.b0 bx.b1) 2 } 1 _ rfl
      (cmcf_upd_b1 bx (Nat.div (Nat.add bx.b0 bx.b1) 2) S) (cmcf_upd_b0 bx (Nat.div (Nat.add bx.b0 bx.b1) 2) S)
      rfl w hw r r' t20 t32 h
  cases h3 : Nat.beq d 3 <;> simp only [h3, Bool.cond_true, Bool.cond_false] at h
  swap
  · exact cmcf_ok_join bx { bx with c1 := Nat.div (Nat.add bx.c0 bx.c1) 2 }
      { bx with c0 := Nat.div (Nat.add bx.c0 bx.c1) 2 } 2 _ rfl
      (cmcf_upd_c1 bx (Nat.div (Nat.add bx.c0 bx.c1) 2) S) (cmcf_upd_c0 bx (Nat.div (Nat.add bx.c0 bx.c1) 2) S)
      rfl w hw r r' t20 t32 h
  cases h4 : Nat.beq d 4 <;> simp only [h4, Bool.cond_true, Bool.cond_false] at h
  swap
  · -- leaf with `U = 1`
    cases ho : cmcfOrd bx <;> simp only [ho, Bool.cond_true, Bool.cond_false] at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      apply cmcf_ok_con bx hS hN ho
      intro y _
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, div_self (by positivity)]
      exact cd_norm_G_le_one y
  cases h5 : Nat.beq d 5 <;> simp only [h5, Bool.cond_true, Bool.cond_false] at h
  · simp at h
  · -- leaf with pieces
    split at h
    · rename_i t heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold cmcfLeafF at heq
      cases ho : cmcfOrd bx <;> simp only [ho, Bool.cond_true, Bool.cond_false] at heq
      · simp at heq
      · split at heq
        · rename_i u hu
          simp only [Option.some.injEq] at heq
          have key := cmcf_ok_con bx hS hN ho u (cmcf_fin_sup bx hS hN _ ?_ _ _ _ _ _ _ _ _ _ _ u hu)
          · rw [heq] at key; exact key
          · simp only [Nat.mul_eq]; push_cast; ring
        · simp at heq
    · simp at h

lemma cmcf_walk_sound {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (b fuel : ℕ) :
    CmcfSound S (cmcfWalk S N b fuel) := by
  induction fuel with
  | zero => intro r bx r' t20 t32 h; simp [cmcfWalk] at h
  | succ f ih => exact cmcf_step_sound hS hN b _ ih

end Sound4

lemma cmcf_root_box (lo hi : Fin 3 → ℤ) (K : ℕ) (h : cmcfRootOK lo hi (cmcfRoot lo hi) = true) :
    cmBox (fun i => (lo i : ℝ) / 2 ^ K) (fun i => (hi i : ℝ) / 2 ^ K) =
      cmBox ((cmcfRoot lo hi).rlo ((2 ^ K : ℕ) : ℝ)) ((cmcfRoot lo hi).rhi ((2 ^ K : ℕ) : ℝ)) := by
  simp only [cmcfRootOK, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : CmcfZ.v ⟨(cmcfRoot lo hi).a0, (cmcfRoot lo hi).oa⟩ = lo 0 := h1
  have e2 : CmcfZ.v ⟨(cmcfRoot lo hi).a1, (cmcfRoot lo hi).oa⟩ = hi 0 := h2
  have e3 : CmcfZ.v ⟨(cmcfRoot lo hi).b0, (cmcfRoot lo hi).ob⟩ = lo 1 := h3
  have e4 : CmcfZ.v ⟨(cmcfRoot lo hi).b1, (cmcfRoot lo hi).ob⟩ = hi 1 := h4
  have e5 : CmcfZ.v ⟨(cmcfRoot lo hi).c0, (cmcfRoot lo hi).oc⟩ = lo 2 := h5
  have e6 : CmcfZ.v ⟨(cmcfRoot lo hi).c1, (cmcfRoot lo hi).oc⟩ = hi 2 := h6
  congr 1
  · funext i; fin_cases i
    · show (lo 0 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e1]; push_cast; rfl
    · show (lo 1 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e3]; push_cast; rfl
    · show (lo 2 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e5]; push_cast; rfl
  · funext i; fin_cases i
    · show (hi 0 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e2]; push_cast; rfl
    · show (hi 1 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e4]; push_cast; rfl
    · show (hi 2 : ℝ) / 2 ^ K = (CmcfZ.v ⟨_, _⟩ : ℝ) / ((2 ^ K : ℕ) : ℝ)
      rw [e6]; push_cast; rfl


theorem cm_chk_far_sound (K : ℕ) (lo hi : Fin 3 → ℤ) (cert : List ℕ) (S20 S32 : ℕ)
    (h : cmChkFar K lo hi cert S20 S32 = true) :
    (∫⁻ y in cmFar ∩ cmBox (fun i => (lo i : ℝ) / 2 ^ K) (fun i => (hi i : ℝ) / 2 ^ K), cmF 20 y ≤
        ENNReal.ofReal ((S20 : ℝ) / 2 ^ K)) ∧
      ∫⁻ y in cmFar ∩ cmBox (fun i => (lo i : ℝ) / 2 ^ K) (fun i => (hi i : ℝ) / 2 ^ K), cmF 32 y ≤
        ENNReal.ofReal ((S32 : ℝ) / 2 ^ K) := by
  rcases cert with _ | ⟨J, _ | ⟨fuel, words⟩⟩
  · simp [cmChkFar] at h
  · simp [cmChkFar] at h
  simp only [cmChkFar, Bool.and_eq_true] at h
  obtain ⟨hroot, hw⟩ := h
  split at hw
  · rename_i r t20 t32 hwalk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hw
    obtain ⟨h20, h32⟩ := hw
    have hS : 0 < 2 ^ K := by positivity
    have hN : 0 < 2 ^ J := by positivity
    obtain ⟨ok20, ok32⟩ := cmcf_walk_sound hS hN _ _ _ _ _ _ _ hwalk
    unfold CmcfOK at ok20 ok32
    rw [cmcf_root_box lo hi K hroot]
    have hSr : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
    have c : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
    refine ⟨ok20.trans (ENNReal.ofReal_le_ofReal ?_), ok32.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [← c]; exact div_le_div_of_nonneg_right (by exact_mod_cast h20) hSr.le
    · rw [← c]; exact div_le_div_of_nonneg_right (by exact_mod_cast h32) hSr.le
  · simp at hw

end GwPaper.Cr

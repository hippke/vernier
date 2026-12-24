-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sd: certificate data format and the kernel-evaluable dual checker (fully defined, no sorry)


A certificate `c : SdCert` is natural-number data:
* depth `D = Dn / Dd`, budget `Cmax = Cn` paper samples;
* checkpoints `mbs = [mb₁, …, mb_K]` in instants (`mb₀ = 0` is implicit), `K = mbs.length`;
* `M` inclination bins; `bins[i]` = the active edges of bin `i` (so `bins.length = M`);
* weights `w = wN / wDen` with `wDen = M · wCap` (so the packing capacity `1/M` is `wCap / wDen`);
* every real number of the dual on the common scale `SC = wDen · 2^40`:
  `ν_j = nuN_j / SC`, `U_miss = - UN / SC`, `D_neg = - DnegN / SC`, `Λ = LN / (LD · SC)`.

An edge `r : SdEdge` (shell `(a, b]` in checkpoint indices, `a ≤ b < K`, uses checkpoint `mbs[b]`, i.e.
`mb (b+1)` of `S2CertAt`) carries the rational data of its `EdgeQ` (`SdEdge.toEdgeQ`):
`lamLo = lamLoN / 2^32`, `lamHi = lamHiN / 2^32`, `t = tN / tD`, `s = sN / 2^40`, `p0 = p0N / 1000`,
`cF = lamCert / mbB`, `u = - uN / 2^40`, `sAct = sZ / 2^40`.

`sdCheck c = true` checks, in natural/integer arithmetic only (so `decide +kernel` evaluates it with the
kernel's GMP-accelerated `Nat` primitives), every clause of `S2CertAt (Dn/Dd) Cn` except `EdgeValid`:
1. `0 < Dn`, `0 < Dd`, `0 < M`, `0 < wCap`, `wDen = M · wCap`, `0 < LN`, `0 < LD`, `bins.length = M`,
   `0 < K`, `nuN.length = K`;
2. checkpoints: `0 < mb₁ ≤ mb₂ ≤ … ≤ mb_K ≤ nInst`;
3. per edge `r` in `bins[i]`: `r.i = i`, `r.a ≤ r.b < K`, `r.mbB = mbs[r.b]`, and the exact rational
   λ-range clauses `lamLo ≤ lamGW mbB D (i/M)`, `lamGW mbB D ((i+1)/M) ≤ lamHi`, cross-multiplied
   (`lamGW mb D (i/M) = 15 mb ((M²+i²)² + 4 i² M²) Dd² / (296000 M⁴ Dn²)`);
4. interval packing, per bin and only at the shell starts (the load `v ↦ Σ_{a ≤ v ≤ b} wN` is maximal at
   some shell start): `∀ r ∈ bins[i], Σ_{r' ∈ bins[i], r'.a ≤ r.a ≤ r'.b} wN r' ≤ wCap`;
5. `U_miss`: `Σ wN uN ≤ UN`;
6. suffix Abel: `∀ r < K, Σ_{j ≥ r} nuN_j - DnegN ≤ Σ_{edges with a ≤ r ≤ b} wN · sZ` (in `ℤ`; for `a ≤ b`
   the set `{r ≤ b}` minus `{r + 1 ≤ a}` of `S2CertAt` is `{a ≤ r ≤ b}`);
7. prefix Abel: `∀ r < K, (Σ_{j ≤ r} nuN_j) · LD ≤ LN · 4 · mbs[r]`;
8. final bound: `200 Cn LN < LD (99 Σ nuN - 100 UN - 100 DnegN - 10 SC)` (in `ℤ`), i.e.
   `2 Cmax < ((1 - 1/100) Σν + U_miss + D_neg - (1 - 9/10)) / Λ`.

Edge sums are computed bin by bin (`sdSufRhsB`, `sdUmissB`): a single list recursion over ~5000 edges
exceeds the kernel's recursion depth ("deep recursion detected", measured). All functions are written with structural recursion on lists and `Nat`/`Int` operations, no `Rat`
arithmetic (only `SdEdge.toEdgeQ`, which is not evaluated by `sdCheck`, builds rationals).
-/

namespace GwPaper.Sg

/-- One certificate edge in compact natural-number form (see the module header for the meaning). -/
structure SdEdge where
  a : ℕ
  b : ℕ
  i : ℕ
  mbB : ℕ
  wN : ℕ
  lamLoN : ℕ
  lamHiN : ℕ
  tN : ℕ
  tD : ℕ
  sN : ℕ
  p0N : ℕ
  uN : ℕ
  sZ : ℤ
  deriving Repr

/-- The rational edge (`EdgeQ`, the input of Sc's `checkEdge`) of a compact edge. -/
def SdEdge.toEdgeQ (r : SdEdge) : EdgeQ where
  lamLo := mkRat r.lamLoN (2 ^ 32)
  lamHi := mkRat r.lamHiN (2 ^ 32)
  t := mkRat r.tN r.tD
  s := mkRat r.sN (2 ^ 40)
  p0 := mkRat r.p0N 1000
  cF := lamCert / (r.mbB : ℚ)
  u := mkRat (-(r.uN : ℤ)) (2 ^ 40)
  sAct := mkRat r.sZ (2 ^ 40)

/-- A Theorem S2 certificate in natural-number form (see the module header). -/
structure SdCert where
  Dn : ℕ
  Dd : ℕ
  Cn : ℕ
  mbs : List ℕ
  M : ℕ
  wCap : ℕ
  wDen : ℕ
  bins : List (List SdEdge)
  nuN : List ℕ
  UN : ℕ
  DnegN : ℕ
  LN : ℕ
  LD : ℕ

/-- Common scale of the dual reals: `SC = wDen · 2^40`. -/
def SdCert.SC (c : SdCert) : ℕ := c.wDen * 2 ^ 40

/-- All edges (bins concatenated). -/
def SdCert.edges (c : SdCert) : List SdEdge := c.bins.flatten

/-- Checkpoint `j` of the certificate in instants: `mb₀ = 0`, `mb_{j+1} = mbs[j]`. -/
def sdMb (mbs : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => mbs.getD j 0

/-- Sum of a natural-valued function over a list (structural recursion). -/
def sdSumN {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x + sdSumN f xs

/-- Sum of an integer-valued function over a list (structural recursion). -/
def sdSumZ {α : Type} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | x :: xs => f x + sdSumZ f xs

/-- `x₁ ≤ x₂ ≤ …` (Boolean). -/
def sdChainLe : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => Nat.ble x y && sdChainLe (y :: ys)

/-- Checkpoints: `0 < mb₁ ≤ … ≤ mb_K ≤ nInst`. -/
def sdCheckMbs (mbs : List ℕ) : Bool :=
  mbs.all (fun x => Nat.blt 0 x && Nat.ble x nInst) && sdChainLe mbs

/-- Bracket of `lamGW mb D (i/M) · 296000 M⁴ Dn² / (15 Dd²)`: `mb ((M² + i²)² + 4 i² M²)`. -/
def sdGpoly (M i mb : ℕ) : ℕ := mb * ((M * M + i * i) * (M * M + i * i) + 4 * (i * i) * (M * M))

/-- Local clauses of one edge of bin `i`: index, shell, checkpoint and the exact λ-range. -/
def sdCheckEdgeLocal (c : SdCert) (i : ℕ) (r : SdEdge) : Bool :=
  let K := c.mbs.length
  let den := 296000 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)
  let num := 2 ^ 32 * 15 * (c.Dd * c.Dd)
  Nat.beq r.i i && Nat.ble r.a r.b && Nat.blt r.b K && Nat.beq r.mbB (c.mbs.getD r.b 0) &&
    Nat.ble (r.lamLoN * den) (num * sdGpoly c.M i r.mbB) &&
    Nat.ble (num * sdGpoly c.M (i + 1) r.mbB) (r.lamHiN * den)

/-- Packing of one bin, checked at the shell starts. -/
def sdCheckPackBin (wCap : ℕ) (bin : List SdEdge) : Bool :=
  bin.all (fun r =>
    Nat.ble (sdSumN (fun r' : SdEdge => if Nat.ble r'.a r.a && Nat.ble r.a r'.b then r'.wN else 0) bin) wCap)

/-- All bins: local clauses and packing (`bins[i]` checked with index `i`). -/
def sdCheckBins (c : SdCert) : ℕ → List (List SdEdge) → Bool
  | _, [] => true
  | i, bin :: rest =>
      bin.all (sdCheckEdgeLocal c i) && sdCheckPackBin c.wCap bin && sdCheckBins c (i + 1) rest

/-- Right-hand side of the suffix clause at cut `r`: `Σ_{a ≤ r ≤ b} wN · sZ`. -/
def sdSufRhs (es : List SdEdge) (r : ℕ) : ℤ :=
  sdSumZ (fun e : SdEdge => if Nat.ble e.a r && Nat.ble r e.b then (e.wN : ℤ) * e.sZ else 0) es

/-- The same sum computed bin by bin (keeps the kernel's recursion depth at `M + max bin size`
instead of the number of edges; equal to `sdSufRhs c.edges r`, see `SdSumLemmas`). -/
def sdSufRhsB (bins : List (List SdEdge)) (r : ℕ) : ℤ :=
  sdSumZ (fun bin => sdSufRhs bin r) bins

/-- `Σ wN · uN` over all edges, computed bin by bin. -/
def sdUmissB (bins : List (List SdEdge)) : ℕ :=
  sdSumN (fun bin => sdSumN (fun e : SdEdge => e.wN * e.uN) bin) bins

/-- The suffix Abel clause at cut `r`. -/
def sdSufClause (c : SdCert) (r : ℕ) : Bool :=
  decide (((sdSumN id (c.nuN.drop r) : ℕ) : ℤ) - (c.DnegN : ℤ) ≤ sdSufRhsB c.bins r)

/-- Suffix clauses at the cuts `r₀, r₀ + 1, …, r₀ + n - 1` (split into separate kernel checks). -/
def sdSufFrom (c : SdCert) : ℕ → ℕ → Bool
  | _, 0 => true
  | r₀, n + 1 => sdSufClause c r₀ && sdSufFrom c (r₀ + 1) n

/-- Suffix Abel clauses for all cuts `r < K`. -/
def sdCheckSuffix (c : SdCert) : Bool := sdSufFrom c 0 c.mbs.length

/-- Prefix Abel clauses for all cuts `r < K`. -/
def sdCheckPrefix (c : SdCert) : Bool :=
  (List.range c.mbs.length).all (fun r =>
    Nat.ble (sdSumN id (c.nuN.take (r + 1)) * c.LD) (c.LN * (4 * c.mbs.getD r 0)))

/-- Final bound in integers. -/
def sdCheckFinal (c : SdCert) : Bool :=
  decide (((200 * c.Cn * c.LN : ℕ) : ℤ) <
    (c.LD : ℤ) * (99 * (sdSumN id c.nuN : ℤ) - 100 * (c.UN : ℤ) - 100 * (c.DnegN : ℤ) - 10 * (c.SC : ℤ)))

/-- The cheap clauses (sizes, checkpoints, `U_miss`, prefix, final bound). -/
def sdCheckHead (c : SdCert) : Bool :=
  Nat.blt 0 c.Dn && Nat.blt 0 c.Dd && Nat.blt 0 c.M && Nat.blt 0 c.wCap &&
    Nat.beq c.wDen (c.M * c.wCap) && Nat.blt 0 c.LN && Nat.blt 0 c.LD &&
    Nat.beq c.bins.length c.M && Nat.blt 0 c.mbs.length && Nat.beq c.nuN.length c.mbs.length &&
    sdCheckMbs c.mbs && Nat.ble (sdUmissB c.bins) c.UN && sdCheckPrefix c && sdCheckFinal c

/-- **The dual checker**: every clause of `S2CertAt (Dn/Dd) Cn` except `EdgeValid`.
For large certificates the three parts are kernel-checked separately (bins per data chunk, suffix cuts in
blocks; one `decide +kernel` over 5200 edges needs more than 6 GB), and joined by `SdSplit`. -/
def sdCheck (c : SdCert) : Bool :=
  sdCheckHead c && sdCheckBins c 0 c.bins && sdCheckSuffix c

end GwPaper.Sg

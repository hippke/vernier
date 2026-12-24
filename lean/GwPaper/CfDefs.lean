-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cf: shared definitions for the numbers of the upper bound at `D = 143`

The data were generated and checked with an exact integer mirror of every checker below.

## Choices (the existential of `cf_upper_numbers`)
* truncation `y* = 130` (`X = y*/2 = 65`), `J = 100` Poisson weights, `M1 = 200` (fixed by CfMain);
* weights `ŵ_j = cfWn j / 2^64`, lower Riemann sums of `c ↦ poisW(s(c), j)`, `s(c) = lamOf 143 c / 2`, on the grid
  `c_i = i/2000`, cells `i < 1200` (`c ≤ 0.6`; the rest of `[0,1]` is dropped), split into 4 blocks of 300 cells.
  On each cell the integrand is unimodal (s increasing, `poisW(·, j)` increasing on `[0, j]`, decreasing after), so its
  infimum is `min` of the two endpoint values.
* scan (mirror, exact integers): `radMean ≥ 0.117930`, `varBound ≤ 0.0233091`, `capBound ≤ 0.898440 < 0.9`.

## Fixed-point conventions (all `ℕ`, rounding in the safe direction)
* Poisson values at scale `cfsW = 2^512`: `s_i = cfA i / cfB` exactly, `e_i ≤ exp(-s_i)·2^512` by the recurrence
  `e_{i+1} = ⌊e_i · cfTay(cfA(i+1) - cfA i, cfB) / 2^512⌋` with the Taylor lower bound
  `exp(-δ) ≥ 1 - δ + δ²/2 - δ³/6 + δ⁴/24 - δ⁵/120` (`δ ≥ 0`), and `x_{j+1} = ⌊x_j · cfA i / (cfB (j+1))⌋`.
* `S_n = e^{65} ∫_0^65 x^n e^{-x} dx` at scale `cfsS = 2^256` as intervals `(lo, hi)`, from the top `n = 600`
  (`65^601/601 ≤ S_600 ≤ 3^65 · 65^601/601`) down by `S_{n-1} = (65^n + S_n)/n`.
* `e^{-65}` at scale `2^160` (`cfEXlo`, `cfEXhi`); `muHat` at scale `2^200` (`cfMU`, `cfML`).
-/

namespace GwPaper.Cr

/-! ## Weights -/

/-- Grid denominator. -/
def cfN : ℕ := 2000
/-- Number of Poisson weights. -/
def cfJ : ℕ := 100
/-- Scale of the Poisson values. -/
def cfsW : ℕ := Nat.pow 2 512

/-- `s(i/cfN) = lamOf 143 (i/cfN) / 2 = cfA i / cfB` (`Rdepth 143 · 5/32 = 1182600/20449`). -/
def cfA (i : ℕ) : ℕ := 1182600 * (cfN ^ 4 + 6 * cfN ^ 2 * i ^ 2 + i ^ 4)
def cfB : ℕ := 20449 * cfN ^ 4

/-- `⌊2^512 · T₅(dn/B)⌋` with `T₅(δ) = 1 - δ + δ²/2 - δ³/6 + δ⁴/24 - δ⁵/120` (0 if negative). -/
def cfTay (dn B : ℕ) : ℕ :=
  Nat.div (Nat.mul cfsW (Nat.sub (120 * B ^ 5 + 60 * dn ^ 2 * B ^ 3 + 5 * dn ^ 4 * B)
    (120 * dn * B ^ 4 + 20 * dn ^ 3 * B ^ 2 + dn ^ 5))) (120 * B ^ 5)

/-- Row of Poisson lower bounds `[x_j, …, x_{j+n-1}]`, `x_{k+1} = ⌊x_k a / (B (k+1))⌋` (fuel `n`). -/
def cfRow (a B : ℕ) : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih j x => x :: ih (Nat.succ j) (Nat.div (Nat.mul x a) (Nat.mul B (Nat.succ j))))

/-- Elementwise `acc_j + min(p_j, q_j)` (truncated to the shortest list). -/
def cfAddMin : List ℕ → List ℕ → List ℕ → List ℕ
  | a :: as, p :: ps, q :: qs => Nat.add a (Nat.min p q) :: cfAddMin as ps qs
  | _, _, _ => []

/-- Process `n` cells starting at node `i`: state `(e_i, row_i, acc)`. -/
def cfWBlock : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ)
    (fun _ e prev acc => (e, prev, acc))
    (fun _ ih i e prev acc =>
      let e' := Nat.div (Nat.mul e (cfTay (Nat.sub (cfA (Nat.succ i)) (cfA i)) cfB)) cfsW
      let row := cfRow (cfA (Nat.succ i)) cfB cfJ 0 e'
      ih (Nat.succ i) e' row (cfAddMin acc prev row))

/-- `T_j · cfN · 2^512 ≤ acc_j · 2^64` for every entry of `T` (and `acc` at least as long as `T`). -/
def cfAllLe : List ℕ → List ℕ → Bool
  | t :: ts, a :: as => Nat.ble (Nat.mul t (Nat.mul cfN cfsW)) (Nat.mul a (Nat.pow 2 64)) && cfAllLe ts as
  | [], _ => true
  | _ :: _, [] => false

/-- Block check: from `exp(-s_{i0}) ≥ e0/2^512` the block of `n` cells gives `exp(-s_{i0+n}) ≥ e1/2^512` and the
table row `T` (scale `2^64`) below the lower Riemann sums of the block. -/
def cfWCheck (i0 n e0 e1 : ℕ) (T : List ℕ) : Bool :=
  let r := cfWBlock n i0 e0 (cfRow (cfA i0) cfB cfJ 0 e0) (List.replicate cfJ 0)
  Nat.ble e1 r.1 && cfAllLe T r.2.2

/-! ## Moments -/

/-- Scale of the `S_n` intervals. -/
def cfsS : ℕ := Nat.pow 2 256
/-- Top index of the `S` table. -/
def cfTop : ℕ := 600

/-- Ceiling division. -/
def cfCdiv (a b : ℕ) : ℕ := Nat.div (Nat.add a (Nat.sub b 1)) b

/-- Downward recurrence: the head of `l` has index `m`; prepend index `m-1`, … (fuel `k`). -/
def cfSDown : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)) (fun _ l => l)
    (fun _ ih m l =>
      let t := Nat.mul (Nat.pow 65 m) cfsS
      let p := l.headD (0, 0)
      ih (Nat.sub m 1) ((Nat.div (Nat.add t p.1) m, cfCdiv (Nat.add t p.2) m) :: l))

/-- The `S` table, index `n ↦ (lo, hi)` for `n = 0..600`. -/
def cfSTab : List (ℕ × ℕ) :=
  cfSDown cfTop cfTop
    [(Nat.div (Nat.mul (Nat.pow 65 (cfTop + 1)) cfsS) (cfTop + 1),
      cfCdiv (Nat.mul (Nat.mul (Nat.pow 3 65) (Nat.pow 65 (cfTop + 1))) cfsS) (cfTop + 1))]

/-- `(Σ_j ⌊w_j lo_j / (j+1)!⌋, Σ_j ⌈w_j hi_j / (j+1)!⌉)`; `f = (j+1)!` running. -/
def cfDot : List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | w :: ws, s :: ss, j, f =>
      let r := cfDot ws ss (Nat.succ j) (Nat.mul f (j + 2))
      (Nat.add (Nat.div (Nat.mul w s.1) f) r.1, Nat.add (cfCdiv (Nat.mul w s.2) f) r.2)
  | _, _, _, _ => (0, 0)

/-- `Σ_k ⌈c · w_k hi_k / (g (k+1)!)⌉`; `f = (k+1)!` running. -/
def cfDotHi : ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | c, g, w :: ws, s :: ss, k, f =>
      Nat.add (cfCdiv (Nat.mul (Nat.mul c w) s.2) (Nat.mul g f)) (cfDotHi c g ws ss (Nat.succ k) (Nat.mul f (k + 2)))
  | _, _, _, _, _, _ => 0

/-- `Σ_{j} Σ_k ⌈w_j w_k hi_{j+k+1} / ((j+1)! (k+1)!)⌉`: the outer list is `W` from index `j`, `g = (j+1)!`. -/
def cfE2 (W : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | w :: ws, j, g =>
      Nat.add (cfDotHi w g W (cfSTab.drop (j + 1)) 0 1) (cfE2 W ws (Nat.succ j) (Nat.mul g (j + 2)))
  | [], _, _ => 0

/-- `(⌊lo_k / k!⌋, ⌈hi_k / k!⌉)`; `f = k!` running. -/
def cfUList : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ)
  | a :: as, k, f => (Nat.div a.1 f, cfCdiv a.2 f) :: cfUList as (Nat.succ k) (Nat.mul f (k + 1))
  | [], _, _ => []

/-- Laguerre combination for order `m`: returns `(PL, PH, NL, NH)` = sums of `C(m+1, m-k) U_k` over even / odd `k`
(lo and hi parts); `b = C(m+1, m-k)` running, fuel = list length. -/
def cfLag (m : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | u :: us, k, b =>
      let r := cfLag m us (Nat.succ k) (Nat.div (Nat.mul b (Nat.sub m k)) (k + 2))
      if Nat.mod k 2 = 0 then (Nat.add (Nat.mul b u.1) r.1, Nat.add (Nat.mul b u.2) r.2.1, r.2.2.1, r.2.2.2)
      else (r.1, r.2.1, Nat.add (Nat.mul b u.1) r.2.2.1, Nat.add (Nat.mul b u.2) r.2.2.2)
  | [], _, _ => (0, 0, 0, 0)

/-- `|a - b|` on `ℕ`. -/
def cfDist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- Upper bound of `(e^{65} 2^{320} · projection_m)²`. -/
def cfQQ (U : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  let r := cfLag m (U.take (m + 1)) 0 (m + 1)
  Nat.max (Nat.pow (cfDist r.1 r.2.2.2) 2) (Nat.pow (cfDist r.2.1 r.2.2.1) 2)

/-- `Σ_{m=m0+1}^{m0+n} ⌈QQ_m (MU_m - ML) / (m+1)⌉` (`MU` indexed by `m`). -/
def cfVSR (U : List (ℕ × ℕ)) (MU : List ℕ) (ML m0 : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun n ih => Nat.add ih
      (cfCdiv (Nat.mul (cfQQ U (m0 + n + 1)) (Nat.sub (MU.getD (m0 + n + 1) 0) ML)) (m0 + n + 2)))

/-- `A_k = Σ_j (⌊ŵ_j lo⌋, ⌈ŵ_j hi⌉)` of `Σ_j ŵ_j S_{j+k+1}/(j+1)!` for `k < K` (weights `W`, scale `2^64 · 2^256`). -/
def cfAList (W : List ℕ) (K : ℕ) : List (ℕ × ℕ) := (List.range K).map (fun k => cfDot W (cfSTab.drop (k + 1)) 0 1)

/-- `U_k = A_k / k!` bounds for `k < K`. -/
def cfUTab (W : List ℕ) (K : ℕ) : List (ℕ × ℕ) := cfUList (cfAList W K) 0 1

/-- Final inequality on the certificate numbers: with `El = eXlo A0lo / 2^480` (lower bound of `radMean`),
`E2/2^544 · eXhi` (upper bound of `radSecond`), `VS` (chaos part), `MU201` (upper bound of `muHat 201 · 2^200`):
`R2 ≤ R1`, `99 El > 10/…` and `99 Vh < (99 El - 10)²` in integer form,
`Vh = (eXhi² VS + (eXhi E2 2^416 - eXlo² A0lo²) MU201) / 2^1160`. -/
def cfFinal (A0lo E2 VS MU201 eXlo eXhi : ℕ) : Bool :=
  let ElN := Nat.mul eXlo A0lo
  let R1 := Nat.mul (Nat.mul eXhi E2) (Nat.pow 2 416)
  let R2 := Nat.mul (Nat.pow eXlo 2) (Nat.pow A0lo 2)
  let VhN := Nat.add (Nat.mul (Nat.pow eXhi 2) VS) (Nat.mul (Nat.sub R1 R2) MU201)
  Nat.ble R2 R1 && Nat.blt (Nat.mul 10 (Nat.pow 2 480)) (Nat.mul 99 ElN) &&
    Nat.blt (Nat.mul 99 VhN) (Nat.mul (Nat.pow (Nat.sub (Nat.mul 99 ElN) (Nat.mul 10 (Nat.pow 2 480))) 2) (Nat.pow 2 200))

/-! ## Overlap-moment table bounds -/

/-- `mu1B = cfMu1p / cfMu1q` exactly. -/
def cfMu1p : ℕ := 3 * 1500 ^ 2
def cfMu1q : ℕ := 31536000 * (1500 ^ 3 - 20 ^ 3)
/-- `κ_m = cfKn m / cfKd m = kapW m` (per-m table of the Cm repair for `10 ≤ m ≤ 20`; 2 for other `m < 16`,
6/5 for other `m ≥ 16`). -/
def cfKn (m : ℕ) : ℕ :=
  if m = 10 then 5 else if m = 11 then 4 else if m = 12 then 7 else if m = 13 then 3 else
  if m = 14 then 27 else if m = 15 then 12 else if m = 16 then 3 else if m = 17 then 7 else
  if m = 18 then 27 else if m = 19 then 13 else if m = 20 then 5 else
  if m < 16 then 2 else 6
def cfKd (m : ℕ) : ℕ :=
  if m = 10 then 1 else if m = 11 then 1 else if m = 12 then 2 else if m = 13 then 1 else
  if m = 14 then 10 else if m = 15 then 5 else if m = 16 then 2 else if m = 17 then 5 else
  if m = 18 then 20 else if m = 19 then 10 else if m = 20 then 4 else
  if m < 16 then 1 else 5

/-- Checks of the `muHat` table `MU` (scale `2^200`) against the constant bounds `CL ≤ cfCmu·2^300 ≤ CU`:
`m = 1`: `mu1B ≤ MU_1`; `m = 2..9`: `mu1B^{10-m} MU_10^{m-1} ≤ MU_m^9` (Hölder interpolation);
`m = 10..201`: `(CU κ_m (10m+3))² 2^400 ≤ (MU_m 2^300 10 m / κ)² m³` (i.e. `cfCmu κ_m (1+3/(10m)) m^{-3/2} ≤ MU_m`);
`ML`: `(ML 2^100 · 5 · 2010)² 201³ ≤ (CL · 6 · 2013)²`. -/
def cfMuAll (MU : List ℕ) (ML CU CL : ℕ) : Bool :=
  Nat.ble (Nat.mul cfMu1p (Nat.pow 2 200)) (Nat.mul (MU.getD 1 0) cfMu1q) &&
  (List.range 8).all (fun i =>
    Nat.ble (cfMu1p ^ (10 - (i + 2)) * (MU.getD 10 0) ^ (i + 1) * 2 ^ (200 * (10 - (i + 2))))
      ((MU.getD (i + 2) 0) ^ 9 * cfMu1q ^ (10 - (i + 2)))) &&
  (List.range 192).all (fun i =>
    Nat.ble ((CU * cfKn (i + 10) * (10 * (i + 10) + 3)) ^ 2 * 2 ^ 400)
      ((MU.getD (i + 10) 0 * 2 ^ 300 * cfKd (i + 10) * 10 * (i + 10)) ^ 2 * (i + 10) ^ 3)) &&
  Nat.ble ((ML * 2 ^ 100 * 5 * 2010) ^ 2 * 201 ^ 3) ((CL * 6 * 2013) ^ 2)

/-! ## Real-valued counterparts (used by the soundness lemmas) -/

open MeasureTheory Real Set

/-- `s(c) = lamOf 143 c / 2`. -/
noncomputable def cfS (c : ℝ) : ℝ := GwQ1.lamOf 143 c / 2

/-- The integrand of `popWeight 143 j`. -/
noncomputable def cfF (j : ℕ) (c : ℝ) : ℝ := GwQ1.poisW (cfS c) j

/-- Lower Riemann sum of `cfF j` over the cells `i ∈ [i0, i0 + n)` of width `1/cfN`. -/
noncomputable def cfLow (j i0 n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico i0 (i0 + n), (1 / (cfN : ℝ)) * min (cfF j (i / cfN)) (cfF j ((i + 1) / cfN))

/-- `G_n = ∫_0^65 x^n e^{-x} dx`. -/
noncomputable def cfG (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..65, x ^ n * Real.exp (-x)

/-- `S_n = e^{65} G_n`. -/
noncomputable def cfSx (n : ℕ) : ℝ := Real.exp 65 * cfG n

/-- The constant of the closed form `muHat m = cfCmu κ_m (1 + 3/(10m)) / m^{3/2}` (`m ≥ 10`). -/
noncomputable def cfCmu : ℝ :=
  Real.sqrt 13608000 / (π ^ ((3 : ℝ) / 2) * Tspan ^ 6 * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)))

end GwPaper.Cr

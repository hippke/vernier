-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Noncentral
import GwQ9.UBnd

/-!
# Nv: verified numeric toolkit, shared definitions (fully defined, no sorry)

A small reflective interval evaluator for real expressions, run by the Lean kernel
(`decide +kernel`, never `native_decide`), plus builders for the special functions of the paper.

## Fixed-point intervals
An interval at precision `p` is a pair `I = (lo, hi) : ℤ × ℤ` read as `[lo / 2^p, hi / 2^p]`
(`Mem p I x`). All arithmetic is on `ℤ`/`ℕ` with explicit directed rounding (`fdiv` = floor,
`cdiv` = ceiling), so the kernel evaluates it with its GMP-accelerated `Nat` primitives.

## Primitives (soundness in the files named in brackets)
* `ivRat`, `ivAdd`, `ivNeg`, `ivSub` [NvArith], `ivMul`, `ivPow` [NvMul], `ivInv` [NvInv];
* `exp`: Taylor polynomial with remainder on `[0,1]` (`tayLoV`, `tayHiV`, [NvExpTaylor]), argument
  reduction `x = 2^k · (x/2^k)` and repeated squaring (`sqLo`, `sqHi`, [NvExpSquare]; `expCore`,
  [NvExpCore]) at `gB = 64` guard bits, negative arguments by `exp(-y) = 1/exp y` (`expPt`, `ivExp`,
  [NvExpIv]);
* `log`: guess (Newton iteration on `exp`, any value is sound) and check through `exp`
  (`ivLog`, [NvLog]); `sqrt`: integer Newton guess and check by squaring (`ivSqrt`, [NvSqrt]);
  `π`: Mathlib's 20-digit bounds `Real.pi_gt_d20`, `Real.pi_lt_d20` (`ivPi`, [NvPi]);
  `x ^ y` (real exponent, `x > 0`) as `exp (log x * y)`;
* the noncentral chi-square tail with 4 degrees of freedom at rational arguments, by the
  Poisson-mixture recursions with directed rounding (`ivQtail`, [NvQtailLo], [NvQtailHi],
  [NvQtailBracket]); the same interval encloses `GwQ1.Bnd J t λ`, `GwQ1.Qtail t λ`, `GwQ9.UBnd J t λ`.

## Expressions
`NvExpr` (syntax), `NvExpr.eval` (real meaning), `NvExpr.iv p` (computable enclosure, `Option`
because of side conditions such as division by an interval containing 0 or `log` of a non-positive
interval), checkers `checkLe`, `checkLt`, `checkLeE`, `checkLtE` [NvCheck]. Builders `sumE`,
`sumFromE`, `chiSfE`, `poisWE`, `gaussPdfE` with their `eval` lemmas [NvBuild].

Kernel cost (measured in `NvDemo.lean`): one `exp` at `p = 128` is about 70 Taylor steps on
~200-bit integers; a full check of a 10-node expression takes well below a second.
-/

open Real

noncomputable section

namespace GwPaper.Nv

/-! ## Fixed-point numbers -/

/-- `sc p = 2^p` (scale of precision `p`), computed with `Nat.pow`. -/
def sc (p : ℕ) : ℕ := Nat.pow 2 p

/-- Floor division by a natural number (`Int.ediv` rounds down for positive divisors). -/
def fdiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

/-- Ceiling division by a natural number. -/
def cdiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

/-- An interval at precision `p`: `(lo, hi)` stands for `[lo/2^p, hi/2^p]`. -/
abbrev Iv := ℤ × ℤ

/-- `x` lies in the interval `I` at precision `p`. -/
def Mem (p : ℕ) (I : Iv) (x : ℝ) : Prop := (I.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (I.2 : ℝ) / 2 ^ p

/-! ## Arithmetic -/

/-- Enclosure of the rational `n/d` (`d > 0`). -/
def ivRat (p : ℕ) (n : ℤ) (d : ℕ) : Iv := (fdiv (n * (sc p : ℤ)) d, cdiv (n * (sc p : ℤ)) d)

def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)

def ivNeg (a : Iv) : Iv := (-a.2, -a.1)

def ivSub (a b : Iv) : Iv := ivAdd a (ivNeg b)

/-- Product of two intervals (four corner products, outward rounding). -/
def ivMul (p : ℕ) (a b : Iv) : Iv :=
  let c1 := a.1 * b.1
  let c2 := a.1 * b.2
  let c3 := a.2 * b.1
  let c4 := a.2 * b.2
  (fdiv (min (min c1 c2) (min c3 c4)) (sc p), cdiv (max (max c1 c2) (max c3 c4)) (sc p))

/-- `k`-th power by repeated multiplication, starting from the exact `1 = (2^p, 2^p)`. -/
def ivPow (p : ℕ) (a : Iv) (k : ℕ) : Iv :=
  Nat.rec (motive := fun _ => Iv) ((sc p : ℤ), (sc p : ℤ)) (fun _ ih => ivMul p ih a) k

/-- Reciprocal of an interval with `0 < lo` (no side condition checked here). -/
def ivInvPos (p : ℕ) (a : Iv) : Iv :=
  (fdiv ((sc p * sc p : ℕ) : ℤ) a.2.toNat, cdiv ((sc p * sc p : ℕ) : ℤ) a.1.toNat)

/-- Reciprocal of an interval that does not contain `0`. -/
def ivInv (p : ℕ) (a : Iv) : Option Iv :=
  if 0 < a.1 then some (ivInvPos p a)
  else if a.2 < 0 then some (ivNeg (ivInvPos p (ivNeg a))) else none

/-! ## Exponential -/

/-- Guard bits of the exponential. -/
def gB : ℕ := 64

/-- Number of Taylor terms at working precision `w`. -/
def nT (w : ℕ) : ℕ := w / 3 + 16

/-- Lower Taylor loop at scale `q` for `t = x/q`: state `m`, `u ≤ q·t^m/m!`, `acc ≤ q·Σ_{i<m} t^i/i!`. -/
def tayLo (q x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih m u acc => ih (m + 1) (u * x / (q * (m + 1))) (acc + u))

/-- Upper Taylor loop: state `m`, `u ≥ q·t^m/m!`, `acc ≥ q·Σ_{i<m} t^i/i!`. -/
def tayHi (q x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih m u acc => ih (m + 1) (u * x / (q * (m + 1)) + 1) (acc + u))

/-- Lower bound of `q · exp(x/q)` (sound for every `x`; useful for `x ≤ q`). -/
def tayLoV (q x n : ℕ) : ℕ := tayLo q x n 0 q 0

/-- Upper bound of `q · exp(x/q)` for `x ≤ q`, `n ≥ 1` (remainder `≤ 2/n!`). -/
def tayHiV (q x n : ℕ) : ℕ := tayHi q x n 0 q 0 + (2 * q / Nat.factorial n + 1)

/-- `k` squarings rounded down: from `L/q ≤ exp y` to a lower bound of `q·exp(2^k y)`. -/
def sqLo (q : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun L => L) (fun _ ih L => ih (L * L / q)) k

/-- `k` squarings rounded up. -/
def sqHi (q : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun U => U) (fun _ ih U => ih (U * U / q + 1)) k

/-- Reduction exponent: `x / 2^k ≤ q/2` for `q = 2^w`. -/
def redK (w x : ℕ) : ℕ := Nat.log2 x + 2 - w

/-- Bounds `(L, U)` with `L ≤ q·exp(x/q) ≤ U`, `q = 2^w`, `x ≥ 0` (argument reduction + Taylor +
squaring). `none` if the reduced argument exceeds `1` (never happens; checked so that the soundness
proof needs no fact about `Nat.log2`). -/
def expCore (w x : ℕ) : Option (ℕ × ℕ) :=
  let q := sc w
  let k := redK w x
  let d := sc k
  if x / d + 1 ≤ q then
    some (sqLo q k (tayLoV q (x / d) (nT w)), sqHi q k (tayHiV q (x / d + 1) (nT w)))
  else none

/-- Enclosure of `exp(m / 2^p)` at precision `p` (computed at `p + gB` bits). -/
def expPt (p : ℕ) (m : ℤ) : Option Iv :=
  let g := sc gB
  let S := sc p
  let q := sc (p + gB)
  match expCore (p + gB) (m.natAbs * g) with
  | none => none
  | some (L, U) =>
    if 0 ≤ m then some (((L / g : ℕ) : ℤ), ((U / g + 1 : ℕ) : ℤ))
    else if 0 < L then some (((S * q / U : ℕ) : ℤ), ((S * q / L + 1 : ℕ) : ℤ)) else none

/-- Enclosure of `exp` on an interval (monotone: endpoints). -/
def ivExp (p : ℕ) (a : Iv) : Option Iv :=
  match expPt p a.1, expPt p a.2 with
  | some l, some h => some (l.1, h.2)
  | _, _ => none

/-! ## Logarithm, square root, π -/

/-- `ln 2 · 2^p`, approximately (only used for a starting guess). -/
def ln2Fix (p : ℕ) : ℤ := fdiv (6931471805599453 * (sc p : ℤ)) 10000000000000000

/-- Newton iteration `y ← y - 1 + x·e^{-y}` in fixed point for `x = a/2^p` (unverified guess). -/
def newtonLog (p a : ℕ) (n : ℕ) : ℤ → ℤ :=
  Nat.rec (motive := fun _ => ℤ → ℤ) (fun y => y)
    (fun _ ih y =>
      let E : ℤ := match expPt p y with
        | some I => I.2
        | none => 1
      ih (y + fdiv ((a : ℤ) * (sc p : ℤ)) E.toNat - (sc p : ℤ))) n

/-- Guess of `2^p · log(a/2^p)` (starting at `(⌊log₂ a⌋ - p) ln 2 ≤ log x`, 12 Newton steps). -/
def logGuess (p a : ℕ) : ℤ := newtonLog p a 12 (((Nat.log2 a : ℤ) - (p : ℤ)) * ln2Fix p)

/-- Enclosure of `log` on an interval with `lo > 0`: guess, widen by `2^p/a + 8` units, check with `exp`. -/
def ivLog (p : ℕ) (a : Iv) : Option Iv :=
  if 0 < a.1 then
    let l := logGuess p a.1.toNat - ((sc p / a.1.toNat + 8 : ℕ) : ℤ)
    let u := logGuess p a.2.toNat + ((sc p / a.2.toNat + 8 : ℕ) : ℤ)
    match expPt p l, expPt p u with
    | some I, some J => if I.2 ≤ a.1 ∧ a.2 ≤ J.1 then some (l, u) else none
    | _, _ => none
  else none

/-- Integer Newton iteration for `√N` (unverified guess). -/
def isqrtIter (N : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun _ ih s => ih ((s + N / s) / 2)) n

def isqrtGuess (N : ℕ) : ℕ := isqrtIter N 40 (sc (Nat.log2 N / 2 + 1))

/-- A number `s` with `s² ≤ N` (checked; `0` as fallback). -/
def isqrtLo (N : ℕ) : ℕ :=
  let s := isqrtGuess N
  if s * s ≤ N then s else if (s - 1) * (s - 1) ≤ N then s - 1 else 0

/-- A number `s` with `N ≤ s²` (checked; `N + 1` as fallback). -/
def isqrtHi (N : ℕ) : ℕ :=
  let s := isqrtGuess N
  if N ≤ s * s then s else if N ≤ (s + 1) * (s + 1) then s + 1 else N + 1

/-- Enclosure of `Real.sqrt` (total: `√x = 0` for `x ≤ 0`). -/
def ivSqrt (p : ℕ) (a : Iv) : Iv :=
  ((if 0 ≤ a.1 then (isqrtLo (a.1.toNat * sc p) : ℤ) else 0), (isqrtHi (a.2.toNat * sc p) : ℤ))

/-- Enclosure of `π` from `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
def ivPi (p : ℕ) : Iv :=
  (fdiv (314159265358979323846 * (sc p : ℤ)) (10 ^ 20),
   cdiv (314159265358979323847 * (sc p : ℤ)) (10 ^ 20))

/-! ## Noncentral chi-square tail (4 degrees of freedom) at rational arguments

`t = tn/td`, `λ = ln/ld`, `τ = t/2`, `μ = λ/2`, `p_j = e^{-μ} μ^j/j!`, `c_i = e^{-τ} τ^i/i!`,
`S_j = chiSf j t = Σ_{i ≤ j} c_i`. `Qtail t λ = Σ_j p_j S_{j+1}`. -/

/-- Lower loop. State `j`, `P ≤ p_j·S`, `C ≤ c_{j+1}·S`, `F ≤ S_{j+1}·S`,
`acc ≤ Σ_{i<j} p_i S_{i+1}·S`, `sP ≤ Σ_{i<j} p_i·S`. Returns `(acc, sP)`. -/
def qLoopLo (S tn td ln ld : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ _ _ _ acc sP => (acc, sP))
    (fun _ ih j P C F acc sP =>
      let C' := C * tn / (2 * td * (j + 2))
      ih (j + 1) (P * ln / (2 * ld * (j + 1))) C' (F + C') (acc + P * F / S) (sP + P))

/-- Upper loop. State `j`, `P ≥ p_j·S`, `C ≥ c_{j+1}·S`, `F ≥ S_{j+1}·S`, `acc ≥ Σ_{i<j} p_i S_{i+1}·S`. -/
def qLoopHi (S tn td ln ld : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc)
    (fun _ ih j P C F acc =>
      let C' := C * tn / (2 * td * (j + 2)) + 1
      ih (j + 1) (P * ln / (2 * ld * (j + 1)) + 1) C' (F + C') (acc + P * F / S + 1))

/-- Enclosure, with `J` Poisson terms, of `Bnd J t λ ≤ Qtail t λ ≤ UBnd J t λ` (`t = tn/td`, `λ = ln/ld`).
Lower end: `Σ_{j<J} p_j S_{j+1}`; upper end: `Σ_{j<J} p_j S_{j+1} + (1 - Σ_{j<J} p_j)`, capped at 1. -/
def ivQtail (p tn td ln ld J : ℕ) : Option Iv :=
  if 0 < td ∧ 0 < ld then
    match ivExp p (ivRat p (-(tn : ℤ)) (2 * td)), ivExp p (ivRat p (-(ln : ℤ)) (2 * ld)) with
    | some Et, some Em =>
      let S := sc p
      let etl := Et.1.toNat
      let eth := Et.2.toNat
      let Cl := etl * tn / (2 * td)
      let Ch := eth * tn / (2 * td) + 1
      let lo := qLoopLo S tn td ln ld J 0 Em.1.toNat Cl (etl + Cl) 0 0
      let hi := qLoopHi S tn td ln ld J 0 Em.2.toNat Ch (eth + Ch) 0
      some ((lo.1 : ℤ), ((min S (hi + (S - lo.2)) : ℕ) : ℤ))
    | _, _ => none
  else none

/-! ## Expressions -/

/-- Syntax of the real expressions the evaluator handles. -/
inductive NvExpr where
  /-- the rational `n / d` (the evaluator rejects `d = 0`) -/
  | rat (n : ℤ) (d : ℕ)
  | pi
  | add (a b : NvExpr)
  | sub (a b : NvExpr)
  | mul (a b : NvExpr)
  | div (a b : NvExpr)
  | neg (a : NvExpr)
  /-- natural power `a ^ k` -/
  | npow (a : NvExpr) (k : ℕ)
  | exp (a : NvExpr)
  | log (a : NvExpr)
  | sqrt (a : NvExpr)
  /-- real power `a ^ b` (`Real.rpow`); the evaluator needs `a > 0` -/
  | rpow (a b : NvExpr)
  /-- `GwQ1.Qtail (tn/td) (ln/ld)`, computed with `J` Poisson terms -/
  | qtail (tn td ln ld J : ℕ)
  /-- `GwQ1.Bnd J (tn/td) (ln/ld)` -/
  | bnd (tn td ln ld J : ℕ)
  /-- `GwQ9.UBnd J (tn/td) (ln/ld)` -/
  | ubnd (tn td ln ld J : ℕ)

namespace NvExpr

/-- Real meaning of an expression. -/
def eval : NvExpr → ℝ
  | rat n d => (n : ℝ) / (d : ℝ)
  | pi => Real.pi
  | add a b => a.eval + b.eval
  | sub a b => a.eval - b.eval
  | mul a b => a.eval * b.eval
  | div a b => a.eval / b.eval
  | neg a => -a.eval
  | npow a k => a.eval ^ k
  | exp a => Real.exp a.eval
  | log a => Real.log a.eval
  | sqrt a => Real.sqrt a.eval
  | rpow a b => a.eval ^ b.eval
  | qtail tn td ln ld _ => GwQ1.Qtail ((tn : ℝ) / td) ((ln : ℝ) / ld)
  | bnd tn td ln ld J => GwQ1.Bnd J ((tn : ℝ) / td) ((ln : ℝ) / ld)
  | ubnd tn td ln ld J => GwQ9.UBnd J ((tn : ℝ) / td) ((ln : ℝ) / ld)

/-- Computable enclosure at precision `p` (`none` if a side condition fails). -/
def iv (p : ℕ) : NvExpr → Option Iv
  | rat n d => if d = 0 then none else some (ivRat p n d)
  | pi => some (ivPi p)
  | add a b =>
    match iv p a, iv p b with
    | some x, some y => some (ivAdd x y)
    | _, _ => none
  | sub a b =>
    match iv p a, iv p b with
    | some x, some y => some (ivSub x y)
    | _, _ => none
  | mul a b =>
    match iv p a, iv p b with
    | some x, some y => some (ivMul p x y)
    | _, _ => none
  | div a b =>
    match iv p a, iv p b with
    | some x, some y =>
      match ivInv p y with
      | some z => some (ivMul p x z)
      | none => none
    | _, _ => none
  | neg a =>
    match iv p a with
    | some x => some (ivNeg x)
    | none => none
  | npow a k =>
    match iv p a with
    | some x => some (ivPow p x k)
    | none => none
  | exp a =>
    match iv p a with
    | some x => ivExp p x
    | none => none
  | log a =>
    match iv p a with
    | some x => ivLog p x
    | none => none
  | sqrt a =>
    match iv p a with
    | some x => some (ivSqrt p x)
    | none => none
  | rpow a b =>
    match iv p a, iv p b with
    | some x, some y =>
      match ivLog p x with
      | some l => ivExp p (ivMul p l y)
      | none => none
    | _, _ => none
  | qtail tn td ln ld J => ivQtail p tn td ln ld J
  | bnd tn td ln ld J => ivQtail p tn td ln ld J
  | ubnd tn td ln ld J => ivQtail p tn td ln ld J

/-! ## Checkers (all `Bool`, to be run by `decide +kernel`) -/

/-- `e ≤ n/d`. -/
def checkLe (p : ℕ) (e : NvExpr) (n : ℤ) (d : ℕ) : Bool :=
  match iv p e with
  | some I => decide (0 < d) && decide (I.2 * (d : ℤ) ≤ n * (sc p : ℤ))
  | none => false

/-- `e < n/d`. -/
def checkLt (p : ℕ) (e : NvExpr) (n : ℤ) (d : ℕ) : Bool :=
  match iv p e with
  | some I => decide (0 < d) && decide (I.2 * (d : ℤ) < n * (sc p : ℤ))
  | none => false

/-- `n/d ≤ e`. -/
def checkGe (p : ℕ) (e : NvExpr) (n : ℤ) (d : ℕ) : Bool :=
  match iv p e with
  | some I => decide (0 < d) && decide (n * (sc p : ℤ) ≤ I.1 * (d : ℤ))
  | none => false

/-- `n/d < e`. -/
def checkGt (p : ℕ) (e : NvExpr) (n : ℤ) (d : ℕ) : Bool :=
  match iv p e with
  | some I => decide (0 < d) && decide (n * (sc p : ℤ) < I.1 * (d : ℤ))
  | none => false

/-- `e₁ ≤ e₂` (upper end of `e₁` below lower end of `e₂`). -/
def checkLeE (p : ℕ) (e₁ e₂ : NvExpr) : Bool :=
  match iv p e₁, iv p e₂ with
  | some I, some K => decide (I.2 ≤ K.1)
  | _, _ => false

/-- `e₁ < e₂`. -/
def checkLtE (p : ℕ) (e₁ e₂ : NvExpr) : Bool :=
  match iv p e₁, iv p e₂ with
  | some I, some K => decide (I.2 < K.1)
  | _, _ => false

end NvExpr

/-! ## Builders -/

open NvExpr

/-- `Σ_{i<n} f (s + i)` as an expression. -/
def sumFromE (f : ℕ → NvExpr) (s n : ℕ) : NvExpr :=
  Nat.rec (motive := fun _ => ℕ → NvExpr) (fun _ => NvExpr.rat 0 1)
    (fun _ ih s => NvExpr.add (f s) (ih (s + 1))) n s

/-- `Σ_{i<n} f i` as an expression. -/
def sumE (f : ℕ → NvExpr) (n : ℕ) : NvExpr := sumFromE f 0 n

/-- The natural number `n` as an expression. -/
def natE (n : ℕ) : NvExpr := NvExpr.rat (n : ℤ) 1

/-- `chiSf n t = e^{-t/2} Σ_{i ≤ n} (t/2)^i/i!` (survival function of chi-square with `2n+2` d.o.f.). -/
def chiSfE (n : ℕ) (t : NvExpr) : NvExpr :=
  NvExpr.mul (NvExpr.exp (NvExpr.neg (NvExpr.div t (natE 2))))
    (sumE (fun i => NvExpr.div (NvExpr.npow (NvExpr.div t (natE 2)) i) (natE (Nat.factorial i))) (n + 1))

/-- Poisson weight `e^{-μ} μ^j / j!`. -/
def poisWE (μ : NvExpr) (j : ℕ) : NvExpr :=
  NvExpr.div (NvExpr.mul (NvExpr.exp (NvExpr.neg μ)) (NvExpr.npow μ j)) (natE (Nat.factorial j))

/-- Standard normal density `exp(-x²/2)/√(2π)`. -/
def gaussPdfE (x : NvExpr) : NvExpr :=
  NvExpr.div (NvExpr.exp (NvExpr.neg (NvExpr.div (NvExpr.npow x 2) (natE 2))))
    (NvExpr.sqrt (NvExpr.mul (natE 2) NvExpr.pi))

/-! ## Standard normal law -/

/-- Standard normal distribution function `Φ(z) = P(Z ≤ z)`, `Z ~ N(0,1)` (Mathlib's `cdf` of `gaussianReal 0 1`). -/
def Phi (z : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

end GwPaper.Nv

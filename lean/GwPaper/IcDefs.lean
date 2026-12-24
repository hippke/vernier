-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwQ5.Node
import GwQ9.Check

/-!
# Ic (group Ik): the kernel-evaluable fixed-point evaluators (definitions only, complete)

Sub-part Ic proves the numeric leaves of `GwPaper/IcMain.lean` by `decide +kernel` on the natural-number
functions defined here, together with soundness theorems (files `Ic*.lean`, see the design notes of part Ic).
Every function is written with `Nat.rec` and explicit `Nat` operations so that the kernel evaluates it with
its GMP-accelerated `Nat` primitives (pattern of `GwQ5/Sound.lean` and `GwQ9/Check.lean`, which are reused:
`GwQ5.powUp`, `GwQ5.loop`, `GwQ5.sumR`, `GwQ5.sP = 2^512`, `GwQ5.Ed`, `GwQ9.powDown`, `GwQ9.loopU`,
`GwQ9.sQ = 2^128`). An exact Python mirror of every function was kept in sync with these definitions.

## Scales and rounding
`S = GwQ5.sP = 2^512` (Poisson weights, `e^{-μ}`, series terms), `Q = GwQ9.sQ = 2^128` (the exponential
constants of the thresholds, `τ^i/i!` in the Gsum loop, and the output). Lower bounds round down (`Nat.div`,
truncated `Nat.sub`), upper bounds round up (`Nat.div … + 1`).

## Notation of the soundness files
`λ/2 = μ = a/B` (exactly, `GwQ5.mu_eqG` form `a = Cn (M⁴ + 6M²k² + k⁴)`, `B = Cd M⁴`, `Rdepth D · 5/32 = Cn/Cd`),
`τ = t/2 = tn/td`, `z = λt/4 = μτ = a·tn/(B·td)`.

* `icExpDn a B ≤ e^{-a/B} S`, `icExpUp a B ≥ e^{-a/B} S` (binary powering of `exp(-2^-40)`, `exp(-2^-28)`).
* `icSerDn num den n j x acc`, `icSerUp …`: ratio series. With a real sequence `T` such that
  `T (i+1) = T i · num i / den i`, starting from `x ≤ T j · S` (resp. `≥`), after `n` steps the first component
  is `≤ (Σ_{i<j+n} T i - Σ_{i<j} T i) S + acc` (resp. `≥`) and the second `≤ T (j+n) S` (resp. `≥`).
* `icSqLoop`: the second-moment loop (Abel-swapped form of `sqUp`, see `IcSwap.lean`).
* `icSqrtUp U`: a natural number `r` with `U ≤ r²` (Newton iteration, checked; fallback `U + 1`).
* `icGsumNode E tn td a B J ≤ GwQ9.Gsum (a/B) (tn/td) J · S Q²` when `exp(-tn/td) ≤ E/Q`; since
  `1 - cdfLo λ t J = GwQ9.UBnd J t λ = 1 - Gsum (λ/2) (t/2) J`, it gives lower bounds of `cdfLo`.
* `icBndNode tn td Cn Cd M J k`: GwQ5's lower node for `Bnd J t λ(D, k/M)` at a general threshold `t = 2tn/td`.
* `icCapCore Lc Ec tn td J a B ≥ min 1 (capUpper nCells (1/100) (2a/B) (2tn/td) J) · Q` when
  `Lc/Q ≤ exp(-tn/td) ≤ Ec/Q`; `icCapNode` adds the node parametrisation and the cut `μ ≥ muCut ⇒ 1`.
-/

namespace GwPaper.Ik

/-! ## Exponentials -/

/-- `2^512 (1 - 2^-40) ≤ exp(-2^-40) · 2^512` (`Real.add_one_le_exp`). -/
def icEl : ℕ := Nat.sub GwQ5.sP (Nat.div GwQ5.sP (Nat.pow 2 40))

/-- Lower bound of `e^{-a/B} · 2^512` (`GwQ9.powDown` from `icEl`, exponent `⌊a 2^40/B⌋ + 1`). -/
def icExpDn (a B : ℕ) : ℕ := GwQ9.powDown GwQ5.sP 64 icEl (a * 2 ^ 40 / B + 1) GwQ5.sP

/-- Upper bound of `e^{-a/B} · 2^512` (`GwQ5.powUp` from `GwQ5.Ed`, exponent `⌊a 2^28/B⌋`). -/
def icExpUp (a B : ℕ) : ℕ := GwQ5.powUp GwQ5.sP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP

/-! ## Ratio series -/

/-- Rounded-down ratio series. State `j, x, acc`; one step: `acc ← acc + x`, `x ← ⌊x · num j / den j⌋`,
`j ← j + 1`. Returns `(acc, x)`. -/
def icSerDn (num den : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ x acc => (acc, x))
    (fun _ ih j x acc => ih (Nat.succ j) (Nat.div (Nat.mul x (num j)) (den j)) (Nat.add acc x)) n

/-- Rounded-up ratio series: as `icSerDn` with `x ← ⌊x · num j / den j⌋ + 1`. -/
def icSerUp (num den : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ x acc => (acc, x))
    (fun _ ih j x acc => ih (Nat.succ j) (Nat.succ (Nat.div (Nat.mul x (num j)) (den j))) (Nat.add acc x)) n

/-! ## The second-moment loop -/

/-- Second-moment loop (all rounding up). State `j, x, C, v, acc` with, before step `j`,
`x ≥ e^{-λ} T_{j+1} S`, `C ≥ e^{-λ} (T_0 + … + T_j) S`, `v ≥ τ^{j+2}/(j+2)! · S`,
`acc ≥ Σ_{i<j} τ^{i+2}/(i+2)! · e^{-λ} (T_0 + … + T_i) · S²`, where
`T_n = cSq n (λ/2)^n (n+1)!`, `T_{n+1} = T_n · λ (2n+3)/((n+1)(n+3))`, `λ = 2a/B`, `τ = tn/td`.
One step: `acc ← acc + v C`, `C ← C + x`, `x ← ⌊x · 2a(2j+5)/(B (j+2)(j+4))⌋ + 1`,
`v ← ⌊v · tn/(td (j+3))⌋ + 1`. Returns `(acc, C, v)`. -/
def icSqLoop (a B tn td n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (fun _ _ C v acc => (acc, C, v))
    (fun _ ih j x C v acc =>
      ih (Nat.succ j)
        (Nat.succ (Nat.div (Nat.mul x (Nat.mul (Nat.mul 2 a) (Nat.add (Nat.mul 2 j) 5)))
          (Nat.mul B (Nat.mul (Nat.add j 2) (Nat.add j 4)))))
        (Nat.add C x)
        (Nat.succ (Nat.div (Nat.mul v tn) (Nat.mul td (Nat.add j 3))))
        (Nat.add acc (Nat.mul v C))) n

/-! ## Square root -/

/-- Newton iteration `x ← ⌊(x + ⌊U/x⌋)/2⌋` with fuel `n`. -/
def icNewton (U n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ ih x => ih (Nat.div (Nat.add x (Nat.div U x)) 2)) n

/-- A natural number `r` with `U ≤ r * r` (Newton candidate plus one, checked; otherwise `U + 1`). -/
def icSqrtUp (U : ℕ) : ℕ :=
  let r := Nat.succ (icNewton U 300 (Nat.succ U))
  cond (Nat.ble U (Nat.mul r r)) r (Nat.succ U)

/-! ## Nodes -/

/-- Lower bound of `GwQ9.Gsum (a/B) (tn/td) J · S Q²` (needs `exp(-tn/td) ≤ E/Q`): GwQ9's loop with the
Poisson weights at scale `S = 2^512`. -/
def icGsumNode (E tn td a B J : ℕ) : ℕ :=
  let u1 := Nat.succ (Nat.div (Nat.mul GwQ9.sQ tn) td)
  GwQ9.loopU (Nat.mul GwQ9.sQ GwQ9.sQ) a B E tn td J 0 (icExpDn a B) u1 (Nat.add GwQ9.sQ u1) 0

/-- GwQ5's lower node of `Bnd J (2tn/td) λ(D, k/M)` at a general threshold (`Rdepth D · 5/32 = Cn/Cd`):
`Bnd J t λ ≥ e^{-τ} (1 + τ + icBndNode … / (2^512 · 2^64))`. -/
def icBndNode (tn td Cn Cd M J k : ℕ) : ℕ :=
  let a := Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)
  let B := Cd * M ^ 4
  GwQ5.loop GwQ5.sP a B tn td J 0 (icExpUp a B) 0 (2 ^ 64 * tn * tn / (2 * td * td)) 0

/-- Lower node of `cdfLo λ(D, k/M) (2tn/td) J` (scale `S Q²`), i.e. upper node of `1 - cdfLo`. -/
def icDetHiNode (E tn td Cn Cd M J k : ℕ) : ℕ :=
  icGsumNode E tn td (Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)) (Cd * M ^ 4) J

/-- Side conditions checked by the capped evaluator: they imply `capCond (2a/B) (2tn/td) J`, `τ < J + 2`
and `1 ≤ J`. -/
def icCapOk (tn td J a B : ℕ) : Bool :=
  Nat.blt (a * tn) ((J + 1) * (J + 2) * B * td) && Nat.ble (2 * tn) ((J + 3) * td) &&
    Nat.blt (4 * a * tn) ((J + 2) * (J + 3) * B * td) && Nat.blt tn ((J + 2) * td) && Nat.ble 1 J

/-! ### Pieces of the capped evaluator (`λ = 2a/B`, `t = 2tn/td`, `τ = tn/td`, `S = 2^512`, `Q = 2^128`) -/

/-- `≤ chiSf 1 t · Q` when `Lc/Q ≤ e^{-τ}` (`chiSf 1 t = e^{-τ}(1 + τ)`). -/
def icS1lo (Lc tn td : ℕ) : ℕ := Lc * (td + tn) / td

/-- `≥ chiSf 1 t · Q` when `e^{-τ} ≤ Ec/Q`. -/
def icS1hi (Ec tn td : ℕ) : ℕ := Ec * (td + tn) / td + 1

/-- `≤ lrLo λ t J · S`: rounded-down series `e^{-μ} Σ_{j<J} z^j/(j!(j+1)!)`, ratio `z/((j+1)(j+2))`. -/
def icLrLo (tn td J a B : ℕ) : ℕ :=
  (icSerDn (fun _ => a * tn) (fun j => B * td * ((j + 1) * (j + 2))) J 0 (icExpDn a B) 0).1

/-- `≥ lrUp λ t J · S` (needs `z < (J+1)(J+2)`): rounded-up series plus the geometric tail factor
`W/(W - a tn)`, `W = (J+1)(J+2) B td`. -/
def icLrUp (tn td J a B : ℕ) : ℕ :=
  let p := icSerUp (fun _ => a * tn) (fun j => B * td * ((j + 1) * (j + 2))) J 0 (icExpUp a B) 0
  let W := (J + 1) * (J + 2) * B * td
  p.1 + p.2 * W / (W - a * tn) + 1

/-- `≥ e^{-λ} · S` (`(e^{-μ})²`, rounded up). -/
def icE2 (a B : ℕ) : ℕ := icExpUp a B * icExpUp a B / GwQ5.sP + 1

/-- `≤ (cdfLo λ t J + lrLo λ t J · chiSf 1 t) · S Q²`. -/
def icMeanLo (Lc Ec tn td J a B : ℕ) : ℕ :=
  icGsumNode Ec tn td a B J + icLrLo tn td J a B * icS1lo Lc tn td * GwQ9.sQ

/-- `≥ e^{-λ} Σ_{n<J} cSq n (λ/2)^n (n+1)! (1 - chiSf (n+1) t) · S Q²` (needs `τ < J + 2`, `1 ≤ J`):
`t1 = e^{-τ} · acc` (Abel-swapped sum) and `t2 = C_J · e^{-τ} τ^{J+1}/(J+1)! / (1 - τ/(J+2))` (Poisson tail of
`1 - chiSf J t`), from `icSqLoop` run for `J - 1` steps. -/
def icSqMain (Ec tn td J a B : ℕ) : ℕ :=
  let S := GwQ5.sP
  let Q := GwQ9.sQ
  let e2 := icE2 a B
  let sq := icSqLoop a B tn td (J - 1) 0 (e2 * (2 * a * 3) / (B * 3) + 1) e2 (S * tn * tn / (2 * td * td) + 1) 0
  let G := (J + 2) * td
  (Ec * sq.1 * Q / S + 1) + (sq.2.1 * Ec * sq.2.2 * G * Q / (S * (G - tn)) + 1)

/-- `≥ e^{-λ} · 8 e^{-t/2} (t/2)² (λt)^J/((J+1)!(J+2)!) / (1 - λt/((J+2)(J+3))) · S Q²` (the tail term of
`sqUp`; needs `λt < (J+2)(J+3)`): `y_J ≥ e^{-λ}(λt)^J/((J+1)!(J+2)!) S` by a rounded-up ratio series. -/
def icSqTail (Ec tn td J a B : ℕ) : ℕ :=
  let yJ := (icSerUp (fun _ => 4 * a * tn) (fun n => B * td * ((n + 2) * (n + 3))) J 0 (icE2 a B / 2 + 1) 0).2
  let H := (J + 2) * (J + 3) * B * td
  8 * Ec * yJ * tn * tn * H * GwQ9.sQ / (td * td * (H - 4 * a * tn)) + 1

/-- `≥ (sqUp λ t J + lrUp λ t J ^ 2 · chiSf 1 t) · S Q²`. -/
def icM2Up (Ec tn td J a B : ℕ) : ℕ :=
  icSqMain Ec tn td J a B + icSqTail Ec tn td J a B +
    (icLrUp tn td J a B * icLrUp tn td J a B * icS1hi Ec tn td * GwQ9.sQ / GwQ5.sP + 1)

/-- Upper bound of `min 1 (capUpper nCells (1/100) λ t J) · Q` (needs `Lc/Q ≤ e^{-τ} ≤ Ec/Q`):
`min Q (Q - ⌊0.99 mL/(S Q)⌋ + √(⌊99 MU/(10⁴ N S)⌋ + 1))` with `mL = icMeanLo`, `MU = icM2Up`; `Q` if
`icCapOk` fails. -/
def icCapCore (Lc Ec tn td J a B : ℕ) : ℕ :=
  cond (icCapOk tn td J a B)
    (Nat.min GwQ9.sQ
      (GwQ9.sQ - 99 * icMeanLo Lc Ec tn td J a B / (100 * GwQ5.sP * GwQ9.sQ) +
        icSqrtUp (99 * icM2Up Ec tn td J a B / (10 ^ 4 * nCells * GwQ5.sP) + 1)))
    GwQ9.sQ

/-- Capped node `k` of `M` (right node: `k` runs over `1 … M`), `μ = a/B = λ(D, k/M)/2`; nodes with
`μ ≥ muCut` give `Q` (i.e. `1`). -/
def icCapNode (Lc Ec tn td J muCut Cn Cd M k : ℕ) : ℕ :=
  let a := Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)
  let B := Cd * M ^ 4
  cond (Nat.blt a (muCut * B)) (icCapCore Lc Ec tn td J a B) GwQ9.sQ

/-! ## Real-valued helpers of the soundness proofs -/

/-- `T_n = cSq n (λ/2)^n (n+1)!`, the coefficient of the second-moment series (`sqUp`). -/
noncomputable def icT (lam : ℝ) (n : ℕ) : ℝ := cSq n * (lam / 2) ^ n * ((n + 1).factorial : ℝ)

/-- `Σ_{i<n} τ^{i+2}/(i+2)! · e^{-λ} (T_0 + … + T_i)`: the target of `icSqLoop`'s accumulator. -/
noncomputable def icWsq (lam τ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, τ ^ (i + 2) / ((i + 2).factorial : ℝ) *
    (Real.exp (-lam) * ∑ l ∈ Finset.range (i + 1), icT lam l)

/-! ## The instances (frozen parameters) -/

/-- Lower bound of `exp(-491/8) · 2^128` (cap point `t = 122.75`). -/
def icLc : ℕ := 753382648997
/-- Upper bound of `exp(-491/8) · 2^128`. -/
def icEc : ℕ := 753382664066
/-- Number of orientation nodes of the capped sum. -/
def icKc : ℕ := 8000

/-- The capped node of the headline instance: `D = 729/5` (`Rdepth D · 5/32 = 29565000/531441`), `t = 491/4`,
`J = 200`, cut `λ ≥ 220` (`μ ≥ 110`), `K = 8000` right nodes `k = 1 … 8000`. -/
def icCapVal (k : ℕ) : ℕ := icCapNode icLc icEc 491 8 200 110 29565000 531441 icKc k

/-- Lower bounds of `exp(-τ) · 2^128` for the `t_hi` thresholds (`τ = t/2`). -/
def icL1215926 : ℕ := 1343822259210
def icL1262811 : ℕ := 128898241143
def icL1168140 : ℕ := 14655533621443
/-- Upper bounds of `exp(-τ) · 2^128` for the `t_lo` thresholds. -/
def icE121592 : ℕ := 1344225493252
def icE1262809 : ℕ := 128911134191
def icE1168137 : ℕ := 14657732409525

/-- Detection leaves, lower sums (left nodes `k = 0 … K-1`, `J = 150`); `Rdepth D · 5/32 = 1182600/D²`. -/
def icLoD50 (k : ℕ) : ℕ := icBndNode 1215926 20000 11826000000 514609225 8000 150 k
def icLoD95 (k : ℕ) : ℕ := icBndNode 1215926 20000 118260000 1879641 4000 150 k
def icLoD90a3 (k : ℕ) : ℕ := icBndNode 1262811 20000 118260000 2030625 4000 150 k
def icLoD90a1 (k : ℕ) : ℕ := icBndNode 1168140 20000 11826000000 219484225 4000 150 k

/-- Detection leaves, upper sums (right nodes `k = 1 … K`, `J = 150`). -/
def icHiD50 (k : ℕ) : ℕ := icDetHiNode icE121592 121592 2000 1182600 51529 8000 150 k
def icHiD90 (k : ℕ) : ℕ := icDetHiNode icE121592 121592 2000 118260000 2111209 5000 150 k
def icHiD95 (k : ℕ) : ℕ := icDetHiNode icE121592 121592 2000 118260000 1882384 3000 150 k
def icHiD90a3 (k : ℕ) : ℕ := icDetHiNode icE1262809 1262809 20000 118260000 2033476 4000 150 k
def icHiD90a1 (k : ℕ) : ℕ := icDetHiNode icE1168137 1168137 20000 11826000000 219780625 4000 150 k

end GwPaper.Ik

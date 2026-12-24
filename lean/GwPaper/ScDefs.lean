-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwQ9.UBnd

/-!
# Sc: definitions of the edge checker `checkEdge` and of its real bound functions (fully defined)

Source: the S2 certificate verifier (step 3-4), re-derived below.

## Mathematics (`μ = λ/2`, `x = t/2`, `t > 0`, `λ ≥ 0`)
* `ℓ(λ,y) ρ₄(y) = Σ_k p_k(μ) f_{k+1}(y)` (`p_k` Poisson weights `GwQ1.poisW`, `f_n = GwQ1.densF n` the
  χ²_{2n+2} density), hence `∫_0^t ℓ ρ₄ = 1 - Qtail(t;λ)` and (cap = `ℓ(t)` beyond `t`)
  `capH0 λ t 0 = 1 - Qtail(t;λ) + ℓ(λ,t) e^{-x}(1+x)`.
* `ℓ'(y) = scEllD λ y = e^{-μ} (λ/4) Σ_j (λy/4)^j / (j!(j+2)!)`; Cauchy square and Vandermonde
  (`Σ_{i+j=k} 1/(i!(i+2)! j!(j+2)!) = C(2k+4,k+2)/(k!(k+2)!(k+4)!)`) give
  `4y ℓ'(y)² ρ₄(y) = e^{-λ} Σ_k cE_k μ^{k+2} f_{k+2}(y)`, `cE_k = 2(2k+4)!/((k+2)! k! (k+4)!)`, hence
  `capE λ t 0 = e^{-λ} Σ_k cE_k μ^{k+2} (1 - chiSf (k+2) t)` (`= P(k+3, x)`, regularised lower gamma).
* Obstacle (`y > t`): `capH0 λ t s = capH0 λ t 0 + s·scIobs t`, `capE λ t s = capE λ t 0 + s²·scIobs t`,
  `scIobs t = ∫_t^∞ (y+2)²/(4y²) e^{-y/2} dy` (mass: integration by parts with `obsF(t,t) = 0`,
  `∂_y obsF = (y+2)/(2y²)`, `∫_y^∞ ρ₄ = e^{-y/2}(1+y/2)`; `(y+2)(1+y/2)/2 = (y+2)²/4`, so the two
  obstacle integrals of the verifier coincide). Closed form `scIobs t = e^{-x}(1/2+1/t) + E₁(x)/2`;
  Sc uses the rational enclosure `e^{-t/2} scIobsLoR t ≤ scIobs t ≤ e^{-t/2} scIobsHiR t` (Padé-type
  bounds of `e^x E₁(x)`: relative gap `< 2e-5` for `t ≥ 14`).
* λ-monotonicity: `1 - Qtail` is antitone in λ (`GwQ9.UBnd_monotoneOn`), `e^{-μ}` antitone, every series
  with nonnegative coefficients in `λ` monotone. So every bound for `λ ∈ [lamLo, lamHi]` uses `lamHi` in the
  `e^{-·}` factors and in the Poisson weights of `1 - UBnd`, `lamLo` in the positive series (and conversely
  for the energy upper bound).
* Tangent algebra without square roots: with `v₀ = √(p0(1-p0))`, `v₁ = (1/2-p0)/v₀`, `σ = √(cF E)`:
  `v₁ p0 - v₀ = -p0/(2 v₀)`, so `u ≤ (v₁p0-v₀)σ ⇔ u ≤ 0 ∧ p0 cF E ≤ 4(1-p0)u²`; and
  `sAct ≤ H0 - v₁σ` follows from the rational test `scTanOk2` (cases `p0 ≤ 1/2`, `p0 > 1/2`).

## The checker
Fixed point at scale `q = 2^p`, `p = scPrec lamHi = 160 + 3⌈lamHi/2⌉`, on `ℕ` only (all series terms are nonnegative), directed rounding by
floor division (`/`) and `+1`; exact rational arithmetic (`ℚ`) only in the final assembly. Every loop is a
`Nat.rec` with fuel so that `decide +kernel` evaluates it with the kernel's GMP `Nat` primitives.
* `scExp n d = some (L, U)` with `L ≤ q e^{n/d} ≤ U`: argument reduction by `2^k`, `k = log₂⌊n/d⌋ + 1`,
  Taylor with `scNT p = p/5 + 40` terms (remainder bounded by twice the last term), `k` squarings.
* `scPoisLoop`: `A ≤ q Σ_{k<J} μ^k/k! (1 - chiSf (k+1) t)`.
* `scSerLoop a`: `B ≤ q Σ_{k<K} z^k/(k!(k+a)!)` (`a = 1`: `ℓ`, `a = 2`: `ℓ'`), `z = λ t/4`.
* `scEnLoop`: `S ≥ q Σ_{k<K} cE_k μ^{k+2}(1 - chiSf (k+2) t)` and `c ≥ q cE_K μ^{K+2}`;
  tail `≤ 2 cE_K μ^{K+2} x^{K+3}/(K+3)!` when the term ratio at `K` is `≤ 1/2` (`scTailOk`).
* `checkEdge e`: trivial branch (`u ≤ 0 ∧ u + sAct ≤ 0`) or: side conditions, `s ≤ sTan` lower bound,
  `H0 = scH0 e`, `E = scE e`, tangent tests.
-/

set_option linter.unusedVariables false

open Real Finset GwQ1

namespace GwPaper.Sg

/-! ## Real bound functions (noncomputable; used in the soundness statements) -/

section RealBounds

noncomputable section

/-- The entire series `scSerFun a z = Σ_k z^k / (k! (k+a)!)` (`ell λ y = e^{-λ/2} scSerFun 1 (λy/4)`
definitionally). -/
def scSerFun (a : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))

/-- `ℓ'(y)` as a series: `e^{-λ/2} (λ/4) Σ_j (λy/4)^j / (j! (j+2)!)`. -/
def scEllD (lam y : ℝ) : ℝ :=
  Real.exp (-lam / 2) * (lam / 4) * scSerFun 2 (lam * y / 4)

/-- Energy coefficient `scCE k = 2 (2k+4)! / ((k+2)! k! (k+4)!)` (`scCE 0 = 1`). -/
def scCE (k : ℕ) : ℝ :=
  2 * ((2 * k + 4).factorial : ℝ) / (((k + 2).factorial : ℝ) * (k.factorial : ℝ) * ((k + 4).factorial : ℝ))

/-- The obstacle integral `scIobs t = ∫_t^∞ (y+2)²/(4y²) e^{-y/2} dy`. -/
def scIobs (t : ℝ) : ℝ :=
  ∫ y in Set.Ioi t, (y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2)

/-- Lower rational factor: `e^{-t/2} scIobsLoR t ≤ scIobs t` (`t > 0`). -/
def scIobsLoR (t : ℝ) : ℝ :=
  (t + 6) * (t ^ 3 + 16 * t ^ 2 + 44 * t + 16) / (2 * t * (t ^ 3 + 18 * t ^ 2 + 72 * t + 48))

/-- Upper rational factor: `scIobs t ≤ e^{-t/2} scIobsHiR t` (`t > 0`). -/
def scIobsHiR (t : ℝ) : ℝ :=
  1 / 2 + 1 / t + (t ^ 2 + 10 * t + 8) / (t * (t ^ 2 + 12 * t + 24))

/-- Plain-cap energy series: `e^{-λ} Σ_k cE_k (λ/2)^{k+2} (1 - chiSf (k+2) t)`. -/
def scCapE0 (lam t : ℝ) : ℝ :=
  Real.exp (-lam) * ∑' k : ℕ, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)

/-- Partial sum `Σ_{k<K} z^k / (k! (k+a)!)`. -/
def scSerPart (a K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range K, z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))

/-- Real lower bound of `capH0 λ t s` for `λ ∈ [lamLo, lamHi]` (`J` Poisson terms, `K` series terms). -/
def scH0Bound (J K : ℕ) (lamLo lamHi t s : ℝ) : ℝ :=
  (1 - GwQ9.UBnd J t lamHi)
    + Real.exp (-lamHi / 2) * scSerPart 1 K (lamLo * t / 4) * (Real.exp (-t / 2) * (1 + t / 2))
    + s * (Real.exp (-t / 2) * scIobsLoR t)

/-- Term ratio of the energy series tail bound at index `K`:
`cE_{K+1} μ x^{K+4}/(K+4)! / (cE_K x^{K+3}/(K+3)!) = (2K+6)(2K+5) μ x / ((K+3)(K+1)(K+5)(K+4))`. -/
def scEnRatio (K : ℕ) (mu x : ℝ) : ℝ :=
  (2 * K + 6) * (2 * K + 5) * mu * x / ((K + 3) * (K + 1) * (K + 5) * (K + 4))

/-- Real upper bound of `capE λ t s` for `λ ∈ [lamLo, lamHi]` (valid when `scEnRatio K (lamHi/2) (t/2) ≤ 1/2`). -/
def scEBound (K : ℕ) (lamLo lamHi t s : ℝ) : ℝ :=
  Real.exp (-lamLo) *
      (∑ k ∈ range K, scCE k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)
        + 2 * (scCE K * (lamHi / 2) ^ (K + 2) * ((t / 2) ^ (K + 3) / ((K + 3).factorial : ℝ))))
    + s ^ 2 * (Real.exp (-t / 2) * scIobsHiR t)

/-- Real lower bound of `sTan λ t` for `λ ∈ [lamLo, lamHi]`. -/
def scSTanBound (K : ℕ) (lamLo lamHi t : ℝ) : ℝ :=
  2 * t ^ 2 / (t + 2) * (Real.exp (-lamHi / 2) * (lamLo / 4) * scSerPart 2 K (lamLo * t / 4))

end

end RealBounds

/-! ## Fixed-point primitives (computable, `ℕ` only) -/

/-- Working precision in bits for an edge with upper noncentrality `lamHi`: `160 + 3 ⌈lamHi/2⌉`.
(The energy series has terms up to `e^{4μ}` before the factor `e^{-λ} = e^{-2μ}`, so absolute precision
`2^{-160} e^{-2μ}`, i.e. about `2.9 μ` extra bits, is needed; any precision is sound.) -/
def scPrec (lamHi : ℚ) : ℕ := 160 + 3 * ((lamHi.num.toNat + 2 * lamHi.den - 1) / (2 * lamHi.den))

/-- Number of Taylor terms of the exponential at precision `p` (`N! ≫ 2^p`; any `N ≥ 1` is sound). -/
def scNT (p : ℕ) : ℕ := p / 5 + 40

/-- Lower Taylor loop for `q e^{n/d}`: state index `i`, term `u ≤ q (n/d)^i/i!`, `acc ≤ q Σ_{j<i}`. -/
def scTayLo (n d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih i u acc => ih (i + 1) (u * n / (d * (i + 1))) (acc + u))

/-- Upper Taylor loop: term `u ≥ q (n/d)^i/i!`, `acc ≥ q Σ_{j<i}`; at the end it adds the remainder
bound `2u` (`Σ_{j ≥ N} y^j/j! ≤ 2 y^N/N!` for `0 ≤ y ≤ 1`, `N ≥ 1`). -/
def scTayHi (n d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ u acc => acc + 2 * u)
    (fun _ ih i u acc => ih (i + 1) (u * n / (d * (i + 1)) + 1) (acc + u))

/-- `k` squarings rounded down at scale `q`. -/
def scSqLo (q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun L => L) (fun _ ih L => ih (L * L / q))

/-- `k` squarings rounded up at scale `q`. -/
def scSqHi (q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun U => U) (fun _ ih U => ih (U * U / q + 1))

/-- Bounds `(L, U)` with `L ≤ q e^{n/d} ≤ U` (`N` Taylor terms); `none` if `d = 0`, `N = 0` or the
reduced argument exceeds 1 (never happens for `d > 0`, but checked so that soundness needs no fact on
`Nat.log2`). -/
def scExp (q N n d : ℕ) : Option (ℕ × ℕ) :=
  let k := Nat.log2 (n / d) + 1
  let D := d * Nat.pow 2 k
  if 0 < d ∧ 0 < N ∧ n ≤ D then
    some (scSqLo q k (scTayLo n D N 0 q 0), scSqHi q k (scTayHi n D N 0 q 0))
  else none

/-- Poisson loop. Parameters: `μ = an/ad`, `x = xn/xd`, `EL ≤ q e^x ≤ EU`. State: index `k`,
`w ≤ q μ^k/k!`, `xp ≥ q x^{k+1}/(k+1)!`, `T ≥ q Σ_{i ≤ k+1} x^i/i!` (`= q tailPoly (k+1) t`), `acc`.
Adds `w P / q` with `P = (EL - T) q / EU ≤ q (1 - chiSf (k+1) t)`. -/
def scPoisLoop (q an ad xn xd EL EU : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc)
    (fun _ ih k w xp T acc =>
      let P := (EL - T) * q / EU
      let xp' := xp * xn / (xd * (k + 2)) + 1
      ih (k + 1) (w * an / (ad * (k + 1))) xp' (T + xp') (acc + w * P / q))

/-- `A ≤ q Σ_{k<J} μ^k/k! (1 - chiSf (k+1) t)` (start `w = q`, `xp = ⌈q x⌉`, `T = q + xp`). -/
def scPois (q an ad xn xd EL EU J : ℕ) : ℕ :=
  let xp := q * xn / xd + 1
  scPoisLoop q an ad xn xd EL EU J 0 q xp (q + xp) 0

/-- Series loop for `Σ z^k/(k!(k+a)!)`, `z = zn/zd`: state `k`, `u ≤ q z^k/(k!(k+a)!)`, `acc`. -/
def scSerLoop (zn zd a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih k u acc => ih (k + 1) (u * zn / (zd * ((k + 1) * (k + 1 + a)))) (acc + u))

/-- `B ≤ q Σ_{k<K} z^k/(k!(k+a)!)` (start `u = ⌊q / a!⌋`). -/
def scSer (q zn zd a K : ℕ) : ℕ := scSerLoop zn zd a K 0 (q / Nat.factorial a) 0

/-- Energy loop. Parameters: `μ = an/ad`, `x = xn/xd`, `EL ≤ q e^x ≤ EU`. State: index `k`,
`c ≥ q cE_k μ^{k+2}`, `xl ≤ q x^{k+2}/(k+2)!`, `T ≤ q Σ_{i ≤ k+2} x^i/i!`, `acc`. Adds
`c P / q + 1` with `P = (EU - T) q / EL + 1 ≥ q (1 - chiSf (k+2) t)`. Returns `(acc, c)`. -/
def scEnLoop (q an ad xn xd EL EU : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ c _ _ acc => (acc, c))
    (fun _ ih k c xl T acc =>
      let P := (EU - T) * q / EL + 1
      let xl' := xl * xn / (xd * (k + 3))
      ih (k + 1)
        (c * ((2 * k + 6) * (2 * k + 5) * an) / ((k + 3) * (k + 1) * (k + 5) * ad) + 1)
        xl' (T + xl') (acc + c * P / q + 1))

/-- `(S, c)`: `S ≥ q Σ_{k<K} cE_k μ^{k+2} (1 - chiSf (k+2) t)`, `c ≥ q cE_K μ^{K+2}`
(start `c = ⌈q μ²⌉`, `xl = ⌊q x²/2⌋`, `T = q + ⌊q x⌋ + xl`). -/
def scEn (q an ad xn xd EL EU K : ℕ) : ℕ × ℕ :=
  let xl := q * (xn * xn) / (2 * (xd * xd))
  scEnLoop q an ad xn xd EL EU K 0 (q * (an * an) / (ad * ad) + 1) xl (q + q * xn / xd + xl) 0

/-- Upper bound of `q x^m/m!` (`x = xn/xd`): loop with state `i`, `u ≥ q x^i/i!`. -/
def scPowFacLoop (xn xd : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ u => u)
    (fun _ ih i u => ih (i + 1) (u * xn / (xd * (i + 1)) + 1))

def scPowFacHi (q xn xd m : ℕ) : ℕ := scPowFacLoop xn xd m 0 q

/-- Tail test: `scEnRatio K μ x ≤ 1/2` in integers (`μ = an/ad`, `x = xn/xd`). -/
def scTailOk (an ad xn xd K : ℕ) : Bool :=
  Nat.ble (2 * ((2 * K + 6) * (2 * K + 5) * an * xn)) ((K + 3) * (K + 1) * (K + 5) * (K + 4) * (ad * xd))

/-! ## Rational helpers -/

/-- Numerator of a nonnegative rational as a natural number. -/
def scQN (r : ℚ) : ℕ := r.num.toNat

/-- `scIobsLoR` on rationals. -/
def scIobsLoQ (t : ℚ) : ℚ :=
  (t + 6) * (t ^ 3 + 16 * t ^ 2 + 44 * t + 16) / (2 * t * (t ^ 3 + 18 * t ^ 2 + 72 * t + 48))

/-- `scIobsHiR` on rationals. -/
def scIobsHiQ (t : ℚ) : ℚ :=
  1 / 2 + 1 / t + (t ^ 2 + 10 * t + 8) / (t * (t ^ 2 + 12 * t + 24))

/-- Poisson truncation `J = ⌈μ⌉ + 14 ⌊√⌈μ⌉⌋ + 40` (`μ = lamHi/2`; any `J` is sound). -/
def scJ (lamHi : ℚ) : ℕ :=
  let m := (scQN lamHi + 2 * lamHi.den - 1) / (2 * lamHi.den)
  m + 14 * Nat.sqrt m + 40

/-- Series truncation `K = 3 ⌊√(2⌈z⌉)⌋ + ⌈t⌉ + 63`, `z = lamHi t / 4` (any `K` is sound; the tail test
must pass). -/
def scK (lamHi t : ℚ) : ℕ :=
  let zn := scQN lamHi * scQN t
  let zd := 4 * lamHi.den * t.den
  let z := (zn + zd - 1) / zd
  3 * Nat.sqrt (2 * z) + (scQN t + t.den - 1) / t.den + 63

/-! ## The edge computation -/

/-- Lower bound of `capH0` from the exponential bounds (`EmU ≥ q e^{μhi}`, `ExL ≤ q e^x ≤ ExU`):
`(A q/EmU + (B q/EmU) Q0/q)/q + s iobsLo(t) q/ExU` with `A` the Poisson sum (`μhi = lhn/(2 lhd)`,
`x = tn/(2 td)`), `B` the `ℓ`-series at `z = λlo t/4 = lln tn/(4 lld td)`, `Q0 ≤ q e^{-x}(1+x)`. -/
def scH0Val (q J K lln lld lhn lhd tn td EmU ExL ExU : ℕ) (s t : ℚ) : ℚ :=
  let A := scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J
  let B := scSer q (lln * tn) (4 * lld * td) 1 K
  let Q0 := q * q * (2 * td + tn) / (2 * td * ExU)
  let H0n := A * q / EmU + (B * q / EmU) * Q0 / q
  (H0n : ℚ) / q + s * scIobsLoQ t * ((q : ℚ) / ExU)

/-- Upper bound of `capE` from the exponential bounds (`ElL ≤ q e^{λlo}`, `ExL ≤ q e^x ≤ ExU`):
`((S + 2(c xu/q + 1)) q/ElL + 1)/q + s² iobsHi(t) q/ExL` with `(S, c) = scEn ...` and
`xu ≥ q x^{K+3}/(K+3)!`. -/
def scEVal (q K lhn lhd tn td ElL ExL ExU : ℕ) (s t : ℚ) : ℚ :=
  let SC := scEn q lhn (2 * lhd) tn (2 * td) ExL ExU K
  let xu := scPowFacHi q tn (2 * td) (K + 3)
  let En := (SC.1 + 2 * (SC.2 * xu / q + 1)) * q / ElL + 1
  (En : ℚ) / q + s ^ 2 * scIobsHiQ t * ((q : ℚ) / ExL)

/-- Smooth-fit test `s ≤ 2t²/(t+2) · (q/EmU) · (λlo/4) · C/q` (`C` the `ℓ'`-series), which implies
`s ≤ scSTanBound ≤ sTan λ t`. -/
def scSOk (q K lln lld tn td EmU : ℕ) (s t lamLo : ℚ) : Bool :=
  let C := scSer q (lln * tn) (4 * lld * td) 2 K
  decide (s * (t + 2) * 4 * (EmU : ℚ) ≤ 2 * t ^ 2 * lamLo * (C : ℚ))

/-- All numbers of one edge: `some (H0, E, sOk)` with `H0 ≤ capH0`, `capE ≤ E` for every
`λ ∈ [lamLo, lamHi]`, and `sOk` = a sufficient test of `s ≤ sTan λ t`; `none` if a side condition fails. -/
def scEdgeNums (e : EdgeQ) : Option (ℚ × ℚ × Bool) :=
  let p := scPrec e.lamHi
  let q := Nat.pow 2 p
  let N := scNT p
  let lln := scQN e.lamLo
  let lld := e.lamLo.den
  let lhn := scQN e.lamHi
  let lhd := e.lamHi.den
  let tn := scQN e.t
  let td := e.t.den
  let J := scJ e.lamHi
  let K := scK e.lamHi e.t
  match scExp q N lhn (2 * lhd), scExp q N tn (2 * td), scExp q N lln lld with
  | some (_, EmU), some (ExL, ExU), some (ElL, _) =>
    if 0 < EmU ∧ 0 < ExL ∧ 0 < ElL ∧ scTailOk lhn (2 * lhd) tn (2 * td) K = true then
      some (scH0Val q J K lln lld lhn lhd tn td EmU ExL ExU e.s e.t,
        scEVal q K lhn lhd tn td ElL ExL ExU e.s e.t,
        scSOk q K lln lld tn td EmU e.s e.t e.lamLo)
    else none
  | _, _, _ => none

/-- Tangent test 1: `u ≤ (v₁ p0 - v₀) σ` ⇔ `u ≤ 0 ∧ p0 cF E ≤ 4 (1 - p0) u²`. -/
def scTanOk1 (p0 cF u E : ℚ) : Bool :=
  decide (u ≤ 0 ∧ p0 * cF * E ≤ 4 * (1 - p0) * u ^ 2)

/-- Tangent test 2: `sAct ≤ H0 - v₁ σ`, with `Aq = H0 - sAct`. -/
def scTanOk2 (p0 cF H0 sAct E : ℚ) : Bool :=
  let Aq := H0 - sAct
  if p0 ≤ 1 / 2 then decide (0 ≤ Aq ∧ (1 / 2 - p0) ^ 2 * cF * E ≤ Aq ^ 2 * (p0 * (1 - p0)))
  else decide (0 ≤ Aq ∨ Aq ^ 2 * (p0 * (1 - p0)) ≤ (p0 - 1 / 2) ^ 2 * cF * E)

/-- **The edge checker** (name and type fixed for Sd). -/
def checkEdge (e : EdgeQ) : Bool :=
  if e.u ≤ 0 ∧ e.u + e.sAct ≤ 0 then true
  else if 0 ≤ e.lamLo ∧ 0 < e.t ∧ 0 ≤ e.s ∧ 0 < e.p0 ∧ e.p0 < 1 ∧ 0 ≤ e.cF then
    match scEdgeNums e with
    | some (H0, E, sOk) => sOk && scTanOk1 e.p0 e.cF e.u E && scTanOk2 e.p0 e.cF H0 e.sAct E
    | none => false
  else false

end GwPaper.Sg

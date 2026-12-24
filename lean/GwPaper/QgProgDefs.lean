-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgSlpDefs

/-!
# Group Qg: the explicit column-predicate programs and the gate-count formulas (`QgProgDefs`)

Source: the quantum-search notes sect. 1-2 (fixed sample rate: spin columns `(b, k)`, per-sample
dechirp, padded length-`2^m` FFTs of both channels, power of both channels against a threshold, "mark the column iff
any frequency is above threshold") and sect. 4 (growing spans: coarse labels, streamed block sums, residual dechirp and
short padded FFTs).  All definitions complete.

Every program is generated with an explicit start index `s` (the number of the first instruction it emits; instruction
number = register number), returns its instructions and the register numbers of its results.  All constants are named
(`CK`); the gate counts hold for every value `κ : CK → ℤ` of the constants (data, phase coefficients, twiddles,
polynomial coefficients, threshold), so they do not depend on how the constants are rounded.

## Count formulas
* `colOps N m d` = number of instructions of `colProg` (exact).
* `growOps H Bs Rr m d` = number of instructions of `growProg` (exact).
* `iterGates n G = 2 G + 6 n + 4` (one Grover iteration: Bennett oracle `2G+1`, two Hadamard layers `2n`, Bennett zero
  test `2(2n+1)+1`); `trialGates n G j = 2 + n + j · iterGates n G + G` (preparation, `j` iterations, classical
  verification by the same predicate circuit); `searchGates R n G Kmax = R · trialGates n G (Kmax - 1)`.
-/

open scoped BigOperators

namespace GwPaper.Qg

/-- Named constants of the column programs. -/
inductive CK where
  | phA (j : ℕ) | phB (j : ℕ)
  | cosC (i : ℕ) | sinC (i : ℕ)
  | dat (j ch : ℕ) (im : Bool)
  | tw (M k : ℕ) (im : Bool)
  | rot (r h : ℕ) (im : Bool)
  | zero | thr | bmax | kmax

/-- All registers of a list of complex pairs are below `s`. -/
def PairsLt (xs : List (ℕ × ℕ)) (s : ℕ) : Prop := ∀ x ∈ xs, x.1 < s ∧ x.2 < s

/-! ## Building blocks -/

/-- Complex multiplication by a constant `cr + i ci` of the complex register pair `(xr, xi)`, rescaled by `>> f`:
`re = (cr xr - ci xi) >> f`, `im = (cr xi + ci xr) >> f`.  10 instructions; result `(s+5, s+9)`. -/
def cmulC {K : Type*} (f : ℕ) (cr ci : K) (xr xi s : ℕ) : List (Instr K) × (ℕ × ℕ) :=
  ([.cnst cr, .cnst ci, .mul s xr, .mul (s + 1) xi, .sub (s + 2) (s + 3), .sar (s + 4) f,
    .mul s xi, .mul (s + 1) xr, .add (s + 6) (s + 7), .sar (s + 8) f], (s + 5, s + 9))

/-- Phase of sample `j` (fixed point, in turns, wrapping mod 1): `φ = phA_j · b + phB_j · k`.  5 instructions. -/
def phaseGen (j b k s : ℕ) : List (Instr CK) × ℕ :=
  ([.cnst (.phA j), .mul s b, .cnst (.phB j), .mul (s + 2) k, .add (s + 1) (s + 3)], s + 4)

/-- Horner steps `acc := ((acc · φ) >> f) + coef i` for `i = d-1, ..., 0` (4 instructions each). -/
def hornerGen (coef : ℕ → CK) (φ f : ℕ) : ℕ → ℕ → ℕ → List (Instr CK) × ℕ
  | 0, acc, _ => ([], acc)
  | i + 1, acc, s =>
    let r := hornerGen coef φ f i (s + 3) (s + 4)
    ([.mul acc φ, .sar s f, .cnst (coef i), .add (s + 1) (s + 2)] ++ r.1, r.2)

/-- Polynomial `∑_{i ≤ d} coef_i φ^i` (fixed point) by Horner: `1 + 4 d` instructions. -/
def polyGen (coef : ℕ → CK) (d φ f s : ℕ) : List (Instr CK) × ℕ :=
  let r := hornerGen coef φ f d s (s + 1)
  ([.cnst (coef d)] ++ r.1, r.2)

/-- One sample: phase from the label registers `b, k`, `cos` and `sin` polynomials, and the two data channels times
the phasor.  `27 + 8 d` instructions; results: the two complex channel registers. -/
def sampleGen (d f j b k s : ℕ) : List (Instr CK) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let ph := phaseGen j b k s
  let s1 := s + ph.1.length
  let c := polyGen CK.cosC d ph.2 f s1
  let s2 := s1 + c.1.length
  let sn := polyGen CK.sinC d ph.2 f s2
  let s3 := s2 + sn.1.length
  let m0 := cmulC f (CK.dat j 0 false) (CK.dat j 0 true) c.2 sn.2 s3
  let m1 := cmulC f (CK.dat j 1 false) (CK.dat j 1 true) c.2 sn.2 (s3 + 10)
  (ph.1 ++ c.1 ++ sn.1 ++ m0.1 ++ m1.1, (m0.2, m1.2))

/-- Samples `j0, ..., j0 + cnt - 1`, in order; results: the lists of channel-0 and channel-1 registers. -/
def samplesGen (d f b k : ℕ) : ℕ → ℕ → ℕ → List (Instr CK) × (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, _, _ => ([], ([], []))
  | cnt + 1, j0, s =>
    let a := sampleGen d f j0 b k s
    let r := samplesGen d f b k cnt (j0 + 1) (s + a.1.length)
    (a.1 ++ r.1, (a.2.1 :: r.2.1, a.2.2 :: r.2.2))

/-- Zero padding: `cnt` complex zeros for each of the two channels (4 instructions per position). -/
def padGen : ℕ → ℕ → List (Instr CK) × (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, _ => ([], ([], []))
  | cnt + 1, s =>
    let r := padGen cnt (s + 4)
    ([.cnst .zero, .cnst .zero, .cnst .zero, .cnst .zero] ++ r.1, ((s, s + 1) :: r.2.1, (s + 2, s + 3) :: r.2.2))

/-- Even-position elements of a list. -/
def evens {β : Type*} : List β → List β
  | a :: _ :: t => a :: evens t
  | [a] => [a]
  | [] => []

/-- Odd-position elements of a list. -/
def odds {β : Type*} : List β → List β
  | _ :: b :: t => b :: odds t
  | _ => []

/-- Radix-2 butterflies of level `M` (length `2^M`): for `k = k0, k0+1, ...`: `t = w_k O_k` (constant twiddle
`tw M k`), `lo = E_k + t`, `hi = E_k - t`.  14 instructions per butterfly. -/
def bflyGen (f M : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (Instr CK) × (List (ℕ × ℕ) × List (ℕ × ℕ))
  | k, e :: es, o :: os, s =>
    let c := cmulC f (CK.tw M k false) (CK.tw M k true) o.1 o.2 s
    let r := bflyGen f M (k + 1) es os (s + 14)
    (c.1 ++ [.add e.1 c.2.1, .add e.2 c.2.2, .sub e.1 c.2.1, .sub e.2 c.2.2] ++ r.1,
      ((s + 10, s + 11) :: r.2.1, (s + 12, s + 13) :: r.2.2))
  | _, _, _, _ => ([], ([], []))

/-- Recursive radix-2 decimation-in-time FFT of length `2^m` on complex register pairs: FFT of the even and of the
odd positions, then butterflies; outputs in natural order. -/
def fftGen (f : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → List (Instr CK) × List (ℕ × ℕ)
  | 0, xs, _ => ([], xs)
  | m + 1, xs, s =>
    let e := fftGen f m (evens xs) s
    let o := fftGen f m (odds xs) (s + e.1.length)
    let b := bflyGen f (m + 1) 0 e.2 o.2 (s + e.1.length + o.1.length)
    (e.1 ++ o.1 ++ b.1, b.2.1 ++ b.2.2)

/-- Power test: for every frequency `ℓ`, `P_ℓ = |Y0_ℓ|² + |Y1_ℓ|²`, flag `ge0 (P_ℓ - thr)`, OR-accumulated into
`acc`.  11 instructions per frequency; result: the final accumulator. -/
def powGen : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → List (Instr CK) × ℕ
  | y0 :: ys0, y1 :: ys1, acc, s =>
    let r := powGen ys0 ys1 (s + 10) (s + 11)
    ([.mul y0.1 y0.1, .mul y0.2 y0.2, .add s (s + 1), .mul y1.1 y1.1, .mul y1.2 y1.2, .add (s + 3) (s + 4),
      .add (s + 2) (s + 5), .cnst .thr, .sub (s + 6) (s + 7), .ge0 (s + 8), .bor acc (s + 9)] ++ r.1, r.2)
  | _, _, acc, _ => ([], acc)

/-- Validity of the padded label: `b < bmax` and `k < kmax`, ANDed into `acc`.  10 instructions. -/
def validGen (b k acc s : ℕ) : List (Instr CK) :=
  [.cnst .bmax, .sub b s, .ge0 (s + 1), .bnot (s + 2), .cnst .kmax, .sub k (s + 4), .ge0 (s + 5), .bnot (s + 6),
   .band (s + 3) (s + 7), .band acc (s + 8)]

/-! ## The fixed-sample-rate column predicate (the quantum-search notes, sect. 2) -/

/-- Column predicate with label `b` = input bits `[0, n1)`, `k` = input bits `[n1, n1 + n2)`: `N` samples, both
channels padded to `2^m`, FFTs, power test, validity.  Output = last register. -/
def colProg (n1 n2 N m d f : ℕ) : List (Instr CK) :=
  let P0 : List (Instr CK) := [.inp 0 n1, .inp n1 n2]
  let sm := samplesGen d f 0 1 N 0 2
  let s1 := 2 + sm.1.length
  let pd := padGen (2 ^ m - N) s1
  let s2 := s1 + pd.1.length
  let F0 := fftGen f m (sm.2.1 ++ pd.2.1) s2
  let s3 := s2 + F0.1.length
  let F1 := fftGen f m (sm.2.2 ++ pd.2.2) s3
  let s4 := s3 + F1.1.length
  let pw := powGen F0.2 F1.2 s4 (s4 + 1)
  let s5 := s4 + 1 + pw.1.length
  P0 ++ sm.1 ++ pd.1 ++ F0.1 ++ F1.1 ++ [.cnst .zero] ++ pw.1 ++ validGen 0 1 pw.2 s5

/-- Exact instruction count of `colProg` (for `N ≤ 2^m`). -/
def colOps (N m d : ℕ) : ℕ :=
  2 + N * (27 + 8 * d) + 4 * (2 ^ m - N) + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 10

/-! ## The growing-span predicate (the quantum-search notes, sect. 4) -/

/-- Block sums: `H` blocks of `Bs ≥ 1` consecutive samples (dechirped at the coarse-label centre); per block and
channel the complex sum.  Results: the block-sum registers of the two channels. -/
def blockGen (d f b k Bs : ℕ) : ℕ → ℕ → ℕ → List (Instr CK) × (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, _, _ => ([], ([], []))
  | h + 1, j0, s =>
    -- first sample of the block
    let a := sampleGen d f j0 b k s
    -- remaining `Bs - 1` samples, each followed by 4 accumulating additions
    let rec accum : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℕ → List (Instr CK) × ((ℕ × ℕ) × (ℕ × ℕ))
      | 0, _, u0, u1, _ => ([], (u0, u1))
      | c + 1, j, u0, u1, t =>
        let q := sampleGen d f j b k t
        let t1 := t + q.1.length
        let r := accum c (j + 1) (t1, t1 + 1) (t1 + 2, t1 + 3) (t1 + 4)
        (q.1 ++ [.add u0.1 q.2.1.1, .add u0.2 q.2.1.2, .add u1.1 q.2.2.1, .add u1.2 q.2.2.2] ++ r.1, r.2)
    let acc := accum (Bs - 1) (j0 + 1) a.2.1 a.2.2 (s + a.1.length)
    let s' := s + a.1.length + acc.1.length
    let r := blockGen d f b k Bs h (j0 + Bs) s'
    (a.1 ++ acc.1 ++ r.1, (acc.2.1 :: r.2.1, acc.2.2 :: r.2.2))

/-- Residual dechirp of the block sums for residual spin pair `r` (constants `rot r h`), 20 instructions per block. -/
def rotGen (f r : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (Instr CK) × (List (ℕ × ℕ) × List (ℕ × ℕ))
  | h, u0 :: us0, u1 :: us1, s =>
    let c0 := cmulC f (CK.rot r h false) (CK.rot r h true) u0.1 u0.2 s
    let c1 := cmulC f (CK.rot r h false) (CK.rot r h true) u1.1 u1.2 (s + 10)
    let t := rotGen f r (h + 1) us0 us1 (s + 20)
    (c0.1 ++ c1.1 ++ t.1, (c0.2 :: t.2.1, c1.2 :: t.2.2))
  | _, _, _, _ => ([], ([], []))

/-- Passes over residual spin pairs `r = r0, ..., r0 + cnt - 1`: dechirp, pad to `2^m`, FFT both channels, power test
into a fresh accumulator, OR into the global accumulator `g`.  Result: the final global accumulator. -/
def passGen (f m H : ℕ) (U0 U1 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List (Instr CK) × ℕ
  | 0, _, g, _ => ([], g)
  | cnt + 1, r0, g, s =>
    let rt := rotGen f r0 0 U0 U1 s
    let s1 := s + rt.1.length
    let pd := padGen (2 ^ m - H) s1
    let s2 := s1 + pd.1.length
    let F0 := fftGen f m (rt.2.1 ++ pd.2.1) s2
    let s3 := s2 + F0.1.length
    let F1 := fftGen f m (rt.2.2 ++ pd.2.2) s3
    let s4 := s3 + F1.1.length
    let pw := powGen F0.2 F1.2 s4 (s4 + 1)
    let s5 := s4 + 1 + pw.1.length
    let r := passGen f m H U0 U1 cnt (r0 + 1) (s5) (s5 + 1)
    (rt.1 ++ pd.1 ++ F0.1 ++ F1.1 ++ [.cnst .zero] ++ pw.1 ++ [.bor g pw.2] ++ r.1, r.2)

/-- Growing-span predicate for a coarse label (`b` = bits `[0, n1)`, `k` = bits `[n1, n1+n2)`): `H` blocks of `Bs`
samples, `Rr` residual passes with FFT length `2^m`. -/
def growProg (n1 n2 H Bs Rr m d f : ℕ) : List (Instr CK) :=
  let P0 : List (Instr CK) := [.inp 0 n1, .inp n1 n2]
  let bl := blockGen d f 0 1 Bs H 0 2
  let s1 := 2 + bl.1.length
  let ps := passGen f m H bl.2.1 bl.2.2 Rr 0 s1 (s1 + 1)
  let s2 := s1 + 1 + ps.1.length
  P0 ++ bl.1 ++ [.cnst .zero] ++ ps.1 ++ validGen 0 1 ps.2 s2

/-- Exact instruction count of `growProg` (for `1 ≤ Bs`, `H ≤ 2^m`). -/
def growOps (H Bs Rr m d : ℕ) : ℕ :=
  2 + H * Bs * (27 + 8 * d) + 4 * H * (Bs - 1) + 1 +
    Rr * (20 * H + 4 * (2 ^ m - H) + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) + 10

/-! ## Exact real interpretation (for the FFT correctness theorem) -/

/-- Real-number interpretation: constants `κ`, inputs `inp`, exact ring operations, rescaling shifts `sar` act as the
identity (exact constants need no rescaling); the Boolean instructions are not used by `fftGen`. -/
noncomputable def realInterp (κ : CK → ℝ) (inp : ℕ → ℕ → ℝ) : Interp CK ℝ where
  inp := inp
  cnst := κ
  add u v := u + v
  sub u v := u - v
  mul u v := u * v
  sar u _ := u
  ge0 _ := 0
  bnot _ := 0
  band _ _ := 0
  bor _ _ := 0
  dflt := 0

/-! ## The discrete Fourier transform -/

/-- Twiddle factor `exp(-2πi k / 2^M)`. -/
noncomputable def twid (M k : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * k / 2 ^ M)

/-- Discrete Fourier transform of length `2^M`. -/
noncomputable def dft (M : ℕ) (z : ℕ → ℂ) (ℓ : ℕ) : ℂ := ∑ i ∈ Finset.range (2 ^ M), z i * twid M (i * ℓ)

/-- The complex value of a register pair `(re, im)` in a list of real register values. -/
def cval (vs : List ℝ) (x : ℕ × ℕ) : ℂ := ⟨vs.getD x.1 0, vs.getD x.2 0⟩

/-! ## Gate-count formulas of the search -/

/-- Gates of one Grover iteration with a predicate circuit of `G` gates on `n` input bits. -/
def iterGates (n G : ℕ) : ℕ := 2 * G + 6 * n + 4

/-- Gates of one trial with `j` iterations, including the classical verification by the predicate circuit. -/
def trialGates (n G j : ℕ) : ℕ := 2 + n + j * iterGates n G + G

/-- Worst-case gates of `R` trials of the fixed schedule with `Kmax` choices per trial. -/
def searchGates (R n G Kmax : ℕ) : ℕ := R * trialGates n G (Kmax - 1)

/-! ## The fixed-rate operating family of the quantum-search notes, sect. 1 -/

/-- Seconds per year and the spin-down age `τ = 330 yr` of the quantum-search notes, sect. 1. -/
def yrSec : ℕ := 365 * 86400
def tauSec : ℕ := 330 * yrSec

/-- Number of `fdot` grid values `0 ≤ b ≤ ⌈1500 L²/τ⌉` (upper bound `⌊1500 L²/τ⌋ + 2`). -/
def bCount (L : ℕ) : ℕ := 1500 * L ^ 2 / tauSec + 2

/-- Number of `fddot` grid values `0 ≤ k ≤ ⌈7500 L³/(8 τ²)⌉` (upper bound `⌊…⌋ + 2`). -/
def kCount (L : ℕ) : ℕ := 7500 * L ^ 3 / (8 * tauSec ^ 2) + 2

/-- Label bits: `b` padded to a power of two, `k` padded to a power of two at least twice its count (so that at most
half of the padded labels are valid). -/
def bBits (L : ℕ) : ℕ := Nat.clog 2 (bCount L)
def kBits (L : ℕ) : ℕ := Nat.clog 2 (2 * kCount L)

/-- Samples per channel at the fixed rate `B = 1480 Hz` of the quantum-search notes, sect. 1, `N = B L`. -/
def nSamp (L : ℕ) : ℕ := 1480 * L

/-- FFT exponent: `2^m ≥ 8 N` (frequency oversampling 8). -/
def fftExp (L : ℕ) : ℕ := Nat.clog 2 (8 * nSamp L)

/-- Gates of the whole fixed-schedule search (26 trials) at span `L` with word width `p` and polynomial degree `d`. -/
noncomputable def fixedRateGates (L p d : ℕ) : ℕ :=
  searchGates 26 (bBits L + kBits L) (16 * p ^ 2 * colOps (nSamp L) (fftExp L) d)
    (max 1 ⌈Real.sqrt (2 ^ (bBits L + kBits L))⌉₊)

/-- Gates of the whole fixed-schedule search (26 trials) for the growing-span predicate on `n` coarse-label bits. -/
noncomputable def growGates (n H Bs Rr m d p : ℕ) : ℕ :=
  searchGates 26 n (16 * p ^ 2 * growOps H Bs Rr m d) (max 1 ⌈Real.sqrt (2 ^ n)⌉₊)

end GwPaper.Qg

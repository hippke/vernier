-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Part Yx: the converse sign-bit transfer (Boolean test on the LATTICE prior -> digital GW test on the BOX prior),
shared definitions (fully defined, no sorry)

Paper: Appendix C, "Unrestricted digital algorithms", first sentence (the "equivalent" in both directions).
Builds on part Yw (`YwDefs`: circuits `Circ`/`RCirc`, `accR`, `pre`, `rewire`, the sign rotation `rotCirc`/`rotAvg`,
problems `boolNull`, `boolAlt`, `dNull`, `dAcc`, `dAltBox`) and part Yo (`chirpMeanR`, `labelR`, `yoLabelErr`, ...).

## The construction (route of part Yw: thinning in the sign domain)
Given a Boolean test `Bc` (data = the `2n` signs, `n = m³`) that separates the null from the LATTICE prior at sign
amplitude `h`, the digital GW test `yxTest` reads only the sign bits of the record and
1. THINS the `2n` signs into `K = S³ R` copies: for every coordinate `j` a uniform index `c_j ∈ [0, 2^q)` (`q` random
   bits, `K ≤ 2^q`); copy `k` gets the sign `x_j` if `c_j = k` and a fresh fair bit otherwise. Null: all `K · 2n` bits
   are exactly iid fair. Alternative: copy means `a_j / 2^q`, and the joint law is within chi-square
   `2 ∑ a_j⁴ / 4^q` of INDEPENDENT copies (`thinLaw`, `copyLaw`).
2. ROTATES copy `k` in the sign domain (Yw's `rotCirc`, `ρ₀ = 1`) by the GUESSED label offset `guessOff S R k`:
   copy `k = g R + i` belongs to the guess `g < S³` (a point of the grid `{0, 1/S, ..., (S-1)/S}³`, sign reversed).
3. Runs `Bc` on every copy (own random bits) and COMBINES the `K` decisions by `thrOr S³ R T`:
   accept iff some guess block `g` has at least `T` accepting copies among its `R` copies.
For a real label `θ = labelR θ_lat + δ` (`δ ∈ [0,1)³`) the guess nearest below `δ` brings the copies of its block to
labels within sup-distance `1/S` of the lattice point `θ_lat`; on the (at least a `Δ/2` fraction of) lattice points
where `Bc` has gap `≥ Δ/2`, that block accepts with probability `≥ 1 - R/(4(Rτ - T)²)` (Chebyshev), while under the
null each block passes the threshold with probability `≤ R/(4(T - Rα₀)²)` (union bound over the `S³` blocks).
All randomness is uniform bits; the circuit is non-uniform only in `T` (depends on the null acceptance `α₀` of `Bc`).

## Contents
* `combAcc F p`: acceptance of the combiner `F` on independent decisions with acceptance probabilities `p`.
* `thrOr J R T`, circuit `thrCirc J R T` (unary-counter dynamic programme).
* `multiTest Q Fc K N0 R0`: `K` randomized circuits on disjoint data / random blocks, then the combiner `Fc`.
* `thinVec`, `thinAvg`, `thinLaw`, `copyLaw`, circuit `thinCirc q K N0`.
* `guessOff S R k`, `rotCopy`, the pipelines `yxPipe` (Boolean, on the `2n` signs) and `yxTest` (digital).
* Cost `yxCost`, errors `yxThinErr`, `yxErr`, Chebyshev term `yxCheb`, depth `yxDepth`, parameter choices
  `yxS`, `yxRr`, `yxQ`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

/-! ### 1. Combining independent decisions -/

/-- Acceptance probability of the combiner `F` when the `K` decisions are independent with acceptance
probabilities `p k`: `∑_β [F β] ∏_k (p_k if β_k else 1 - p_k)`. -/
noncomputable def combAcc {K : ℕ} (F : (Fin K → Bool) → Bool) (p : Fin K → ℝ) : ℝ :=
  ∑ β : Fin K → Bool, (if F β then (1 : ℝ) else 0) * ∏ k, (if β k then p k else 1 - p k)

/-- Extension of a decision vector by `false`. -/
def bext {K : ℕ} (β : Fin K → Bool) : ℕ → Bool := fun i => if h : i < K then β ⟨i, h⟩ else false

/-- Threshold-OR combiner: blocks `g < J` of `R` consecutive decisions (`g R, ..., g R + R - 1`); accept iff some
block has at least `T` accepting decisions. -/
def thrOr (J R T : ℕ) {K : ℕ} (β : Fin K → Bool) : Bool :=
  decide (∃ g < J, T ≤ ((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card)

/-! ### 2. The threshold-OR circuit -/

/-- One step of the unary counter: from the wires `cur` (`cur[t]` = "at least `t` ones so far", `t ≤ T`) and the next
input wire `x`, new gates at indices `k, k+1, ...`: for `t < T`: gate `k + 2t` = `cur[t] ∧ x`, gate `k + 2t + 1` =
`cur[t+1] ∨ (gate k + 2t)`. The new counter is `cur[0] :: [gate k+1, gate k+3, ...]`. -/
def thrStep (T : ℕ) (x : Wire) (st : List Gate × ℕ × List Wire) : List Gate × ℕ × List Wire :=
  (st.1 ++ (List.range T).flatMap (fun t =>
      [(⟨fun a b => a && b, st.2.2.getD t (.inp 0), x⟩ : Gate),
       ⟨fun a b => a || b, st.2.2.getD (t + 1) (.inp 0), .gt (st.2.1 + 2 * t)⟩]),
    st.2.1 + 2 * T,
    st.2.2.getD 0 (.inp 0) :: (List.range T).map (fun t => Wire.gt (st.2.1 + 2 * t + 1)))

/-- Gates (first index `k0`) and output wire of "at least `T` of the inputs `g R, ..., g R + R - 1`":
a constant-true gate (`k0`), a constant-false gate (`k0 + 1`), then `R` counter steps (`2 T` gates each). -/
def thrBlock (T R g k0 : ℕ) : List Gate × Wire :=
  let st := (List.range R).foldl (fun st i => thrStep T (.inp (g * R + i)) st)
    (([⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩] : List Gate), k0 + 2,
      Wire.gt k0 :: List.replicate T (Wire.gt (k0 + 1)))
  (st.1, st.2.2.getD T (.inp 0))

/-- Blocks `0, ..., g-1` with the running OR (gate list and output wire). -/
def thrAll (R T : ℕ) : ℕ → List Gate × Wire
  | 0 => ([⟨fun _ _ => false, .inp 0, .inp 0⟩], .gt 0)
  | (g + 1) =>
    let prev := thrAll R T g
    let blk := thrBlock T R g prev.1.length
    (prev.1 ++ blk.1 ++ [⟨fun a b => a || b, prev.2, blk.2⟩], .gt (prev.1.length + blk.1.length))

/-- The threshold-OR circuit on the inputs `0, ..., J R - 1`, one output. Size `1 + J (2 R T + 3)`. -/
def thrCirc (J R T : ℕ) : Circ := ⟨(thrAll R T J).1, [(thrAll R T J).2]⟩

/-! ### 3. Several randomized circuits on disjoint blocks, then a combiner -/

/-- Input map of copy `k`: data input `i < N0` ↦ `k N0 + i`; random input `N0 + i` (`i < R0`) ↦ `K N0 + k R0 + i`;
every other input ↦ `K N0 + K R0`, which reads `false` in the combined test (beyond its random bits). -/
def mtIn (K N0 R0 k i : ℕ) : ℕ :=
  if i < N0 then k * N0 + i else if i < N0 + R0 then K * N0 + k * R0 + (i - N0) else K * N0 + K * R0

/-- Output wire of copy `k` (gates of the copy start at `off`): its output `0`, remapped; a reference to a gate that
does not exist (which reads `false` in the copy) is replaced by the `false` input. -/
def mtOut (C : Circ) (K N0 R0 k off : ℕ) : Wire :=
  match C.outs[0]? with
  | some (Wire.inp i) => Wire.inp (mtIn K N0 R0 k i)
  | some (Wire.gt g) => if g < C.size then Wire.gt (off + g) else Wire.inp (K * N0 + K * R0)
  | none => Wire.inp (K * N0 + K * R0)

/-- Gates and output wires of the copies `0, ..., k-1` (copy `i` runs the circuit `Q i` with inputs `mtIn K N0 R0 i`). -/
def mtStack (Q : ℕ → Circ) (K N0 R0 : ℕ) : ℕ → List Gate × List Wire
  | 0 => ([], [])
  | (k + 1) =>
    let prev := mtStack Q K N0 R0 k
    (((Q k).subst ⟨prev.1, []⟩ (fun i => .inp (mtIn K N0 R0 k i))).gates,
      prev.2 ++ [mtOut (Q k) K N0 R0 k prev.1.length])

/-- The combined randomized test: data `K N0` bits (copy `k` on `k N0, ..., k N0 + N0 - 1`), random bits `K R0`
(copy `k` on `k R0, ..., k R0 + R0 - 1`), then the combiner circuit `Fc` on the `K` decisions. -/
def multiTest (Q : ℕ → Circ) (Fc : Circ) (K N0 R0 : ℕ) : RCirc :=
  ⟨Fc.subst ⟨(mtStack Q K N0 R0 K).1, (mtStack Q K N0 R0 K).2⟩
      (fun i => if i < K then (mtStack Q K N0 R0 K).2.getD i (.inp (K * N0 + K * R0))
        else .inp (K * N0 + K * R0)),
    K * N0, K * R0⟩

/-! ### 4. Thinning -/

/-- Thinned copies: copy `k` at coordinate `j` is `x j` if the index `(w j).1 = k`, else the fair bit `(w j).2 k`. -/
def thinVec {m q K : ℕ} (x : CIdx m → Bool) (w : CIdx m → Fin (2 ^ q) × (Fin K → Bool)) :
    Fin K → CIdx m → Bool :=
  fun k j => if ((w j).1 : ℕ) = (k : ℕ) then x j else (w j).2 k

/-- Average of `f` over the thinning randomness (uniform index and fair bits per coordinate). -/
noncomputable def thinAvg (m q K : ℕ) (f : (Fin K → CIdx m → Bool) → ℝ) (x : CIdx m → Bool) : ℝ :=
  (∑ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool), f (thinVec x w)) / ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3)

/-- Exact law of the thinned copies when the input signs are independent with means `a`:
`∏_j 2^{-K} (1 + (a_j/2^q) ∑_k sgn v_k(j))` (for `K ≤ 2^q`). -/
noncomputable def thinLaw (m q K : ℕ) (a : CIdx m → ℝ) (v : Fin K → CIdx m → Bool) : ℝ :=
  ∏ j, (1 + a j / 2 ^ q * ∑ k, sgn (v k j)) / 2 ^ K

/-- Independent copies with means `μ k`. -/
noncomputable def copyLaw {m K : ℕ} (μ : Fin K → CIdx m → ℝ) (v : Fin K → CIdx m → Bool) : ℝ :=
  ∏ k, prodLaw (μ k) (v k)

/-- Bit layout of `K` copies: copy `k`, coordinate bit `e < 2n` at `k · 2n + e`. -/
def kBits {m K : ℕ} (v : Fin K → CIdx m → Bool) : ℕ → Bool := fun i =>
  if h : i < K * (2 * m ^ 3) then
    bBits (v ⟨i / (2 * m ^ 3), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩) (i % (2 * m ^ 3))
  else false

/-- Gates for the output `(k, e)` of the thinning circuit (first gate index `g0`): `[c_e = k]` (`eqGates`, `q + 1`
gates) and a multiplexer (`3` gates) choosing the sign `e` or the fair bit `(e, k)`. Random block of coordinate `e`:
`N0 + e (q + K)`: `q` index bits (most significant first), then `K` fair bits. -/
def thinOne (q K N0 k e g0 : ℕ) : List Gate × Wire :=
  (( eqGates k q (fun p => .inp (N0 + e * (q + K) + p)) g0).1 ++
      muxGates (eqGates k q (fun p => .inp (N0 + e * (q + K) + p)) g0).2 (.inp e)
        (.inp (N0 + e * (q + K) + q + k)) (g0 + q + 1),
    .gt (g0 + q + 3))

/-- Gates and outputs of the thinning circuit for the output indices `0, ..., i-1` (output `i = k N0 + e`). -/
def thinAll (q K N0 : ℕ) : ℕ → List Gate × List Wire
  | 0 => ([], [])
  | (i + 1) =>
    let prev := thinAll q K N0 i
    let s := thinOne q K N0 (i / N0) (i % N0) prev.1.length
    (prev.1 ++ s.1, prev.2 ++ [s.2])

/-- The thinning circuit: data = `N0` signs, random bits `N0 (q + K)`, outputs = `K N0` bits (copy-major). -/
def thinCirc (q K N0 : ℕ) : Circ := ⟨(thinAll q K N0 (K * N0)).1, (thinAll q K N0 (K * N0)).2⟩

/-! ### 5. Guesses and the pipeline -/

/-- Guessed label offset of copy `k`: block `g = k / R` is the grid point `(g mod S, ⌊g/S⌋ mod S, ⌊g/S²⌋)/S`, and the
copy is rotated by MINUS that point. -/
noncomputable def guessOff (S R k : ℕ) : ℝ × ℝ × ℝ :=
  (-(((k / R) % S : ℕ) : ℝ) / S, -((((k / R) / S) % S : ℕ) : ℝ) / S, -(((k / R) / S / S : ℕ) : ℝ) / S)

/-- The test of copy `k`: rotate by `guessOff S R k` (`ρ₀ = 1`, `r` coin bits), then run `Bc`. -/
noncomputable def rotCopy (m : ℕ) (Bc : RCirc) (S R r k : ℕ) : RCirc :=
  Bc.pre (rotCirc m (guessOff S R k) 1 r) (2 * m ^ 3) (m ^ 3 * (3 * r + 2))

/-- The Boolean pipeline on the `2n` signs: thinning into `S³ R` copies (`q` index bits), rotated copies of `Bc`,
threshold-OR with threshold `T`. -/
noncomputable def yxPipe (m q S R T r : ℕ) (Bc : RCirc) : RCirc :=
  (multiTest (fun k => (rotCopy m Bc S R r k).C) (thrCirc (S ^ 3) R T) (S ^ 3 * R) (2 * m ^ 3)
      (m ^ 3 * (3 * r + 2) + Bc.R)).pre
    (thinCirc q (S ^ 3 * R) (2 * m ^ 3)) (2 * m ^ 3) (2 * m ^ 3 * (q + S ^ 3 * R))

/-- The digital GW test (format `b`): the pipeline on the sign bits of the record (a rewiring, no gate). -/
noncomputable def yxTest (m b q S R T r : ℕ) (Bc : RCirc) : RCirc :=
  (yxPipe m q S R T r Bc).rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))

/-! ### 6. Cost, errors, depth, parameters -/

/-- Gate bound of `yxTest`: `K (|Bc| + n rotCost(r) + 2n (q+4)) + S³ (2 R T + 3) + 1`, `K = S³ R`. -/
def yxCost (m q S R T r sB : ℕ) : ℕ :=
  S ^ 3 * R * (sB + m ^ 3 * rotCost r + 2 * m ^ 3 * (q + 4)) + S ^ 3 * (2 * R * T + 3) + 1

/-- Thinning error at sign amplitude `hS`: `½ √(exp(2 hS⁴/(n 4^q)) - 1)`. -/
noncomputable def yxThinErr (m q : ℕ) (hS : ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (2 * hS ^ 4 / ((m : ℝ) ^ 3 * 4 ^ q)) - 1)

/-- Total error at copy amplitude `h` (sign amplitude of the record `hS = √2 2^q h`): sign map + thinning +
`K` rotations (copy input amplitude `hS / 2^q = √2 h`). -/
noncomputable def yxErr (m q S R r : ℕ) (h : ℝ) : ℝ :=
  yoChirpErr2 m (Real.sqrt 2 * 2 ^ q * h) + yxThinErr m q (Real.sqrt 2 * 2 ^ q * h) +
    ((S ^ 3 * R : ℕ) : ℝ) * ywChirpErrRot m (Real.sqrt 2 * h) r

/-- Chebyshev term `R / (4 d²)` for a threshold at distance `d` from the mean of `R` decisions. -/
noncomputable def yxCheb (R : ℕ) (d : ℝ) : ℝ := (R : ℝ) / (4 * d ^ 2)

/-- Depth of the GW problem reached from the Boolean problem at sign amplitude `(log n)^a` with `2^q`-fold thinning:
`D' = √κ √m / (√π 2^q (log n)^a)` (so `gwAmp m D' κ = √π 2^q (log n)^a`). -/
noncomputable def yxDepth (κ a : ℝ) (q m : ℕ) : ℝ :=
  Real.sqrt κ * Real.sqrt m / (Real.sqrt Real.pi * 2 ^ q * yoH a m)

/-- Grid side `S = ⌈4 (log n)^a / Δ₀⌉ + 1`. -/
noncomputable def yxS (Δ₀ a : ℝ) (m : ℕ) : ℕ := ⌈4 * yoH a m / Δ₀⌉₊ + 1

/-- Repeats `R = ⌈16 S³/(ε Δ₀²)⌉ + ⌈8/Δ₀⌉`. -/
noncomputable def yxRr (Δ₀ ε : ℝ) (S : ℕ) : ℕ := ⌈16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)⌉₊ + ⌈8 / Δ₀⌉₊

/-- Index bits `q = ⌈log₂ (S³ R)⌉` (`Nat.clog`). -/
def yxQ (S R : ℕ) : ℕ := Nat.clog 2 (S ^ 3 * R)

end GwPaper.Yw

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs
import GwExponent.Footprint.Defs

/-!
# Part Yw: the sign-bit reduction completed (operation counts, lattice <-> box transfer, dictionary),
shared definitions (fully defined, no sorry)

Paper: Appendix C, paragraph "Unrestricted digital algorithms", first sentence. Sources: BOOLEAN notes,
`ONE_BIT`, `LOCALIZE`, part Yo (`GwExponent/Algebra/Yo*.lean`, the statistical maps on real data).

## 1. Cost model: randomized Boolean circuits (straight-line programs)
The paper's question is whether an `O(n^{2-ε})`-TIME algorithm exists. The RAM model of `GWCeiling/Q13Ops.lean`
charges an operation with `k` operands and an ARBITRARY real function `f` the cost `k/2`; in that model the
Boolean chirp problem is solved with `O(n)` cost (read the `2n` bits, apply the optimal test as one operation),
so it cannot carry the `n^{2-ε}` question (it counts samples, which is what Q13 needs). We therefore use the
standard bounded model: Boolean circuits with fan-in-2 gates (any of the 16 binary Boolean functions, cost 1
each), data inputs and uniformly random input bits. A time-`T` RAM program with words of `O(log n)` bits gives
circuits of size `T polylog T` (standard, not formalised); circuit lower bounds are time lower bounds.

* `Wire.inp i` (input bit `i`), `Wire.gt g` (output of gate `g`; gates are numbered from `0` in list order).
  A reference to a gate that does not precede the current gate reads `false` (all definitions total).
* `Circ`: gate list and output wire list; `Circ.out C x o` = value of output `o` on input `x : ℕ → Bool`;
  `Circ.size` = number of gates.
* `Circ.subst A M σ`: run `M`, then `A` with input `i` replaced by the wire `σ i` of `M` (gate indices of `A`
  shifted by `M.size`). Size `M.size + A.size` by definition.
* `RCirc`: a randomized test: circuit, `N` data bits (inputs `0..N-1`), `R` random bits (inputs `N..N+R-1`),
  decision = output `0`. `accR A z` = acceptance probability on data bits `z` (uniform average over the `2^R`
  random strings).
* `RCirc.pre A M N' R'`: the test `A` run on the output of the randomized map `M` (data `N'` bits, `R'` random
  bits of its own, then the `A.R` random bits of `A`).

## 2. Digital Gaussian data: the equiprobable (probability-integral-transform) quantizer
A real sample `y` is recorded as its sign `decide (0 < y)` and `b` magnitude bits
`k = ⌊2^b F(|y|)⌋`, `F(z) = 2Φ(z) - 1 = gSignMean z = P(|Y| ≤ z)` (the quantizer with `2^b` magnitude bins of equal
null probability). Under the null every recorded bit is a fair coin (`YwPit`). `digit`, `digitVec`; bit layout
`dBits` (sample `e = 2 l + c`, bit `0` = sign, bits `1..b` = magnitude, most significant first).
`qT B c d` = probability of the record `d` for `Y ~ N(c, 1)`.

## 3. The simulation map (signs -> digital Gaussian data)
For a sign `u` and fresh uniform `K` (`B` bits) and `U` (`r` bits): output `(σ, K)` with `σ = u` if
`U < τ(top_t K)` and `σ = ¬u` otherwise (`top_t K = K / 2^(B-t)`, the leading `t` bits). The table
`tabTau L t r i = ⌊2^r (1 + min(q_i, L)/L)/2⌋`, `q_i = pitLeft t i` the left end of the `i`-th magnitude bin of
resolution `t`. With sign mean `a` the output record has law `qS B t g a`,
`qS(s, k) = 2^{-B} (1 + sgn s · a · g(top_t k))/2`, `g i = 2 τ_i / 2^r - 1` (`tabG`).
Circuits: `eqGates` (leading bits equal a constant), `cmpGates` (`U < τ`), `simSample`, `simCirc`.

## 4. Sign-domain rotation by a fixed cubic phase offset (lattice -> box)
Pair `l` with angle `ψ = cphaseR m δ l`, `c = cos ψ`, `s = sin ψ`: with probability `p = |c|/(|c|+|s|)` output
`(sgn c · u₀, sgn c · u₁)`, otherwise `(-sgn s · u₁, sgn s · u₀)`; then keep each bit with probability
`ρ₀ (|c|+|s|)/√2`, else replace it by a fair coin. Exact on the null (fair bits stay fair and independent), and
the pair means become `ρ₀/√2 · rot(ψ)(a₀, a₁)` (`rotMeanIdeal`), up to rounding of the probabilities to `r` bits
(`rotTauP`, `rotTauK`) and an `O(a²)` correlation inside the pair (`qRot` = exact pair law).
Circuits: `rotPair`, `rotCirc`.

## 5. Problems
* Boolean chirp problem (BOOLEAN; `Streaming.Defs`): `boolNull`, `boolAlt m h B` (uniform label on the lattice
  `Label m`, sign means `chirpMean m h θ`).
* Digital Gaussian chirp problem, lattice prior: `dNull`, `dAltLat m b hG A`; box prior (uniform real label on
  `boxM m = [0,m) × [0,m²) × [0,m³)`): `dAltBox m b hG A`.
* GW dictionary (`gwSignal`, Footprint/Defs): span `T = m`, rate `B = m²`, times `t_l = m · ctime m l`,
  physical box `physBox = [0,1/16) × [0,1/8) × [0,3/8)`, `thetaOf m λ = (16 m λ₁, 8 m² λ₂, (8/3) m³ λ₃)`,
  amplitude `hG = √κ √m / D`. Critical family: `critM τ₀ D = ⌈τ₀ D² log D⌉₊`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

/-! ### 1. Circuits -/

/-- A wire: an input bit or the output of a gate. -/
inductive Wire where
  | inp (i : ℕ)
  | gt (g : ℕ)

/-- A fan-in-2 gate computing an arbitrary binary Boolean function of two wires. -/
structure Gate where
  f : Bool → Bool → Bool
  a : Wire
  b : Wire

/-- A straight-line Boolean circuit with designated output wires. -/
structure Circ where
  gates : List Gate
  outs : List Wire

/-- Value of a wire, given the input bits and the values of the gates evaluated so far. -/
def wval (x : ℕ → Bool) (vs : List Bool) : Wire → Bool
  | .inp i => x i
  | .gt g => vs.getD g false

/-- Values of all gates, in order. -/
def gvals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun vs G => vs ++ [G.f (wval x vs G.a) (wval x vs G.b)]) []

/-- Number of gates. -/
def Circ.size (C : Circ) : ℕ := C.gates.length

/-- Value of output `o` (`false` if there is no such output). -/
def Circ.out (C : Circ) (x : ℕ → Bool) (o : ℕ) : Bool :=
  match C.outs[o]? with
  | some w => wval x (gvals x C.gates) w
  | none => false

/-- Substitution of wires: inputs by `σ`, gate `g` by gate `k + g`. -/
def Wire.remap (σ : ℕ → Wire) (k : ℕ) : Wire → Wire
  | .inp i => σ i
  | .gt g => .gt (k + g)

def Gate.remap (σ : ℕ → Wire) (k : ℕ) (G : Gate) : Gate := ⟨G.f, G.a.remap σ k, G.b.remap σ k⟩

/-- Run `M`, then `A` with its input `i` read from the wire `σ i` of `M`. -/
def Circ.subst (A M : Circ) (σ : ℕ → Wire) : Circ :=
  ⟨M.gates ++ A.gates.map (Gate.remap σ M.size), A.outs.map (Wire.remap σ M.size)⟩

/-- A wire refers only to inputs `< N` and gates `< k`. -/
def Wire.Below (N k : ℕ) : Wire → Prop
  | .inp i => i < N
  | .gt g => g < k

/-- Well-formed: every gate reads inputs `< N` and earlier gates; every output reads inputs `< N` and gates. -/
def Circ.WF (C : Circ) (N : ℕ) : Prop :=
  (∀ p (hp : p < C.gates.length), (C.gates[p]'hp).a.Below N p ∧ (C.gates[p]'hp).b.Below N p) ∧
    ∀ w ∈ C.outs, w.Below N C.size

/-- A randomized test: data bits `0..N-1`, random bits `N..N+R-1`, decision = output `0`. -/
structure RCirc where
  C : Circ
  N : ℕ
  R : ℕ

/-- Input vector from data bits `z` and random bits `ω` (both indexed from `0`). -/
def joinIn (N : ℕ) (z ω : ℕ → Bool) : ℕ → Bool := fun i => if i < N then z i else ω (i - N)

/-- A finite random string as a bit sequence (`false` beyond its length). -/
def finSeq {R : ℕ} (ω : Fin R → Bool) : ℕ → Bool := fun i => if h : i < R then ω ⟨i, h⟩ else false

/-- Acceptance probability of the randomized test `A` on the data bits `z`. -/
noncomputable def accR (A : RCirc) (z : ℕ → Bool) : ℝ :=
  (∑ ω : Fin A.R → Bool, if A.C.out (joinIn A.N z (finSeq ω)) 0 then (1 : ℝ) else 0) / 2 ^ A.R

/-- The test `A` run on the outputs of the map `M` (data `N'` bits, `R'` random bits of `M`, then the random
bits of `A`). -/
def RCirc.pre (A : RCirc) (M : Circ) (N' R' : ℕ) : RCirc :=
  ⟨A.C.subst M (fun i => if i < A.N then M.outs.getD i (.inp 0) else .inp (N' + R' + (i - A.N))),
    N', R' + A.R⟩

/-- The test `A` with its data inputs renamed by `π` (no gates). -/
def RCirc.rewire (A : RCirc) (π : ℕ → ℕ) (N' : ℕ) : RCirc :=
  ⟨A.C.subst ⟨[], []⟩ (fun i => if i < A.N then .inp (π i) else .inp (N' + (i - A.N))), N', A.R⟩

/-! ### Data layouts -/

/-- Index of the coordinate `(l, c)`: `2 l + c`. -/
def bIdx {m : ℕ} (j : CIdx m) : ℕ := 2 * (j.1 : ℕ) + (j.2 : ℕ)

/-- Inverse of `bIdx` on `e < 2 m³`. -/
def bDec (m e : ℕ) (h : e < 2 * m ^ 3) : CIdx m := (⟨e / 2, by omega⟩, ⟨e % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- Bit layout of Boolean data. -/
def bBits {m : ℕ} (x : CIdx m → Bool) : ℕ → Bool := fun e => if h : e < 2 * m ^ 3 then x (bDec m e h) else false

/-- Bit layout of digital data at format `b`: sample `e` occupies bits `(b+1) e .. (b+1) e + b`; bit `0` is the
sign, bit `p ∈ [1, b]` is bit `b - p` of the magnitude index (most significant first). -/
def dBits {m b : ℕ} (d : CIdx m → Bool × Fin (2 ^ b)) : ℕ → Bool := fun i =>
  if h : i < (b + 1) * (2 * m ^ 3) then
    (let j := bDec m (i / (b + 1)) ((Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).2 (by rwa [mul_comm] at h))
     let p := i % (b + 1)
     if p = 0 then (d j).1 else Nat.testBit (d j).2.val (b - p))
  else false

/-- Data index of bit `p` of sample `e` at format `b`. -/
def dIdx (b e p : ℕ) : ℕ := (b + 1) * e + p

/-! ### 2. Digital Gaussian data -/

/-- Magnitude index `min(⌊2^b F(|y|)⌋, 2^b - 1)`, `F = gSignMean = 2Φ - 1`. -/
noncomputable def pitIdx (b : ℕ) (y : ℝ) : Fin (2 ^ b) :=
  ⟨min ⌊(2 : ℝ) ^ b * gSignMean |y|⌋₊ (2 ^ b - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos)⟩

/-- Digital record of one real sample: sign and magnitude index. -/
noncomputable def digit (b : ℕ) (y : ℝ) : Bool × Fin (2 ^ b) := (decide (0 < y), pitIdx b y)

/-- Digital record of a data vector. -/
noncomputable def digitVec {ι : Type*} (b : ℕ) (y : ι → ℝ) : ι → Bool × Fin (2 ^ b) := fun j => digit b (y j)

/-- Probability of the record `d` for one sample `Y ~ N(c, 1)`. -/
noncomputable def qT (B : ℕ) (c : ℝ) (d : Bool × Fin (2 ^ B)) : ℝ :=
  ((gaussianReal c 1) {y | digit B y = d}).toReal

/-- Left end of the `i`-th magnitude bin at resolution `t`: `inf {z ≥ 0 : i/2^t ≤ F z}`. -/
noncomputable def pitLeft (t i : ℕ) : ℝ := sInf {z : ℝ | 0 ≤ z ∧ (i : ℝ) / 2 ^ t ≤ gSignMean z}

/-- Leading `t` bits of a `B`-bit index. -/
def topBits (B t k : ℕ) : ℕ := k / 2 ^ (B - t)

/-! ### 3. The simulation map -/

/-- Table of comparison thresholds: `τ_i = ⌊2^r (1 + min(q_i, L)/L)/2⌋₊ ∈ [0, 2^r]`. -/
noncomputable def tabTau (L : ℝ) (t r i : ℕ) : ℕ := ⌊(2 : ℝ) ^ r * (1 + min (pitLeft t i) L / L) / 2⌋₊

/-- Effective table value `g_i = 2 τ_i / 2^r - 1` (sign kept with probability `(1 + g_i)/2`). -/
noncomputable def tabG (L : ℝ) (t r i : ℕ) : ℝ := 2 * (tabTau L t r i : ℝ) / 2 ^ r - 1

/-- Simulated per-sample law at sign mean `a`: `2^{-B} (1 + sgn s · a · g(top_t k))/2`. -/
noncomputable def qS (B t : ℕ) (g : ℕ → ℝ) (a : ℝ) (d : Bool × Fin (2 ^ B)) : ℝ :=
  (1 + sgn d.1 * a * g (topBits B t d.2.val)) / 2 / 2 ^ B

/-- Semantic simulation map: sign `u`, magnitude `K`, coin `U` give `(if U < τ(top K) then u else ¬u, K)`. -/
def simOne (B t r : ℕ) (tau : ℕ → ℕ) (u : Bool) (KU : Fin (2 ^ B) × Fin (2 ^ r)) : Bool × Fin (2 ^ B) :=
  (if KU.2.val < tau (topBits B t KU.1.val) then u else !u, KU.1)

/-- Truncation of a `B`-bit record to `b` bits (leading bits). -/
def truncRec (B b : ℕ) (d : Bool × Fin (2 ^ B)) : Bool × Fin (2 ^ b) :=
  (d.1, ⟨min (d.2.val / 2 ^ (B - b)) (2 ^ b - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos)⟩)

/-- Gates testing whether the leading `t` bits (wires `kw 0, ..., kw (t-1)`, most significant first) equal `i`;
first gate index `k`. Returns the gates and the output wire. Size `t + 1`. -/
def eqGates (i t : ℕ) (kw : ℕ → Wire) (k : ℕ) : List Gate × Wire :=
  let g0 : Gate := ⟨fun _ _ => true, .inp 0, .inp 0⟩
  let gs := (List.range t).map (fun p =>
    (⟨fun acc v => acc && (v == Nat.testBit i (t - 1 - p)),
      (if p = 0 then .gt k else .gt (k + p)), kw p⟩ : Gate))
  (g0 :: gs, .gt (k + t))

/-- Comparator scan over the remaining `c` bits (bit `p = r - c`, weight `2^(r-1-p)`) with state wires `eq`
(prefix equal) and `lt` (prefix smaller); next gate index `k`. -/
def cmpScan (τ r : ℕ) (uw : ℕ → Wire) : ℕ → ℕ → Wire → Wire → List Gate × Wire
  | 0, _, _, lt => ([], lt)
  | (c + 1), k, eq, lt =>
    if Nat.testBit τ (r - 1 - (r - (c + 1))) then
      let g1 : Gate := ⟨fun e u => e && !u, eq, uw (r - (c + 1))⟩
      let g2 : Gate := ⟨fun l v => l || v, lt, .gt k⟩
      let g3 : Gate := ⟨fun e u => e && u, eq, uw (r - (c + 1))⟩
      let rest := cmpScan τ r uw c (k + 3) (.gt (k + 2)) (.gt (k + 1))
      (g1 :: g2 :: g3 :: rest.1, rest.2)
    else
      let g1 : Gate := ⟨fun e u => e && !u, eq, uw (r - (c + 1))⟩
      let rest := cmpScan τ r uw c (k + 1) (.gt k) lt
      (g1 :: rest.1, rest.2)

/-- Comparator `U < τ` for the `r`-bit number `U` on wires `uw 0, ..., uw (r-1)` (most significant first);
first gate index `k`. Size at most `3 r + 2`. -/
def cmpGates (τ r : ℕ) (uw : ℕ → Wire) (k : ℕ) : List Gate × Wire :=
  if 2 ^ r ≤ τ then ([⟨fun _ _ => true, .inp 0, .inp 0⟩], .gt k)
  else
    let rest := cmpScan τ r uw r (k + 2) (.gt k) (.gt (k + 1))
    (⟨fun _ _ => true, .inp 0, .inp 0⟩ :: ⟨fun _ _ => false, .inp 0, .inp 0⟩ :: rest.1, rest.2)

/-- One step of `simSample`: table entry `i`. State: gates so far, next gate index, accumulator wire. -/
def simStep (B t r : ℕ) (tau : ℕ → ℕ) (rBase : ℕ) (st : List Gate × ℕ × Wire) (i : ℕ) :
    List Gate × ℕ × Wire :=
  let e := eqGates i t (fun p => .inp (rBase + p)) st.2.1
  let k2 := st.2.1 + e.1.length
  let c := cmpGates (tau i) r (fun p => .inp (rBase + B + p)) k2
  let k3 := k2 + c.1.length
  (st.1 ++ e.1 ++ c.1 ++ [⟨fun x y => x && y, e.2, c.2⟩, ⟨fun x y => x || y, st.2.2, .gt k3⟩],
    k3 + 2, .gt (k3 + 1))

/-- Simulation circuit for one sample: sign on input `uIn`, magnitude bits `K` on inputs `rBase .. rBase+B-1`,
coin bits `U` on inputs `rBase+B .. rBase+B+r-1` (most significant first); first gate index `k`.
Returns the gates and the output sign wire `σ`. -/
def simSample (B t r : ℕ) (tau : ℕ → ℕ) (uIn rBase k : ℕ) : List Gate × Wire :=
  let st := (List.range (2 ^ t)).foldl (simStep B t r tau rBase)
    ([⟨fun _ _ => false, .inp 0, .inp 0⟩], k + 1, .gt k)
  (st.1 ++ [⟨fun kp u => !(xor kp u), st.2.2, .inp uIn⟩], .gt (k + st.1.length))

/-- Gates and output wires of the simulation circuit for the samples `0, ..., e-1`
(sample `e` reads sign input `e` and random block `n2 + e (B + r)`; outputs at format `b`). -/
def simAll (b B t r : ℕ) (tau : ℕ → ℕ) (n2 : ℕ) : ℕ → List Gate × List Wire
  | 0 => ([], [])
  | (e + 1) =>
    let prev := simAll b B t r tau n2 e
    let s := simSample B t r tau e (n2 + e * (B + r)) prev.1.length
    (prev.1 ++ s.1, prev.2 ++ (s.2 :: (List.range b).map (fun p => .inp (n2 + e * (B + r) + p))))

/-- The simulation circuit for the Boolean chirp problem at `n = m³`: data = the `2n` signs, random bits
`2n (B + r)`, outputs = the `2n (b + 1)` bits of the digital record at format `b ≤ B`. -/
def simCirc (m b B t r : ℕ) (tau : ℕ → ℕ) : Circ :=
  let A := simAll b B t r tau (2 * m ^ 3) (2 * m ^ 3)
  ⟨A.1, A.2⟩

/-- Per-sample gate count bound of the simulation circuit. -/
def simCost (t r : ℕ) : ℕ := 2 ^ t * (t + 3 * r + 6) + 2

/-! ### 4. Sign-domain rotation -/

/-- `true` iff the bit must be flipped to multiply by `sgn x` (`x < 0`). -/
noncomputable def negB (x : ℝ) : Bool := decide (x < 0)

/-- Rounded identity probability `⌊2^r |c|/(|c|+|s|)⌋₊` of pair `l` (angle `ψ = cphaseR m δ l`). -/
noncomputable def rotTauP (m : ℕ) (δ : ℝ × ℝ × ℝ) (r : ℕ) (l : Fin (m ^ 3)) : ℕ :=
  ⌊(2 : ℝ) ^ r * (|Real.cos (cphaseR m δ l)| /
    (|Real.cos (cphaseR m δ l)| + |Real.sin (cphaseR m δ l)|))⌋₊

/-- Rounded keep probability `⌊2^r ρ₀ (|c|+|s|)/√2⌋₊`. -/
noncomputable def rotTauK (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (l : Fin (m ^ 3)) : ℕ :=
  ⌊(2 : ℝ) ^ r * (ρ₀ * (|Real.cos (cphaseR m δ l)| + |Real.sin (cphaseR m δ l)|) / Real.sqrt 2)⌋₊

/-- Ideal rotated pair means `ρ₀/√2 · rot(ψ)(a₀, a₁)`. -/
noncomputable def rotMeanIdeal (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (a : CIdx m → ℝ) (j : CIdx m) : ℝ :=
  ρ₀ / Real.sqrt 2 *
    (if j.2 = 0 then Real.cos (cphaseR m δ j.1) * a (j.1, 0) - Real.sin (cphaseR m δ j.1) * a (j.1, 1)
     else Real.sin (cphaseR m δ j.1) * a (j.1, 0) + Real.cos (cphaseR m δ j.1) * a (j.1, 1))

/-- Semantic rotation of one pair `(u₀, u₁)` with random inputs: `S` (identity coin, `r` bits), `K₀`, `K₁`
(keep coins), fair replacement bits `f₀`, `f₁`; constants `τp`, `τk`, flips `fc = negB c`, `fs = negB s`. -/
def rotOne (τp τk : ℕ) (fc fs : Bool) (u : Bool × Bool) {r : ℕ}
    (w : Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) × Bool × Bool) : Bool × Bool :=
  let v0 := if w.1.val < τp then xor u.1 fc else xor u.2 (!fs)
  let v1 := if w.1.val < τp then xor u.2 fc else xor u.1 fs
  (if w.2.1.val < τk then v0 else w.2.2.2.1, if w.2.2.1.val < τk then v1 else w.2.2.2.2)

/-- Exact law of the rotated pair given independent input signs with means `a₀, a₁`
(`P(u = (β₀, β₁)) = (1 + a₀ sgn β₀)(1 + a₁ sgn β₁)/4`), averaged over the random inputs. -/
noncomputable def qRot (τp τk r : ℕ) (fc fs : Bool) (a₀ a₁ : ℝ) (v : Bool × Bool) : ℝ :=
  ∑ u : Bool × Bool, (1 + a₀ * sgn u.1) / 2 * ((1 + a₁ * sgn u.2) / 2) *
    ((∑ w : Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) × Bool × Bool,
        if rotOne τp τk fc fs u w = v then (1 : ℝ) else 0) / (2 ^ r * 2 ^ r * 2 ^ r * 4))

/-- A 2-input multiplexer `if s then x else y` as three gates at indices `k, k+1, k+2`; output `.gt (k+2)`. -/
def muxGates (s x y : Wire) (k : ℕ) : List Gate :=
  [⟨fun s x => s && x, s, x⟩, ⟨fun s y => !s && y, s, y⟩, ⟨fun p q => p || q, .gt k, .gt (k + 1)⟩]

/-- Rotation circuit for pair `l`: signs on inputs `2l`, `2l+1`; random block at `rb`: `S` (`r` bits), `K₀`,
`K₁` (`r` bits each), `f₀`, `f₁`; first gate index `k`. Returns gates and the two output wires. -/
def rotPair (τp τk r : ℕ) (fc fs : Bool) (l rb k : ℕ) : List Gate × Wire × Wire :=
  let cS := cmpGates τp r (fun p => .inp (rb + p)) k
  let k1 := k + cS.1.length
  let c0 := cmpGates τk r (fun p => .inp (rb + r + p)) k1
  let k2 := k1 + c0.1.length
  let c1 := cmpGates τk r (fun p => .inp (rb + 2 * r + p)) k2
  let k3 := k2 + c1.1.length
  -- k3: u₀ xor fc, k3+1: u₁ xor ¬fs, k3+2: u₁ xor fc, k3+3: u₀ xor fs
  let lits : List Gate := [⟨fun u _ => xor u fc, .inp (2 * l), .inp (2 * l)⟩,
    ⟨fun u _ => xor u (!fs), .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fc, .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fs, .inp (2 * l), .inp (2 * l)⟩]
  let m0 := muxGates cS.2 (.gt k3) (.gt (k3 + 1)) (k3 + 4)        -- v₀ at k3+6
  let m1 := muxGates cS.2 (.gt (k3 + 2)) (.gt (k3 + 3)) (k3 + 7)  -- v₁ at k3+9
  let w0 := muxGates c0.2 (.gt (k3 + 6)) (.inp (rb + 3 * r)) (k3 + 10)      -- w₀ at k3+12
  let w1 := muxGates c1.2 (.gt (k3 + 9)) (.inp (rb + 3 * r + 1)) (k3 + 13)  -- w₁ at k3+15
  (cS.1 ++ c0.1 ++ c1.1 ++ lits ++ m0 ++ m1 ++ w0 ++ w1, .gt (k3 + 12), .gt (k3 + 15))

/-- Gates and outputs of the rotation circuit for the pairs `0, ..., l-1` (random block of pair `l` at
`n2 + l (3 r + 2)`). -/
noncomputable def rotAll (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) : ℕ → List Gate × List Wire
  | 0 => ([], [])
  | (l + 1) =>
    let prev := rotAll m δ ρ₀ r l
    let τp := if h : l < m ^ 3 then rotTauP m δ r ⟨l, h⟩ else 0
    let τk := if h : l < m ^ 3 then rotTauK m δ ρ₀ r ⟨l, h⟩ else 0
    let fc := if h : l < m ^ 3 then negB (Real.cos (cphaseR m δ ⟨l, h⟩)) else false
    let fs := if h : l < m ^ 3 then negB (Real.sin (cphaseR m δ ⟨l, h⟩)) else false
    let s := rotPair τp τk r fc fs l (2 * m ^ 3 + l * (3 * r + 2)) prev.1.length
    (prev.1 ++ s.1, prev.2 ++ [s.2.1, s.2.2])

/-- The rotation circuit: data = `2n` signs, random bits `n (3 r + 2)`, outputs = `2n` signs. -/
noncomputable def rotCirc (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) : Circ :=
  ⟨(rotAll m δ ρ₀ r (m ^ 3)).1, (rotAll m δ ρ₀ r (m ^ 3)).2⟩

/-- Per-pair gate count bound of the rotation circuit. -/
def rotCost (r : ℕ) : ℕ := 9 * r + 22

/-! ### 5. Problems -/

/-- Null acceptance of a Boolean test circuit. -/
noncomputable def boolNull {m : ℕ} (B : RCirc) : ℝ := expect (nullLaw (ι := CIdx m)) (fun x => accR B (bBits x))

/-- Acceptance of a Boolean test circuit, averaged over the uniform lattice label, sign amplitude `h`. -/
noncomputable def boolAlt (m : ℕ) (h : ℝ) (B : RCirc) : ℝ := mixExpect (chirpMean m h) (fun x => accR B (bBits x))

/-- Null acceptance of a digital test circuit (format `b`) on digitized `N(0, I)` data. -/
noncomputable def dNull (m b : ℕ) (A : RCirc) : ℝ :=
  ∫ y, accR A (dBits (digitVec b y)) ∂(gNull (CIdx m))

/-- Acceptance of a digital test at the real label `θ`, Gaussian amplitude `hG`. -/
noncomputable def dAcc (m b : ℕ) (hG : ℝ) (A : RCirc) (θ : ℝ × ℝ × ℝ) : ℝ :=
  ∫ y, accR A (dBits (digitVec b y)) ∂(gShift (chirpMeanR m hG θ))

/-- Lattice prior: average of `dAcc` over the labels `Label m`. -/
noncomputable def dAltLat (m b : ℕ) (hG : ℝ) (A : RCirc) : ℝ :=
  (∑ θ : Label m, dAcc m b hG A (labelR θ)) / (Fintype.card (Label m) : ℝ)

/-- The label box `[0, m) × [0, m²) × [0, m³)` (θ-coordinates). -/
noncomputable def boxM (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Set.Ico 0 (m : ℝ) ×ˢ (Set.Ico 0 ((m : ℝ) ^ 2) ×ˢ Set.Ico 0 ((m : ℝ) ^ 3))

/-- The unit cell `[0, 1)³` of label offsets. -/
noncomputable def cell : Set (ℝ × ℝ × ℝ) := Set.Ico 0 1 ×ˢ (Set.Ico 0 1 ×ˢ Set.Ico 0 1)

/-- Box prior: uniform average of `dAcc` over `boxM m`. -/
noncomputable def dAltBox (m b : ℕ) (hG : ℝ) (A : RCirc) : ℝ := ⨍ θ in boxM m, dAcc m b hG A θ

/-! ### Error terms -/

/-- Table error bound: `12 e^{-L²/2}/L² + 3 (2^{-t}/(2 φ(L)))² + 3 (L 2^{1-r})²`, `φ(L) = e^{-L²/2}/√(2π)`. -/
noncomputable def ywTab (L : ℝ) (t r : ℕ) : ℝ :=
  12 * Real.exp (-(L ^ 2) / 2) / L ^ 2 +
    3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 +
    3 * (L * 2 / 2 ^ r) ^ 2

/-- Simulation error: `½ √(exp(4(e-2) ∑ μ⁴ + 4 ε_tab ∑ μ²) - 1)`. -/
noncomputable def ywErrSim {ι : Type*} [Fintype ι] (L : ℝ) (t r : ℕ) (μ : ι → ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (4 * (Real.exp 1 - 2) * ∑ j, μ j ^ 4 + 4 * ywTab L t r * ∑ j, μ j ^ 2) - 1)

/-- Simulation error on the chirp problem (`∑ μ² ≤ hG²`, `∑ μ⁴ ≤ hG⁴/n`). -/
noncomputable def ywChirpErrSim (m : ℕ) (hG L : ℝ) (t r : ℕ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (4 * (Real.exp 1 - 2) * hG ^ 4 / (m : ℝ) ^ 3 + 4 * ywTab L t r * hG ^ 2) - 1)

/-- Rotation error on the chirp problem at sign amplitude `h`: `½ √(exp(64·4^{-r} h² + 4 h⁴/n) - 1)`. -/
noncomputable def ywChirpErrRot (m : ℕ) (h : ℝ) (r : ℕ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * h ^ 2 + 4 * h ^ 4 / (m : ℝ) ^ 3) - 1)

/-! ### 6. GW dictionary -/

/-- The physical parameter box `[0, 1/16) × [0, 1/8) × [0, 3/8)` (frequency, first and second derivative, in the
units where the span is `T = m`). -/
noncomputable def physBox : Set (ℝ × ℝ × ℝ) := Set.Ico 0 (1 / 16) ×ˢ (Set.Ico 0 (1 / 8) ×ˢ Set.Ico 0 (3 / 8))

/-- Normalised label of the physical parameter `λ` at span `T = m`: `(16 m λ₁, 8 m² λ₂, (8/3) m³ λ₃)`. -/
noncomputable def thetaOf (m : ℕ) (lam : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (16 * m * lam.1, 8 * (m : ℝ) ^ 2 * lam.2.1, 8 / 3 * (m : ℝ) ^ 3 * lam.2.2)

/-- Sample times `t_l = m · ctime m l` (span `m`, rate `m²`). -/
noncomputable def gwTimes (m : ℕ) : Fin (m ^ 3) → ℝ := fun l => (m : ℝ) * ctime m l

/-- The complex chirp samples of `gwSignal` (before the isometry `U`). -/
noncomputable def gwVec {n : ℕ} (t : Fin n → ℝ) (B D κ : ℝ) (lam : ℝ × ℝ × ℝ) : Fin n → ℂ :=
  fun j => ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (GwExponent.dot3 lam (GwExponent.cubicp (t j)) : ℂ))

/-- Gaussian amplitude of the GW problem at span `m`, depth `D`, `κ`: `hG = √κ √m / D`. -/
noncomputable def gwAmp (m : ℕ) (D κ : ℝ) : ℝ := Real.sqrt κ * Real.sqrt m / D

/-- Critical span `m = ⌈τ₀ D² log D⌉₊`. -/
noncomputable def critM (τ₀ D : ℝ) : ℕ := ⌈τ₀ * D ^ 2 * Real.log D⌉₊

/-! ### 7. Parameter choices for the asymptotic statements (`λ = log n`, `n = m³`) -/

/-- Clip level `L = √(6 log log n)`. -/
noncomputable def ywL (m : ℕ) : ℝ := Real.sqrt (6 * Real.log (Real.log ((m : ℝ) ^ 3)))

/-- Table resolution `t = ⌈4 log₂ log n⌉₊`. -/
noncomputable def ywT (m : ℕ) : ℕ := ⌈4 * Real.logb 2 (Real.log ((m : ℝ) ^ 3))⌉₊

/-- Coin precision `r = ⌈log₂ n⌉₊ + 1`. -/
noncomputable def ywR (m : ℕ) : ℕ := ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ + 1

/-! ### 8. Semantic forms of the two circuits (used to state the circuit/law links) -/

/-- Value of the `r` bits `x base, ..., x (base + r - 1)` read most significant first. -/
def bitsVal (x : ℕ → Bool) (base r : ℕ) : ℕ :=
  ∑ p ∈ Finset.range r, if x (base + p) then 2 ^ (r - 1 - p) else 0

/-- Average of a digital test (format `b`) over the simulation randomness, given the signs `x`. -/
noncomputable def simAvg (m b B t r : ℕ) (tau : ℕ → ℕ) (f : (CIdx m → Bool × Fin (2 ^ b)) → ℝ)
    (x : CIdx m → Bool) : ℝ :=
  (∑ ω : CIdx m → Fin (2 ^ B) × Fin (2 ^ r), f (fun j => truncRec B b (simOne B t r tau (x j) (ω j)))) /
    ((2 : ℝ) ^ B * 2 ^ r) ^ (2 * m ^ 3)

/-- Random inputs of one rotated pair. -/
abbrev RotRand (r : ℕ) := Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) × Bool × Bool

/-- Semantic rotation of all pairs. -/
noncomputable def rotVec (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (x : CIdx m → Bool)
    (ω : Fin (m ^ 3) → RotRand r) : CIdx m → Bool := fun j =>
  let o := rotOne (rotTauP m δ r j.1) (rotTauK m δ ρ₀ r j.1) (negB (Real.cos (cphaseR m δ j.1)))
    (negB (Real.sin (cphaseR m δ j.1))) (x (j.1, 0), x (j.1, 1)) (ω j.1)
  if j.2 = 0 then o.1 else o.2

/-- Average of a sign test over the rotation randomness, given the signs `x`. -/
noncomputable def rotAvg (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (f : (CIdx m → Bool) → ℝ)
    (x : CIdx m → Bool) : ℝ :=
  (∑ ω : Fin (m ^ 3) → RotRand r, f (rotVec m δ ρ₀ r x ω)) / ((2 : ℝ) ^ r * 2 ^ r * 2 ^ r * 4) ^ (m ^ 3)

end GwPaper.Yw

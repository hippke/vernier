-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwReach.Shift

/-!
# Tg: shared definitions of sub-part Tg (group Ct): model lemmas of the rectangular-grid (fftgrid) stage laws

Sub-part Tg (the design notes of part Tg) formalises the mathematical facts behind the
stage laws of the certified atlas rows whose banks are rectangular frequency grids (`fftgrid`: FFT bins, interbins,
zoom transforms, Brady FDMT trees), i.e. the R8 "Theorem S" framework that the family certifiers of N2, N3/MTF, SS-chain,
H, G-ib, R9-FDMT and R15 share, the R9 coherent-block amplitude bound (Lemma C2), the R5 Lemma S4 phase-error amplitude
bound (AZF Lemma Z2), the Brady dyadic-path identities (R9 Lemma FDMT-1, corrected by the R9 audit notes, m1) and the interval-image
count of the column-sliced trees (N2 Lemma CS-1).
Sources: the R8 segment-law notes (Lemmas S1-S8, Theorem S, sect. 4 interbinning),
the R9 FDMT / coherent-block notes (Lemmas Z1, Z2, FDMT-0, FDMT-1, C1, C2), the N2-family notes (SC-A, CS-1, C2-SC/D4),
the N3/MTF-family notes (MTF-0..3), the R9 audit notes (m1, m2).

All definitions are plain (no `sorry`).
* `ampW ν w c x y z`: complex amplitude of a segment for the sample law `ν` (the uniform law `segUnif` on
  `[-1/2, 1/2]` in the continuous-time model; a discrete uniform law for an `n`-sample DFT), window `w`, chirp centring
  constant `c` (`0` in R8, `1/12` in N2/R9) and the normalised residuals `x` (frequency, bins), `y` (fd, `ḟ h²`),
  `z` (fdd, `f̈ h³`): `∫ w(u) exp(i(2π x u + π y (u² - c) + π z u³/3)) dν(u)`.
* `bernTail δ V b = exp(-δ²/(2(V + b δ/3)))`: the one-sided Bernstein tail.
* `bradyPath L Δ s`: the Brady dyadic digital line of drift index `Δ` over `2^L` segments (R9 Definition; the tree of
  `mc_verify_r9.path_brady`: left half = path of `⌊Δ/2⌋`, right half = the same plus `⌈Δ/2⌉`).
* `bradyW L d k`: the bit weights of the path residual (R9 Lemma FDMT-1, `opt_r9_fast.get_brady_E`).
* `convN`: additive convolution of a list of measures on `ℝ`; `pmfConv`: discrete convolution of pmfs on `ℕ`;
  `levelMeasure Lv p`: the law with mass `p q` at the level `q/Lv`.
* `shiftAvg w a A`: average of `w` over `[A - a, A + a]` (the mean of `w(A + R)`, `R ~ U[-a, a]`).
* `minAbs lo hi`, `maxAbs lo hi`: smallest and largest `|A|` over the interval `[lo, hi]`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Phase (radians) of the segment template mismatch: `2π x u + π y (u² - c) + π z u³/3`. -/
def segPhase (c x y z u : ℝ) : ℝ :=
  2 * Real.pi * x * u + Real.pi * y * (u ^ 2 - c) + Real.pi * z * u ^ 3 / 3

/-- Complex segment amplitude with sample law `ν` and window `w` (see the module docstring). -/
def ampW (ν : Measure ℝ) (w : ℝ → ℂ) (c x y z : ℝ) : ℂ :=
  ∫ u, w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) ∂ν

/-- The uniform law on `[-1/2, 1/2]` (normalised segment time `u = τ/h`; Lebesgue measure, total mass 1). -/
def segUnif : Measure ℝ := volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2))

/-- One-sided Bernstein tail `exp(-δ²/(2(V + b δ/3)))` (R8 Lemma S6/S6', `twins.law_bernstein`). -/
def bernTail (δ V b : ℝ) : ℝ := Real.exp (-(δ ^ 2) / (2 * (V + b * δ / 3)))

/-- Brady dyadic digital line (the R9 FDMT / coherent-block notes, sect. 4, Definition; `mc_verify_r9.path_brady`): over `2^(ℓ+1)` segments the
path of drift index `d` is the path of `d / 2` on the left half and the same plus `d / 2 + d % 2` on the right half. -/
def bradyPath : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | ℓ + 1, d, s => if s < 2 ^ ℓ then bradyPath ℓ (d / 2) s else (d / 2 + d % 2) + bradyPath ℓ (d / 2) (s - 2 ^ ℓ)

/-- Bit `j` of a natural number. -/
def natBit (n j : ℕ) : ℕ := n / 2 ^ j % 2

/-- Bit weights of the path residual (R9 Lemma FDMT-1, `get_brady_E`): `⌊d/2^(k+1)⌋ + d_k - d 2^(L-1-k)/(2^L - 1)`. -/
def bradyW (L d k : ℕ) : ℝ :=
  ((d / 2 ^ (k + 1) : ℕ) : ℝ) + (natBit d k : ℝ) - (d : ℝ) * 2 ^ (L - 1 - k) / (2 ^ L - 1)

/-- Additive convolution of a list of measures on `ℝ` (`dirac 0` for the empty list). -/
def convN : List (Measure ℝ) → Measure ℝ
  | [] => Measure.dirac 0
  | μ :: l => Measure.conv μ (convN l)

/-- Discrete convolution of a list of pmfs on `ℕ` (the certificate's "direct convolution of nonnegative arrays"). -/
def pmfConv : List (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞
  | [] => fun T => if T = 0 then 1 else 0
  | p :: l => fun T => ∑ i ∈ Finset.range (T + 1), p i * pmfConv l (T - i)

/-- The law with mass `p q` at the level `q / Lv` (R8 Lemma S7 level variables, `Lv = 64` or `128`). -/
def levelMeasure (Lv : ℕ) (p : ℕ → ℝ≥0∞) : Measure ℝ :=
  Measure.sum (fun q : ℕ => p q • Measure.dirac ((q : ℝ) / Lv))

/-- Average of `w` over `[A - a, A + a]`: `E w(A + R)` for `R ~ U[-a, a]` (R8 Lemma S5 `ψ`, `e2`). -/
def shiftAvg (w : ℝ → ℝ) (a A : ℝ) : ℝ := (∫ x in (A - a)..(A + a), w x) / (2 * a)

/-- Smallest `|A|` over `[lo, hi]` (`0` if the interval contains `0`; the R9 audit notes, m2: not the minimum over corners). -/
def minAbs (lo hi : ℝ) : ℝ := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min |lo| |hi|

/-- Largest `|A|` over `[lo, hi]`. -/
def maxAbs (lo hi : ℝ) : ℝ := max |lo| |hi|

end GwPaper.Ct

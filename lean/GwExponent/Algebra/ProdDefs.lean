-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Detectors built as products over disjoint blocks of samples: shared definitions (part `Prod`)

Sources: `ATTACK2.md` sect. 1.1 (Prop 1.1, Cor 1.2),
`FACTORS.md` sect. 1-3 (Lemma 1.1, Thm 1.2, Lemma 2.1, Thm 2.2, Thm 3.1, Thm 3.2),
`DEGREE.md` sect. 2 (Lemma 2.1; formalised in `CutProduct`, reused here).
Definitions only, no theorems.

## Conventions

* Cube functions `(ι → Bool) → ℝ`, `mlExt`, `shift`, `gap`, `nullVar`, `IsSpread`, `eθ` are those of `Defs`;
  `DepOn`, `centre` those of `CutDefs`. `E₀ g` is written `mlExt g 0`.
* **Blocks.** A family of blocks is `B : κ → Finset ι` on a finite set `s : Finset κ` of block names,
  pairwise disjoint on `s` (`(s : Set κ).PairwiseDisjoint B`).
* **Centred in a block** (ATTACK2 (FI)). `patch B y x` takes the bits of `y` on `B` and those of `x` elsewhere.
  `CentredIn B Z`: for every `x`, `E₀` over the bits in `B` (others fixed to `x`) of `Z` is `0`, i.e.
  `E₀[Z | X_{ι \ B}] = 0`.
* **Block chi-square.** `blockChi2 y B = ∏_{i ∈ B} (1 + yᵢ²) - 1` (`= E₀ (L_B - 1)²` for the block likelihood
  ratio `L_B = blockLR y B` of `Streaming.Defs`).
* **Quasi-norms** (FACTORS sect. 0). `qMass p v = E_θ |v|^p` (real power `Real.rpow`), `qNorm p v = (qMass p v)^{1/p}`.
  For `p = 1/k` (`k ≥ 1`) one has `qNorm (1/k) v = (qMass (1/k) v)^k`.
* **L1-advantage.** `l1Adv μ q = E_θ |u_q(θ)| / σ_q` (`= 0` when `σ_q = 0`, Lean division).
* **Windows.** `zeroOut A μ` keeps the means on the letters of `A` and sets the others to `0`. For `q` depending
  only on `A`, `shift (zeroOut A μ) q = shift μ q`, so a frame bound for `zeroOut A μ` is a frame bound for the
  window (FACTORS Lemma 1.1). Centred chirp window: `winOff m mA = (m³ - mA³)/2`, `WinL m mA` = the sample
  indices `l` with `winOff ≤ l < winOff + mA³`, `winSet m mA` = their letters (both quadratures).
* **Interval covering** (proof device for the window box count). `zc s M' z i p = (z + ⌊-1/4 - z⌋ + i)/s + p/M'`
  is the left end of the `p`-th native interval of length `1/M'` covering the `i`-th preimage of a torus interval.
* **Size constant of a window factor.** `advB C0 H Dn ρ J1 = ∑_{24 ≤ j ≤ J1} e^j C0 √(2^j) √(ρ_j H^j / j!) / Dn`:
  with frame `C0 H^k/Dn` and cut ranks `R_j ≤ ρ_j (s + 1)` it bounds `l1Adv` by `advB · N' · √(s + 1)` (FACTORS (3.0)).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bits of `y` on `B`, bits of `x` elsewhere. -/
def patch (B : Finset ι) (y x : ι → Bool) : ι → Bool := fun i => if i ∈ B then y i else x i

/-- ATTACK2 (FI): `Z` is centred in the block `B` given all other bits. -/
def CentredIn (B : Finset ι) (Z : (ι → Bool) → ℝ) : Prop :=
  ∀ x : ι → Bool, mlExt (fun y => Z (patch B y x)) 0 = 0

/-- `χ²_B(y) = ∏_{i ∈ B} (1 + yᵢ²) - 1`. -/
noncomputable def blockChi2 (y : ι → ℝ) (B : Finset ι) : ℝ := ∏ i ∈ B, (1 + y i ^ 2) - 1

end Blocks

section Quasi

variable {Θ : Type*} [Fintype Θ]

/-- `E_θ |v|^p` (real power). -/
noncomputable def qMass (p : ℝ) (v : Θ → ℝ) : ℝ := eθ (fun θ => |v θ| ^ p)

/-- `‖v‖_p = (E_θ |v|^p)^{1/p}` (a quasi-norm for `p < 1`). -/
noncomputable def qNorm (p : ℝ) (v : Θ → ℝ) : ℝ := qMass p v ^ (1 / p)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- L1-advantage `γ₁(q) = E_θ |u_q| / σ_q`. -/
noncomputable def l1Adv (μ : Θ → ι → ℝ) (q : (ι → Bool) → ℝ) : ℝ :=
  eθ (fun θ => |shift μ q θ|) / Real.sqrt (nullVar q)

/-- Means on the letters of `A`, zero elsewhere. -/
noncomputable def zeroOut (A : Finset ι) (μ : Θ → ι → ℝ) (θ : Θ) (i : ι) : ℝ := if i ∈ A then μ θ i else 0

end Quasi

section Window

/-- Offset of the centred window of `mA³` samples among `m³`. -/
def winOff (m mA : ℕ) : ℕ := (m ^ 3 - mA ^ 3) / 2

/-- Sample indices of the centred window. -/
abbrev WinL (m mA : ℕ) := {l : Fin (m ^ 3) // winOff m mA ≤ (l : ℕ) ∧ (l : ℕ) < winOff m mA + mA ^ 3}

/-- Letters (both quadratures) of the centred window. -/
def winSet (m mA : ℕ) : Finset (CIdx m) :=
  univ.filter (fun i => winOff m mA ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) < winOff m mA + mA ^ 3)

/-- Left end of the `p`-th native interval covering the `i`-th preimage of `z + [0, 1/M)` under `X ↦ s X`. -/
noncomputable def zc (s M' z : ℝ) (i : Fin 2) (p : ℕ) : ℝ :=
  (z + (⌊-1 / 4 - z⌋ : ℝ) + (i : ℕ)) / s + (p : ℝ) / M'

/-- Size constant of a window factor (FACTORS (3.0)). -/
noncomputable def advB (C0 H Dn : ℝ) (ρ : ℕ → ℝ) (J1 : ℕ) : ℝ :=
  ∑ j ∈ Icc 24 J1, Real.exp j * C0 * Real.sqrt (2 ^ j) * Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ)) / Dn

end Window

end GwExponent.Algebra

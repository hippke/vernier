-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs
import GwExponent.Algebra.StrDefs
import GwExponent.Algebra.Box8Defs
import GwExponent.Algebra.CircDefs

/-!
# Part CCS: the colour-coded matched-filter product is a structured spread detector — definitions

Source: `CCSPREAD.md` (sect. 1, 2, 3, 4, 8), with the deviations listed in
the design report (random colourings by a finite Chernoff bound instead of Hoeffding/Kusmin-Landau).

The detector (part Str's `ccExpr` with all labels, weights `1`, matched forms `a_θ = μ_θ`):

  `P(y) = ∑_θ ∏_{c < D} ⟨μ_θ, y⟩_c`,  `D = 2^d`,  `⟨a, y⟩_c = ccLin a addr e c y`.

Definitions (all fully defined, no hypothesis hidden in them).
* `ovl a b = ∑ᵢ aᵢ bᵢ` (full overlap `G(θ, θ') = ovl (μ θ) (μ θ')`).
* `GEta μ addr d e η H`: the restricted-overlap inequality (G_η) of CCSPREAD sect. 2,
  `∀ θ θ', ∀ c < 2^d, |2^d ⟨μ_θ, μ_θ'⟩_c - ⟨μ_θ, μ_θ'⟩| ≤ η H`. It is used only as an explicit hypothesis
  (generic theorem) or proved (random colourings, `CCSRandExist`).
* `ccsLow D N η = (1-η)^D - N (2η)^D`, `ccsUp D N η CF = e·CF + N ((D+1)η)^D` (the constants ℓ, U of Thm A).
* `CF = 729 · Cbox8` (frame constant of `chirp_frame_uncond` at word length 8), `K0 = 3 · CF`.
* `colAddr m col e (l, q) = col(l) · 2^e + (2l + q)`: addresses for a colouring `col` of the times; the colour of a
  letter is `addr / 2^e = col l` as soon as `2l + q < 2^e`, i.e. `2 m³ ≤ 2^e` (`eSel m` is the least such `e`).
* `resCol m d l = l mod 2^d` (residue classes, the notes' choice), `ccsCirc m h col d e` (the compiled circuit).
* `etaRnd m d = √(4 · 2^d · log(4 · 2^d · m¹²) / m³)`: the η reached by some colouring (finite Chernoff bound with
  the second moment, `CCSChernoff`; it is `√D` smaller than the Hoeffding value of the notes).
* `dSel a m = clog₂ (max 16 ⌈4L/((2a-1) log L)⌉₊)`, `L = log(m³)` (the notes' choice of `D = 2^d`, Cor 4).
* `devSum c g col = ∑_l (D·[col l = c] - 1) g_l` (the deviation in (G_η) for a colouring `col`).
* `SExpr.nodes`: number of `add`/`mul` nodes (= gates of `toCirc`, `CCSSize`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] {Θ : Type*}

/-- Full overlap `⟨a, b⟩ = ∑ᵢ aᵢ bᵢ`. -/
noncomputable def ovl (a b : ι → ℝ) : ℝ := ∑ i, a i * b i

/-- (G_η): every restricted overlap is `1/D` of the full one up to `η H` (`D = 2^d`). -/
def GEta (μ : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) (η H : ℝ) : Prop :=
  ∀ θ θ' : Θ, ∀ c < 2 ^ d,
    |(2 ^ d : ℝ) * ccLin (μ θ) addr e c (μ θ') - ovl (μ θ) (μ θ')| ≤ η * H

end Generic

/-- Lower constant `ℓ = (1-η)^D - N (2η)^D` of Thm A. -/
noncomputable def ccsLow (D : ℕ) (N η : ℝ) : ℝ := (1 - η) ^ D - N * (2 * η) ^ D

/-- Upper constant `U = e·C_F + N ((D+1)η)^D` of Thm A. -/
noncomputable def ccsUp (D : ℕ) (N η CF : ℝ) : ℝ := Real.exp 1 * CF + N * (((D : ℝ) + 1) * η) ^ D

/-- Frame constant at word length 8: `C_F = 729 · Cbox8`. -/
noncomputable def CF : ℝ := 729 * (Cbox8 : ℝ)

/-- The spread constant of the headline: `K₀ = 3 · C_F`. -/
noncomputable def K0 : ℝ := 3 * CF

/-- Addresses of a colouring of the times: `addr (l, q) = col(l) · 2^e + (2l + q)`. -/
def colAddr (m : ℕ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) (e : ℕ) (j : CIdx m) : ℕ :=
  (col j.1 : ℕ) * 2 ^ e + (2 * (j.1 : ℕ) + (j.2 : ℕ))

/-- The least `e` with `2 m³ ≤ 2^e`. -/
def eSel (m : ℕ) : ℕ := Nat.clog 2 (2 * m ^ 3)

/-- Residue classes of the times modulo `2^d`. -/
def resCol (m d : ℕ) (l : Fin (m ^ 3)) : Fin (2 ^ d) :=
  ⟨(l : ℕ) % 2 ^ d, Nat.mod_lt _ (pow_pos (by norm_num) d)⟩

/-- The compiled colour-coded product for the chirp: all labels, weights `1`, matched forms. -/
noncomputable def ccsCirc (m : ℕ) (h : ℝ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) (d e : ℕ) : Circuit (CIdx m) :=
  (ccExpr (Finset.univ : Finset (Label m)).toList (fun _ => (1 : ℝ)) (chirpMean m h) (colAddr m col e) d e).toCirc

/-- The η reached by some colouring: `√(4 D log(4 D m¹²) / m³)`, `D = 2^d`. -/
noncomputable def etaRnd (m d : ℕ) : ℝ :=
  Real.sqrt (4 * (2 : ℝ) ^ d * Real.log (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12) / (m : ℝ) ^ 3)

/-- Number of colours, as in CCSPREAD Cor 4: `D = 2^d` the least power of two `≥ max(16, 4L/((2a-1) log L))`. -/
noncomputable def dSel (a : ℝ) (m : ℕ) : ℕ :=
  Nat.clog 2 (max 16 ⌈4 * Real.log ((m : ℝ) ^ 3) /
    ((2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)))⌉₊)

/-- Centred colour-class sum of a colouring: `S(col) = ∑_l (D·[col l = c] - 1) g_l`
(`= 2^d ⟨a, b⟩_c - ⟨a, b⟩` for `g_l = ∑_q a(l,q) b(l,q)` and `colAddr`, `CCSAddr`). -/
noncomputable def devSum {n D : ℕ} (c : Fin D) (g : Fin n → ℝ) (col : Fin n → Fin D) : ℝ :=
  ∑ l, ((D : ℝ) * (if col l = c then 1 else 0) - 1) * g l

/-- Number of `add`/`mul` nodes of a formula. -/
def SExpr.nodes {ι : Type*} : SExpr ι → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add e1 e2 => e1.nodes + e2.nodes + 1
  | .mul e1 e2 => e1.nodes + e2.nodes + 1

end GwExponent.Algebra

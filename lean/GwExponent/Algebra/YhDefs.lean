-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Footprint.OneSided

/-!
# Part Yh: shared definitions (balanced fourth order `(+,-,+,-)`, level-set route)

Designer Yh (r54_arch, 2026-12-23). Target: `yh_ext_balanced` (`YhMain.lean`). Source: `
EXTENSION.md` sect. C, second and third paragraphs; architect plan in the docstring of `YhMain.lean`; report
the design report.

Route (decided first, as the brief asks): the whole level-set argument runs on the DUAL side, so no pushforward density is
ever needed. For `f` supported in `{1 ≤ H ≤ 2, |s| ≤ M}` and the test function `φ = yhTest f L' = E f · |E f| · 1_{box}`:
`∫_{box} |E f|³ = ∫ E f · φ̄ = ∫ f · conj(φ̂ ∘ F) ≤ ‖f‖₂ (∫_{supp f} |φ̂ ∘ F|²)^{1/2}` and
`∫_{supp f} |φ̂ ∘ F|² ≤ 32 ∫_{-M}^{M} W(s) u_φ(s) ds`, `u_φ(s) = ∫_{1 ≤ H ≤ 2} ∫_v |φ̂(H, Hv, Hv²/2 + sH³)|² = yhProf φ s`.
The weighted restriction estimate `∫ W u_φ ≤ (1 + 15 N) ‖W‖_{L²[-M,M]} ‖φ‖_{3/2}²` is proved by level sets of `u_φ`
(each level by duality with the extension operator of the honest function `G = φ̂ ∘ yhMap · 1_{level}`).

* `yhQ = {(H, v) : 1 ≤ H ≤ 2}`; `yhSurf s (H, v) = (H, Hv, Hv²/2 + sH³)` (= `yeSurf (h ↦ s h³)`);
  `yhMap (s, (H, v)) = yhSurf s (H, v)`; `yhD = ℝ × yhQ` (coordinates `(s, H, v)`, `s` first so that slicing in `s` is
  `Measure.prod_restrict` + `integral_prod`).
* `yhExtS s g = E` along `yhSurf s` on `yhQ`; `yhExtD G = E` along `yhMap` on `yhD`.
* `yhProf φ s = ∫_{yhQ} |kerFT φ (yhSurf s q)|² dq` (`OneSided.kerFT φ y = ∫ e^{-2πi λ·y} φ(λ) dλ`).
* `yhLevel u M a j = {s ∈ [-M, M] : a 4^j ≤ u s < a 4^{j+1}}`.
* `yhTest f L = 1_{yeBox L} · E f · |E f|` (the extremal test function of the `L³` norm on the box).
* `yhRefl (y₁, y₂, y₃) = (-y₁, y₂, -y₃)` (reflection of all times), `yhDil R y = (R y₁, R² y₂, R³ y₃)` (scaling of times).
* Pieces of `f`: `yhSlab δ = {|H| ≤ δ}` (discarded), `yhShell σ r = {2^r < ±H ≤ 2^{r+1}}`, `yhPiece n f c` the restriction
  of `f` to piece `c ∈ yhIdx n = {none} ∪ {±} × [-20n, n+2)`; `yhMs n T = 3 T⁴ 2^{80 n}` (the `s` range).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The strip `1 ≤ H ≤ 2` in the `(H, v)` plane. -/
def yhQ : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ q.1 ≤ 2}

/-- The surface at fixed `s`: `(H, v) ↦ (H, H v, H v²/2 + s H³)`. -/
noncomputable def yhSurf (s : ℝ) : ℝ × ℝ → ℝ × ℝ × ℝ := yeSurf (fun h => s * h ^ 3)

/-- The coordinate map `(s, (H, v)) ↦ (H, H v, H v²/2 + s H³)`. -/
noncomputable def yhMap (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ × ℝ := yhSurf p.1 p.2

/-- The coordinate domain `{(s, (H, v)) : 1 ≤ H ≤ 2}`. -/
def yhD : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ yhQ

/-- The extension operator along the surface `yhSurf s`, on the strip `yhQ`. -/
noncomputable def yhExtS (s : ℝ) (g : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  yeExtG (volume.restrict yhQ) (yhSurf s) g lam

/-- The extension operator along `yhMap`, on the domain `yhD`. -/
noncomputable def yhExtD (G : ℝ × (ℝ × ℝ) → ℂ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  yeExtG (volume.restrict yhD) yhMap G lam

/-- The restriction profile `u_φ(s) = ∫_{yhQ} |φ̂(yhSurf s q)|² dq`. -/
noncomputable def yhProf (φ : ℝ × ℝ × ℝ → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in yhQ, ‖OneSided.kerFT φ (yhSurf s q)‖ₑ ^ 2

/-- The level set `{s ∈ [-M, M] : a 4^j ≤ u s < a 4^{j+1}}`. -/
def yhLevel (u : ℝ → ℝ≥0∞) (M : ℝ) (a : ℝ≥0∞) (j : ℕ) : Set ℝ :=
  {s | s ∈ Set.Icc (-M) M ∧ a * 4 ^ j ≤ u s ∧ u s < a * 4 ^ (j + 1)}

/-- The extremal test function `1_{yeBox L} · E f · |E f|`. -/
noncomputable def yhTest (f : (Fin 4 → ℝ) → ℂ) (L : ℝ) : ℝ × ℝ × ℝ → ℂ :=
  (yeBox L).indicator (fun lam => yeExt yeEps4 f lam * ((‖yeExt yeEps4 f lam‖ : ℝ) : ℂ))

/-- Reflection of the output under `t ↦ -t`: `(y₁, y₂, y₃) ↦ (-y₁, y₂, -y₃)`. -/
def yhRefl (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-y.1, y.2.1, -y.2.2)

/-- Scaling of the output under `t ↦ R t`: `(y₁, y₂, y₃) ↦ (R y₁, R² y₂, R³ y₃)`. -/
def yhDil (R : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (R * y.1, R ^ 2 * y.2.1, R ^ 3 * y.2.2)

/-- The slab `|H| ≤ δ` (discarded piece). -/
def yhSlab (δ : ℝ) : Set (Fin 4 → ℝ) := {x | |yeH4 x| ≤ δ}

/-- The dyadic shell `2^r < ±H ≤ 2^{r+1}` (sign `σ`). -/
def yhShell (σ : Bool) (r : ℤ) : Set (Fin 4 → ℝ) :=
  {x | (2 : ℝ) ^ r < yeSgn σ * yeH4 x ∧ yeSgn σ * yeH4 x ≤ (2 : ℝ) ^ (r + 1)}

/-- The pieces of `f`: `none` is the slab `|H| ≤ 2^{-20 n}`, `some (σ, r)` the shell `2^r < ±H ≤ 2^{r+1}`. -/
noncomputable def yhPiece (n : ℕ) (f : (Fin 4 → ℝ) → ℂ) : Option (Bool × ℤ) → (Fin 4 → ℝ) → ℂ
  | none => (yhSlab ((2 : ℝ) ^ (-(20 * (n : ℤ))))).indicator f
  | some c => (yhShell c.1 c.2).indicator f

/-- The index set `{none} ∪ {±} × [-20 n, n + 2)` of the pieces. -/
def yhIdx (n : ℕ) : Finset (Option (Bool × ℤ)) :=
  insert none ((Finset.univ ×ˢ Finset.Ico (-(20 * (n : ℤ))) ((n : ℤ) + 2)).map Function.Embedding.some)

/-- The range `M = 3 T⁴ 2^{80 n}` of the scale-free variable `s` on the kept pieces. -/
noncomputable def yhMs (n : ℕ) (T : ℝ) : ℝ := 3 * T ^ 4 * 2 ^ (80 * n)

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdMainPt
import GwPaper.CdNorm
import GwPaper.CjSupMain

/-!
# CdOutSup: `‖cdG y‖ ≤ 43/50` outside the core ball (package)

True value: `sup_{cdV > 0.6084} ‖G‖ ≈ 0.79` (attained on the core sphere, main lobe); the largest sidelobe is ≈ 0.71.
Margin 9 % near the core sphere, ≥ 15 % elsewhere.

Plan (regions in whitened radius `ρ = √cdV`; normalised `y = (a, b, c)`; symmetry `|G(a,b,c)| = |G(a,-b,c)| = |G(-a,b,-c)|`
lets one take `b, c ≥ 0`).
1. Shell `0.78 < ρ ≤ 0.928`: `cd_normSq_le` and `cdP` on `[0.6084, 0.8613]`: `cdP v ≤ max (cdP 0.6084) (cdP 0.8613)
   ≤ 0.7396 = (43/50)²` (`cdP` convex; `cdP 0.6084 = 0.6914`, `cdP 0.8613 ≈ 0.7396 - ε`: pick the endpoint `v₃` rational
   with `cdP v₃ ≤ 0.7396`). Pure `nlinarith`.
2. `ρ > 0.928`, `(b, c)` away from the origin: autocorrelation bound (no `a`-grid):
   `|G(a,b,c)|² = ∫_{-2}^{2} e^{iaτ} R(τ) dτ ≤ N(b,c) := ∫_{-2}^{2} |R(τ)| dτ`, with
   `R(τ) = ¼ ∫_{I_τ} e^{i(ψ(t+τ)-ψ(t))} dt`, `ψ = b t² + c t³`, `I_τ = [-1,1] ∩ [-1-τ, 1-τ]`; `ψ(t+τ)-ψ(t)` is quadratic
   in `t`, so `|R(τ)| = ¼ (3c|τ|)^{-1/2} |Fr(q) - Fr(p)|`, `Fr(x) = ∫_0^x e^{iv²} dv` (one universal special function;
   power series for `|x| ≤ 5`, integration-by-parts tail beyond). `√N` is within 5-30 % of the true `sup_a |G|`;
   `√N ≤ 0.86` except for `(b,c)` near the origin (`b ≲ 2, c ≲ 3.5`). Kernel certificate on `(b,c)`
   cells with Lipschitz bounds of `R` in `(τ, b, c)`.
3. `(b,c)` near the origin, `ρ > 0.928`: the `a`-line outside the ball; for `|a| ≥ 2b + 3c + μ`: van der Corput / one
   integration by parts `|G| ≤ 2/μ` (U6 S3); the remaining bounded box by cells with `G` enclosures (second-order
   Taylor model in `(a,b,c)`, `G` and its first moments `½∫ sᵏ e^{iφ}` evaluated by piecewise Taylor expansion of
   `e^{iφ}` in exact fixed-point arithmetic) — a few thousand cells.
4. Far field (large `b` or `c`): U6 Lemma S and corollaries S1-S3 (`|G| ≤ M/(2(3c)^{1/3})`, `√(2/(b-3c))`, `2/μ₀`) with
   the analytic constant `M ≤ 4.9` from Lemma S alone (four monotone pieces; not U6's cert-float 3.8322).
Suggested packages: CdOutShell, CdAutoCorr (identity + `|·|` bound), CdFresnel (Fr, enclosures), CdNcells (kernel),
CdLemmaS, CdVdC (S1-S3, M ≤ 4.9), CdGcells (checker + soundness + kernel leaves), CdOutSupAssemble.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_out_sup (y : Θ) (hy : y ∈ cdOut) : ‖cdG y‖ ≤ cdShat := by
  exact cj_sup_main y hy

end GwPaper.Cr

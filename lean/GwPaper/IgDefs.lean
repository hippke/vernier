-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwQ5.Node

/-!
# Sub-part Ig (group Ik): the proved NP lower bound raised from 145.26 to 145.40 — shared definitions

Paper, Sect. 4.1 ("… achieves `D90 = 145.26` … matching the Neyman–Pearson-optimal
likelihood-ratio test … which reaches `D90 = 145.3 ± 0.3`"), conclusions ("`145.26 ≤ D90 < 145.43` in Lean 4 for independent
cells"), Table 1 rows 1-3. Source of the idea: the design notes of part If, sect. 4 items 1-2.

## Mathematics
In GwQ1's model (`N` iid `chi4 = chi2 1` cells, planted cell `u` with law `ncx2 λ`), the max test
`{y | ∃ i, t < y i}` rejects **globally** (any cell above `t`). Its exact power at orientation `λ` is
`P_λ(max_i Y_i > t) = 1 - P(ncx2 λ ≤ t) · P(chi4 ≤ t)^(N-1) = 1 - (1 - Q(t;λ)) (1 - s)^(N-1)`,
`s = chiSf 1 t = e^{-t/2}(1 + t/2)` (`igGlob`, proved in `IgGlobal`). `GwQ5` bounds this from below only by the
signal-cell term `Q(t;λ)`, which gives `145.26`; with the factor `igKeep N t = (1-s)^(N-1) ≈ 0.990001` the same
threshold `tThr` (size `0.0099986`) reaches population power `0.9` at `D = 145.40` (float value `0.900082`;
certified lower bound `0.900066`).

Certified chain at `D = igD = 727/5`, `t = tThr`, `M = 20000` orientation nodes, Poisson truncation `J = 110`:
`popPower ≥ 1 - igKeep · (1 - (1/M) Σ_k Bnd J t λ(D, k/M))` (`IgRiemann`, left Riemann sum of a monotone minorant),
`igKeep ≤ 99001/100000` (`IgKeep`, numeric leaf `IgExpLeaf`), and
`(99001/100000) (1 - (1/M) Σ_k Bnd …) ≤ 1/10` (`IgAvg`, kernel evaluation of GwQ5's checker `nodeValG` at
`Rdepth(727/5)·5/32 = 29565000/528529` in 20 blocks of 1000 nodes, files `IgPart0..3`, data `IgData`).

All definitions here are complete; nothing is assumed.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- The new certified depth `D = 145.40 = 727/5`. -/
def igD : ℝ := 727 / 5

/-- Probability that the `N - 1` noise cells all stay at or below `t`: `(1 - e^{-t/2}(1+t/2))^(N-1)`. -/
def igKeep (N : ℕ) (t : ℝ) : ℝ := (1 - GwQ1.chiSf 1 t) ^ (N - 1)

/-- Exact global power of the max test with threshold `t` when the planted cell has law `ncx2 λ`:
`1 - (1 - Q(t;λ)) (1 - s)^(N-1)`. -/
def igGlob (N : ℕ) (t lam : ℝ) : ℝ := 1 - (1 - GwQ1.Qtail t lam) * igKeep N t

/-- Rational upper bound of `igKeep Ncells tThr` (exact value `0.9900013977`). -/
def igRUp : ℝ := 99001 / 100000

end GwPaper.Ik

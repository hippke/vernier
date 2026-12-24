-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwQ1.Noncentral
import GwPaper.ScSound
import GwPaper.ScCapForms

/-!
# Sc: kernel-checkable enclosures of the cap mass and energy (frozen interface)

Source: the S2 certificate verifier
(steps 3-4: Poisson-mixture series for `capH0`, Laguerre series for `capE`, `Iobs`, `s_tan`).

The sub-part defines (in `ScDefs.lean`) a computable checker `GwPaper.Sg.checkEdge : EdgeQ → Bool`
on integer/rational fixed-point arithmetic (run by `decide +kernel`, never `native_decide`) and proves
`checkEdge_sound`. The frozen statement below is the existence form; Sd uses `checkEdge` by name.
Analytic content: closed series for `capH0`, `capE`, `sTan` (from the definitions in `SgDefs`),
monotonicity in `λ` of each series piece (so the two endpoints `lamLo`, `lamHi` suffice), explicit
truncation remainders, and the tangent algebra (`sqrt` bounds).

Sub-part design (2026-12-23): `ScDefs.lean` (checker, real bound functions), packages `Sc*.lean`;
the two statements below are
proved here by assembly (`checkEdge_sound` in `ScSound.lean`, `sc_capH0_plain_closed` in `ScCapForms.lean`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem edge_checker_exists : ∃ chk : EdgeQ → Bool, ∀ e, chk e = true → EdgeValid e :=
  ⟨checkEdge, checkEdge_sound⟩

/-- Closed form of the plain-cap mass (`s = 0`): `1 - Q₄(t; λ) + ℓ(λ,t) · e^{-t/2}(1 + t/2)`
with `Q₄(t; λ) = GwQ1.Qtail t λ` the noncentral χ²₄ tail. -/
theorem capH0_plain {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    capH0 lam t 0 = 1 - GwQ1.Qtail t lam + ell lam t * (Real.exp (-t / 2) * (1 + t / 2)) :=
  sc_capH0_plain_closed hlam ht

end GwPaper.Sg

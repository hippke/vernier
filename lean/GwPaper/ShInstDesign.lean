-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShBlockNet
import GwPaper.ShOrdAdapted

/-!
# ShInstDesign: the instant-lazy design of a RAM program on the GW coordinates



Definitions: `instOrd = blockOrd (Fin nInst) 4 (4 · nInst) _`, `instDesign p hp` (reads, in program
order, all four coordinates of every instant the program touches, then the other instants).
Statements: `instPrefix`, `isNetDesign_inst`, `instStop_tr` (stopping time = `4 · #touched
instants`), `instDec_tr` (decision = program output), `instMixPower` (same population power).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

/-- The instant order on the GW coordinates (`C = 4 · nInst`). -/
def instOrd : LazyOrd Coord (4 * nInst) :=
  blockOrd (Fin nInst) 4 (4 * nInst) (by rw [Fintype.card_fin])

theorem instPrefix (p : Prog Coord) : OrdPrefix p instOrd :=
  bord_prefix (by norm_num) _ p

/-- **The instant-lazy design** of a measurable program. -/
def instDesign (p : Prog Coord) (hp : MeasProg p) : GwQ7.Design Coord (4 * nInst) :=
  ordDesign p hp instOrd (instPrefix p)

theorem isNetDesign_inst (p : Prog Coord) (hp : MeasProg p) : IsNetDesign (instDesign p hp) :=
  fun z k => blockDesign_net (by norm_num) _ p z k

theorem instStop_tr (p : Prog Coord) (hp : MeasProg p) (x : Coord → ℝ) :
    ordStop p instOrd ((instDesign p hp).tr x) = 4 * (instsOf (used p x)).length :=
  ordStop_tr p hp instOrd (instPrefix p) x

theorem instDec_tr (p : Prog Coord) (hp : MeasProg p) (x : Coord → ℝ) :
    ordDec p instOrd ((instDesign p hp).tr x) = out p x [] [] :=
  ordDec_tr p hp instOrd (instPrefix p) x

theorem instMixPower {Θ : Type*} [Fintype Θ] {d : ℕ} (p : Prog Coord) (hp : MeasProg p)
    (wt : Θ → ℝ) (u : Θ → Coord → Fin d → ℝ) (π : Measure (Fin d → ℝ)) :
    GWCeiling.Q11.mixPower (instDesign p hp) wt u π (ordDec p instOrd) = opPower p wt u π :=
  mixPower_ord p hp instOrd (instPrefix p) wt u π

end GwPaper.Sg

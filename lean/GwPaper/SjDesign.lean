-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjUsed
import GwPaper.SjCount
import GwPaper.ShInstDesign

/-!
# SjDesign: the lazy reduction for complex-word programs (assembly)

Level: none (the proofs below are complete; they depend only on the `sorry`s of the imported
packages). Port of `GWCeiling.Q13.Prog.lazy_reduction` + `cost_ge` to the complex-word model.

`cDesign p hp` is Sh's instant-lazy network design (`instDesign`) of the real-word translation
`cToReal p`: it reads, in the program's first-use order, both complex samples (all four real
coordinates) of every instant the complex-word program touches, then the other instants. Its
stopping rule `cStop p` stops after `4 · #touched instants` real coordinates (`2 · #instants` paper
samples), its decision `cDec p` is the program's output.

`cLazy_reduction` collects: network design (`IsNetDesign`), adapted measurable stopping rule
`≤ 4 nInst`, adapted decision, same decision as the program on every data vector, stopping time
`4 · #instants`, and the counts `3 · stop ≤ 8 · cost` (every program, i.e. paper samples
`≤ (4/3) cost`) and `3 · stop ≤ 4 · cost` (`UsesBothDetectors`, paper samples `≤ (2/3) cost`).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

/-- The instant-lazy network design of a complex-word program. -/
def cDesign (p : Prog CPos) (hp : CMeasProg p) : GwQ7.Design Coord (4 * nInst) :=
  instDesign (cToReal p) (measProg_toReal hp)

/-- Its stopping rule (number of real coordinates read). -/
def cStop (p : Prog CPos) : (Fin (4 * nInst) → ℝ) → ℕ := ordStop (cToReal p) instOrd

/-- Its decision. -/
def cDec (p : Prog CPos) : (Fin (4 * nInst) → ℝ) → ℝ := ordDec (cToReal p) instOrd

theorem isNetDesign_c (p : Prog CPos) (hp : CMeasProg p) : IsNetDesign (cDesign p hp) :=
  isNetDesign_inst _ _

theorem cStop_tr (p : Prog CPos) (hp : CMeasProg p) (x : Coord → ℝ) :
    cStop p ((cDesign p hp).tr x) = 4 * (instsOf (used p (cData x))).length := by
  unfold cStop cDesign
  rw [instStop_tr, insts_toReal]

theorem cDec_tr (p : Prog CPos) (hp : CMeasProg p) (x : Coord → ℝ) :
    cDec p ((cDesign p hp).tr x) = out p (cData x) [] [] := by
  unfold cDec cDesign
  rw [instDec_tr, out_toReal]

theorem cMixPower {Θ : Type*} [Fintype Θ] {d : ℕ} (p : Prog CPos) (hp : CMeasProg p)
    (wt : Θ → ℝ) (u : Θ → Coord → Fin d → ℝ) (π : Measure (Fin d → ℝ)) :
    GWCeiling.Q11.mixPower (cDesign p hp) wt u π (cDec p) = cOpPower p wt u π := by
  unfold cDesign cDec
  rw [instMixPower, opPower_toReal]

/-- **Lazy reduction in the complex-word RAM model.** -/
theorem cLazy_reduction (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) :
    IsNetDesign (cDesign p hp) ∧ GWCeiling.Q11.StopAdapted (cStop p) ∧
    GWCeiling.Q11.DecAdapted (cStop p) (cDec p) ∧ Measurable (cStop p) ∧
    (∀ z, cStop p z ≤ 4 * nInst) ∧
    ∀ x : Coord → ℝ, cDec p ((cDesign p hp).tr x) = out p (cData x) [] [] ∧
      cStop p ((cDesign p hp).tr x) = 4 * (instsOf (used p (cData x))).length ∧
      3 * cStop p ((cDesign p hp).tr x) ≤ 8 * cost p (cData x) ∧
      (UsesBothDetectors p → 3 * cStop p ((cDesign p hp).tr x) ≤ 4 * cost p (cData x)) := by
  refine ⟨isNetDesign_c p hp, ordStop_adapted _ instOrd (instPrefix _),
    ordDec_adapted _ instOrd (instPrefix _), measurable_ordStop (measProg_toReal hp) instOrd,
    ordStop_le _ instOrd, fun x => ⟨cDec_tr p hp x, cStop_tr p hp x, ?_, fun hb => ?_⟩⟩
  · rw [cStop_tr]; exact cinst_cost_le p hWF x
  · rw [cStop_tr]; exact cinst_cost_le_both p hWF hb x

end GwPaper.Sg

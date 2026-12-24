-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderBasic

/-!
# Part Lc: single-stage searches (fully coherent, Weave) are ladders (package `LcMembers`)

Paper Sect. 3.3: "A fully coherent search is the single stage `K = 0, N₀ = 1`, while Weave is the unpruned single
stage `K = 0, N₀ > 1`". In the formal ladder the only difference between the two is the gate (a coherent
statistic, or a semicoherent sum of segment powers; both PSD forms, `LcGate`).

Statement (`lc_single_stage`): for a ladder with `K = 0`, no cap (`cap 0 = none`) and no early-alarm tests, under the
cap rule: the run evaluates exactly the bank (`lcEval 0 x = bank 0`), raises an alarm iff some template passes, and
evaluates `#bank 0` tests.

Proof plan. `lc_eval_zero`. No declaration: if `(L.lcDeclared 0 E x).Nonempty`, `hR.2.2` gives `cap 0 = some c`,
contradicting `hcap`. `lc_alarm_iff` with `K = 0` (`j ≤ 0 ↔ j = 0`): `Ladder.lcAlarmAt 0 (bank 0) x` reduces to
`(L.lcSurv 0 (bank 0) x).Nonempty` (early alarms impossible by `hE`; `0 = 0`); `Ladder.lcSurv`,
`Finset.filter_nonempty_iff`. Count: `L.lcEvalGates x = (L.bank 0).image (fun v => lcGi 0 v false)`
(`lc_mem_evalGates`, `Fin` of `Fin 1` is `0`: `Fin.fin_one_eq_zero`/`Subsingleton.elim`; `hE` excludes the
flag `true`), `Finset.card_image_of_injective` (`lcGi 0 · false` is injective: `Prod.ext_iff`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

theorem lc_single_stage {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d 0 V)
    (hR : L.CapRule) (hcap : L.cap 0 = none) (hE : ∀ v, L.egate 0 v = none) (x : Sp d) :
    L.lcEval 0 x = L.bank 0 ∧ (L.alarm x ↔ ∃ v ∈ L.bank 0, (L.gate 0 v).Pass 0 x) ∧
      (L.lcEvalGates x).card = (L.bank 0).card := by
  classical
  have hnd : ∀ (E : Finset V) (y : Sp d), ¬ (L.lcDeclared 0 E y).Nonempty := by
    intro E y hne
    obtain ⟨c, hc, -⟩ := hR.2.2 0 (L.lcSurv 0 E y) _ hne
    rw [hcap] at hc
    exact absurd hc (by simp)
  have halarm : ∀ (E : Finset V) (y : Sp d),
      L.lcAlarmAt 0 E y ↔ (L.lcSurv 0 E y).Nonempty := by
    intro E y
    unfold Ladder.lcAlarmAt
    constructor
    · rintro (h | ⟨v, -, g, hg, -⟩ | ⟨-, h⟩)
      · exact absurd h (hnd E y)
      · rw [hE v] at hg; exact absurd hg (by simp)
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h⟩)
  have hgates : L.lcEvalGates x = (L.bank 0).image (fun v => lcGi 0 v false) := by
    ext ⟨f, v, b⟩
    have hf : (f : ℕ) = 0 := by have := f.isLt; omega
    have hf' : lcFin 0 0 = f := Fin.ext (by simp [lcFin])
    rw [Ladder.lc_mem_evalGates]
    dsimp only
    rw [hf, L.lc_eval_zero, Finset.mem_image]
    constructor
    · rintro ⟨hv, hb⟩
      cases b with
      | true =>
        have := hb rfl
        rw [hE v] at this
        exact absurd this (by simp)
      | false =>
        exact ⟨v, hv, by simp [lcGi, hf']⟩
    · rintro ⟨w, hw, hwi⟩
      simp only [lcGi, Prod.mk.injEq] at hwi
      obtain ⟨-, rfl, rfl⟩ := hwi
      exact ⟨hw, fun h => absurd h (by simp)⟩
  refine ⟨L.lc_eval_zero x, ?_, ?_⟩
  · show L.lcAlarmAt 0 (L.bank 0) x ↔ _
    rw [halarm]
    unfold Ladder.lcSurv
    rw [Finset.filter_nonempty_iff]
  · rw [hgates, Finset.card_image_of_injective _ (fun a b h => by simpa [lcGi] using h)]

end Ladder

end GwPaper.Lc

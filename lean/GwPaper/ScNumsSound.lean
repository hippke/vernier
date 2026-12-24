-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScFixExp
import GwPaper.ScValH0
import GwPaper.ScValE
import GwPaper.ScValS
import GwPaper.ScH0Bound
import GwPaper.ScEBound
import GwPaper.ScSTanBound

/-!
# Sc package `ScNumsSound`: soundness of `scEdgeNums`

`scEdgeNums e = some (H0, E, b)` with `0 ≤ lamLo`, `0 < t`, `0 ≤ s` implies `0 ≤ H0`, `0 ≤ E`, and for every
`λ ∈ [lamLo, lamHi]`: `H0 ≤ capH0 λ t s`, `capE λ t s ≤ E`, `b = true → s ≤ sTan λ t`.

Source: `ScDefs.lean` (`scEdgeNums`).

## Proof plan
`unfold scEdgeNums at h`; `split at h` on the three `scExp` results (other branches: `h : none = some _`
absurd) and `split_ifs at h` (else-branch absurd); `Option.some.inj`/`Prod.mk.inj` give
`H0 = scH0Val ...`, `E = scEVal ...`, `b = scSOk ...`. Exponential facts from `sc_exp_sound`
(`q = 2^p > 0`: `Nat.pos_pow_of_pos`/`pow_pos`): `q e^{lhn/(2lhd)} ≤ EmU`, `ExL ≤ q e^{tn/(2td)} ≤ ExU`,
`ElL ≤ q e^{lln/lld}`; rewrite `(lhn:ℝ)/(2 lhd) = (lhn/lhd)/2`, `tn/(2td) = t/2` (`sc_qN_cast`; `t > 0`).
Fix `λ ∈ Icc`: then `0 ≤ λ ≤ lamHi`, so `lamHi ≥ 0` and `(lamHi : ℝ) = lhn/lhd` (`sc_qN_cast`), likewise
`lamLo = lln/lld`. Then
* `H0 ≤ scH0Bound J K lamLo lamHi t s ≤ capH0 λ t s` (`sc_h0Val_le`, `sc_h0Bound_le`);
* `capE λ t s ≤ scEBound K lamLo lamHi t s ≤ E` (`sc_capE_le_eBound` with
  `sc_tailOk_sound` for the ratio hypothesis, `sc_eBound_le_eVal`);
* `s ≤ scSTanBound K lamLo lamHi t ≤ sTan λ t` (`sc_sOk_sound`, `sc_sTanBound_le`).
Nonnegativity: `scH0Val = n/q + s · scIobsLoQ t · q/ExU ≥ 0` (`sc_iobsLoQ_cast`, `sc_iobsLoR_nonneg`; as a
rational inequality via `Rat.cast_nonneg`), `scEVal ≥ 0` likewise.
-/

open Real

namespace GwPaper.Sg

theorem sc_edgeNums_sound {e : EdgeQ} {H0 E : ℚ} {b : Bool} (h : scEdgeNums e = some (H0, E, b))
    (hlo : 0 ≤ e.lamLo) (ht : 0 < e.t) (hs : 0 ≤ e.s) :
    0 ≤ H0 ∧ 0 ≤ E ∧ ∀ lam ∈ Set.Icc (e.lamLo : ℝ) e.lamHi,
      (H0 : ℝ) ≤ capH0 lam e.t e.s ∧ capE lam e.t e.s ≤ E ∧ (b = true → (e.s : ℝ) ≤ sTan lam e.t) := by
  unfold scEdgeNums at h
  simp only at h
  split at h
  · rename_i _ _ _ _ EmU ExL ExU ElL _ h1 h2 h3
    split_ifs at h with hc
    obtain ⟨hEmU0, hExL0, hElL0, hTail⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hq : 0 < Nat.pow 2 (scPrec e.lamHi) := by rw [Nat.pow_eq]; positivity
    have hqR : (0 : ℝ) < (Nat.pow 2 (scPrec e.lamHi) : ℕ) := by exact_mod_cast hq
    have htd : 0 < e.t.den := e.t.den_pos
    have hlld : 0 < e.lamLo.den := e.lamLo.den_pos
    have hlhd : 0 < e.lamHi.den := e.lamHi.den_pos
    have htdR : (0 : ℝ) < (e.t.den : ℝ) := by exact_mod_cast htd
    have hlldR : (0 : ℝ) < (e.lamLo.den : ℝ) := by exact_mod_cast hlld
    have hlhdR : (0 : ℝ) < (e.lamHi.den : ℝ) := by exact_mod_cast hlhd
    have ht' : (e.t : ℝ) = (scQN e.t : ℝ) / e.t.den := (sc_qN_cast ht.le).symm
    have htposR : (0 : ℝ) < (e.t : ℝ) := by exact_mod_cast ht
    have hsR : (0 : ℝ) ≤ (e.s : ℝ) := by exact_mod_cast hs
    have hloR : (0 : ℝ) ≤ (e.lamLo : ℝ) := by exact_mod_cast hlo
    have hLo : (e.lamLo : ℝ) = (scQN e.lamLo : ℝ) / e.lamLo.den := (sc_qN_cast hlo).symm
    -- exponential facts
    have hex := (sc_exp_sound hq h1)
    have hex2 := (sc_exp_sound hq h2)
    have hex3 := (sc_exp_sound hq h3)
    have hx2 : ((scQN e.t : ℝ) / ((2 * e.t.den : ℕ) : ℝ)) = (e.t : ℝ) / 2 := by
      rw [ht']; push_cast; field_simp
    rw [hx2] at hex2
    rw [← hLo] at hex3
    have hExUpos : 0 < ExU := by
      have h0 : (0 : ℝ) < (Nat.pow 2 (scPrec e.lamHi) : ℕ) * Real.exp ((e.t : ℝ) / 2) := by positivity
      have : (0 : ℝ) < ExU := lt_of_lt_of_le h0 hex2.2
      exact_mod_cast this
    have hExUR : (0 : ℝ) < ExU := by exact_mod_cast hExUpos
    have hExLR : (0 : ℝ) < ExL := by exact_mod_cast hExL0
    have hElLR : (0 : ℝ) < ElL := by exact_mod_cast hElL0
    have hEmUR : (0 : ℝ) < EmU := by exact_mod_cast hEmU0
    have hIlo : (0 : ℚ) ≤ scIobsLoQ e.t := by
      have : (0 : ℝ) ≤ ((scIobsLoQ e.t : ℚ) : ℝ) := by
        rw [sc_iobsLoQ_cast]; exact sc_iobsLoR_nonneg htposR
      exact_mod_cast this
    have hIhi : (0 : ℚ) ≤ scIobsHiQ e.t := by
      have : (0 : ℝ) ≤ ((scIobsHiQ e.t : ℚ) : ℝ) := by
        rw [sc_iobsHiQ_cast]; exact sc_iobsHiR_nonneg htposR
      exact_mod_cast this
    refine ⟨?_, ?_, ?_⟩
    · unfold scH0Val
      simp only
      have h1' : (0 : ℚ) ≤ ((scPois (Nat.pow 2 (scPrec e.lamHi)) (scQN e.lamHi) (2 * e.lamHi.den) (scQN e.t)
          (2 * e.t.den) ExL ExU (scJ e.lamHi) * Nat.pow 2 (scPrec e.lamHi) / EmU +
          (scSer (Nat.pow 2 (scPrec e.lamHi)) (scQN e.lamLo * scQN e.t) (4 * e.lamLo.den * e.t.den) 1
            (scK e.lamHi e.t) * Nat.pow 2 (scPrec e.lamHi) / EmU) *
            (Nat.pow 2 (scPrec e.lamHi) * Nat.pow 2 (scPrec e.lamHi) * (2 * e.t.den + scQN e.t) /
              (2 * e.t.den * ExU)) / Nat.pow 2 (scPrec e.lamHi) : ℕ) : ℚ) / (Nat.pow 2 (scPrec e.lamHi) : ℕ) := by
        positivity
      have h2' : (0 : ℚ) ≤ e.s * scIobsLoQ e.t * (((Nat.pow 2 (scPrec e.lamHi) : ℕ) : ℚ) / ExU) := by
        positivity
      exact add_nonneg h1' h2'
    · unfold scEVal
      simp only
      positivity
    · intro lam hlam
      have hlam0 : (0 : ℝ) ≤ lam := hloR.trans hlam.1
      have hhi : (0 : ℝ) ≤ (e.lamHi : ℝ) := hlam0.trans hlam.2
      have hhiQ : (0 : ℚ) ≤ e.lamHi := by exact_mod_cast hhi
      have hHi : (e.lamHi : ℝ) = (scQN e.lamHi : ℝ) / e.lamHi.den := (sc_qN_cast hhiQ).symm
      have hx1 : ((scQN e.lamHi : ℝ) / ((2 * e.lamHi.den : ℕ) : ℝ)) = (e.lamHi : ℝ) / 2 := by
        rw [hHi]; push_cast; field_simp
      rw [hx1] at hex
      have hEmU : (Nat.pow 2 (scPrec e.lamHi) : ℝ) * Real.exp ((scQN e.lamHi : ℝ) / e.lamHi.den / 2) ≤ EmU := by
        rw [← hHi]; exact hex.2
      have hr : scEnRatio (scK e.lamHi e.t) ((e.lamHi : ℝ) / 2) ((e.t : ℝ) / 2) ≤ 1 / 2 := by
        have := sc_tailOk_sound (an := scQN e.lamHi) (ad := 2 * e.lamHi.den) (xn := scQN e.t)
          (xd := 2 * e.t.den) (by omega) (by omega) hTail
        rw [hx1, hx2] at this
        exact this
      refine ⟨?_, ?_, ?_⟩
      · have hb := sc_h0Val_le (q := Nat.pow 2 (scPrec e.lamHi)) (J := scJ e.lamHi) (K := scK e.lamHi e.t)
          (lln := scQN e.lamLo) (lld := e.lamLo.den) (lhn := scQN e.lamHi) (lhd := e.lamHi.den)
          (tn := scQN e.t) (td := e.t.den) (EmU := EmU) (ExL := ExL) (ExU := ExU) (s := e.s) (t := e.t)
          hq hlld hlhd htd hEmU0 hExUpos hEmU hex2.1 hex2.2 ht' ht hs
        rw [← hLo, ← hHi] at hb
        exact hb.trans (sc_h0Bound_le hloR hlam htposR hsR)
      · have hb := sc_eBound_le_eVal (q := Nat.pow 2 (scPrec e.lamHi)) (K := scK e.lamHi e.t)
          (lhn := scQN e.lamHi) (lhd := e.lamHi.den) (tn := scQN e.t) (td := e.t.den)
          (ElL := ElL) (ExL := ExL) (ExU := ExU) (s := e.s) (t := e.t) (lamLo := (e.lamLo : ℝ))
          hq hlhd htd hElL0 hExL0 hex3.1 hex2.1 hex2.2 ht' ht
        rw [← hHi] at hb
        exact (sc_capE_le_eBound hloR hlam htposR hr).trans hb
      · intro hb
        have hb' := sc_sOk_sound (q := Nat.pow 2 (scPrec e.lamHi)) (K := scK e.lamHi e.t)
          (lln := scQN e.lamLo) (lld := e.lamLo.den) (tn := scQN e.t) (td := e.t.den) (EmU := EmU)
          (s := e.s) (t := e.t) (lamLo := e.lamLo) (lamHi := (e.lamHi : ℝ))
          hq hlld htd hEmU0 hex.2 hLo hlo ht' ht hb
        exact hb'.trans (sc_sTanBound_le hloR hlam htposR.le)
  · simp at h

end GwPaper.Sg

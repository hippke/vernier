-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScNumsSound
import GwPaper.SpFixPois
import GwPaper.SpFixInst
import GwPaper.SpMassMono
import GwPaper.SpEnBound
import GwPaper.SpSqBound

/-!
# SpNumsSound

Soundness of `spProfNums`.
Plan: copy of `ScNumsSound.sc_edgeNums_sound`: `sc_exp_sound` for the three exponentials, `sc_qN_cast` for the
rational parameters, `sp_pois_le` + `sp_mass_ge` (mass: `(q + A)/EmU ≤ e^{-μhi}(1 + Σ…) = spMassBound J λhi t`,
reindex `k = j + 1`, `poisW`), `sp_en_sound`/`sp_sq_sound` + `sc_le_powFacHi` + `sp_enIdeal_le`/`sp_sqIdeal_le`
(`q/ElL ≥ e^{-λlo}`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private lemma spns_tail {q S c xu : ℕ} {Sg c' x' : ℝ} (hq : 0 < q) (hS : (q : ℝ) * Sg ≤ S)
    (hc : (q : ℝ) * c' ≤ c) (hx : (q : ℝ) * x' ≤ xu) (hc0 : 0 ≤ c') (hx0 : 0 ≤ x') :
    (q : ℝ) * (Sg + 2 * (c' * x')) ≤ ((S + 2 * (c * xu / q + 1) : ℕ) : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Nat.div_add_mod (c * xu) q
  have h2 := Nat.mod_lt (c * xu) hq
  have h1' : ((q : ℝ)) * ((c * xu / q : ℕ) : ℝ) + ((c * xu % q : ℕ) : ℝ) = (c : ℝ) * xu := by
    exact_mod_cast h1
  have h2' : ((c * xu % q : ℕ) : ℝ) < q := by exact_mod_cast h2
  have h3 : (q : ℝ) * (c' * x') * q ≤ (c : ℝ) * xu := by
    have : (q : ℝ) * c' * ((q : ℝ) * x') ≤ (c : ℝ) * xu :=
      mul_le_mul hc hx (by positivity) (le_trans (by positivity) hc)
    nlinarith
  have h4 : (q : ℝ) * (c' * x') ≤ ((c * xu / q : ℕ) : ℝ) + 1 := by
    by_contra hh
    push Not at hh
    have : ((q : ℝ)) * (((c * xu / q : ℕ) : ℝ) + 1) < (q : ℝ) * (c' * x') * q := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (c * xu % q)]
  push_cast
  nlinarith

private lemma spns_tail1 {q S c xu : ℕ} {Sg c' x' : ℝ} (hq : 0 < q) (hS : (q : ℝ) * Sg ≤ S)
    (hc : (q : ℝ) * c' ≤ c) (hx : (q : ℝ) * x' ≤ xu) (hc0 : 0 ≤ c') (hx0 : 0 ≤ x') :
    (q : ℝ) * (1 + Sg + 2 * (c' * x')) ≤ ((q + S + 2 * (c * xu / q + 1) : ℕ) : ℝ) := by
  have := spns_tail hq hS hc hx hc0 hx0
  push_cast at this ⊢
  linarith

private lemma spns_fin {q Num ElL : ℕ} {lamLo stuff : ℝ} (hE : Real.exp (-lamLo) ≤ (q : ℝ) / ElL)
    (hElL : (0 : ℝ) < ElL) (h0 : 0 ≤ stuff) (h : (q : ℝ) * stuff ≤ (Num : ℝ)) :
    Real.exp (-lamLo) * stuff ≤ (Num : ℝ) / ElL := by
  calc Real.exp (-lamLo) * stuff ≤ (q : ℝ) / ElL * stuff := mul_le_mul_of_nonneg_right hE h0
    _ = (q * stuff) / ElL := by ring
    _ ≤ Num / ElL := div_le_div_of_nonneg_right h hElL.le

theorem sp_profNums_sound {lamLo lamHi t m sq e : ℚ} (h : spProfNums lamLo lamHi t = some (m, sq, e))
    (hlo : 0 ≤ lamLo) (ht : 0 < t) :
    ∀ lam ∈ Icc (lamLo : ℝ) lamHi, (m : ℝ) ≤ spMassIdeal lam t ∧ spSqIdeal lam t ≤ sq ∧ spEnIdeal lam t ≤ e := by
  unfold spProfNums at h
  simp only at h
  split at h
  · rename_i _ _ _ _ EmU ExL ExU ElL _ h1 h2 h3
    split_ifs at h with hc
    obtain ⟨hEmU0, hExL0, hElL0, hTE, hTQ⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hq : 0 < Nat.pow 2 (scPrec lamHi) := by rw [Nat.pow_eq]; positivity
    have hqR : (0 : ℝ) < (Nat.pow 2 (scPrec lamHi) : ℕ) := by exact_mod_cast hq
    have htd : 0 < t.den := t.den_pos
    have hlld : 0 < lamLo.den := lamLo.den_pos
    have hlhd : 0 < lamHi.den := lamHi.den_pos
    have ht' : (t : ℝ) = (scQN t : ℝ) / t.den := (sc_qN_cast ht.le).symm
    have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hloR : (0 : ℝ) ≤ (lamLo : ℝ) := by exact_mod_cast hlo
    have hLo : (lamLo : ℝ) = (scQN lamLo : ℝ) / lamLo.den := (sc_qN_cast hlo).symm
    have hex := (sc_exp_sound hq h1)
    have hex2 := (sc_exp_sound hq h2)
    have hex3 := (sc_exp_sound hq h3)
    have hx2 : ((scQN t : ℝ) / ((2 * t.den : ℕ) : ℝ)) = (t : ℝ) / 2 := by
      rw [ht']; push_cast; field_simp
    rw [hx2] at hex2
    rw [← hLo] at hex3
    have hExUpos : 0 < ExU := by
      have h0 : (0 : ℝ) < (Nat.pow 2 (scPrec lamHi) : ℕ) * Real.exp ((t : ℝ) / 2) := by positivity
      have : (0 : ℝ) < ExU := lt_of_lt_of_le h0 hex2.2
      exact_mod_cast this
    have hElLR : (0 : ℝ) < ElL := by exact_mod_cast hElL0
    have hEmUR : (0 : ℝ) < EmU := by exact_mod_cast hEmU0
    intro lam hlam
    have hlam0 : (0 : ℝ) ≤ lam := hloR.trans hlam.1
    have hhi : (0 : ℝ) ≤ (lamHi : ℝ) := hlam0.trans hlam.2
    have hhiQ : (0 : ℚ) ≤ lamHi := by exact_mod_cast hhi
    have hHi : (lamHi : ℝ) = (scQN lamHi : ℝ) / lamHi.den := (sc_qN_cast hhiQ).symm
    have hx1 : ((scQN lamHi : ℝ) / ((2 * lamHi.den : ℕ) : ℝ)) = (lamHi : ℝ) / 2 := by
      rw [hHi]; push_cast; field_simp
    rw [hx1] at hex
    have hxx : ((scQN t : ℝ) / ((2 * t.den : ℕ) : ℝ)) = (t : ℝ) / 2 := hx2
    have hElE : Real.exp (-(lamLo : ℝ)) ≤ ((Nat.pow 2 (scPrec lamHi) : ℕ) : ℝ) / ElL := by
      rw [le_div_iff₀ hElLR]
      have h5 := hex3.1
      have : Real.exp (-(lamLo : ℝ)) * Real.exp (lamLo : ℝ) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (lamLo : ℝ), Real.exp_pos (-(lamLo : ℝ))]
    have hEmUb : (Nat.pow 2 (scPrec lamHi) : ℝ) * Real.exp ((lamHi : ℝ) / 2) ≤ EmU := hex.2
    have hrE := sp_tailOkE_sound (an := scQN lamHi) (ad := 2 * lamHi.den) (xn := scQN t)
      (xd := 2 * t.den) (by omega) (by omega) hTE
    have hrQ := sp_tailOkQ_sound (an := scQN lamHi) (ad := 2 * lamHi.den) (xn := scQN t)
      (xd := 2 * t.den) (by omega) (by omega) hTQ
    rw [hx1, hx2] at hrE hrQ
    refine ⟨?_, ?_, ?_⟩
    · -- mass
      have hP := sp_pois_le (q := Nat.pow 2 (scPrec lamHi)) (an := scQN lamHi) (ad := 2 * lamHi.den)
        (xn := scQN t) (xd := 2 * t.den) (EL := ExL) (EU := ExU) (J := scJ lamHi) (t := (t : ℝ))
        hq (by omega) (by omega) hExUpos htposR.le hx2 hex2.1 hex2.2
      rw [hx1] at hP
      have hmb := sp_mass_ge (J := scJ lamHi) hlam0 hlam.2 htposR
      refine le_trans ?_ hmb
      unfold spMassBound
      rw [Finset.sum_range_succ']
      have hterm : ∀ k : ℕ, poisW ((lamHi : ℝ) / 2) (k + 1) * spG (k + 1) (t : ℝ) =
          Real.exp (-((lamHi : ℝ) / 2)) *
            (((lamHi : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) * (1 - chiSf k (t : ℝ))) := by
        intro k; unfold poisW spG; ring
      simp only [hterm, ← Finset.mul_sum]
      have h0 : poisW ((lamHi : ℝ) / 2) 0 * spG 0 (t : ℝ) = Real.exp (-((lamHi : ℝ) / 2)) := by
        simp [poisW, spG]
      rw [h0]
      push_cast
      rw [div_le_iff₀ hEmUR]
      set Sm := ∑ j ∈ range (scJ lamHi), ((lamHi : ℝ) / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) * (1 - chiSf j (t : ℝ))
      have hE : Real.exp (-((lamHi : ℝ) / 2)) * Real.exp ((lamHi : ℝ) / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hSm : 0 ≤ Sm := by
        apply Finset.sum_nonneg; intro j _
        have := chiSf_le_one j htposR.le
        have : 0 ≤ 1 - chiSf j (t : ℝ) := by linarith
        positivity
      have hqq : ((Nat.pow 2 (scPrec lamHi) : ℕ) : ℝ) = (Nat.pow 2 (scPrec lamHi) : ℝ) := rfl
      have hA : (spPois (Nat.pow 2 (scPrec lamHi)) (scQN lamHi) (2 * lamHi.den) (scQN t) (2 * t.den) ExL ExU
          (scJ lamHi) : ℝ) ≤ (Nat.pow 2 (scPrec lamHi) : ℝ) * Sm := hP
      have hEp := Real.exp_pos (-((lamHi : ℝ) / 2))
      have hEp' := Real.exp_pos ((lamHi : ℝ) / 2)
      calc ((Nat.pow 2 (scPrec lamHi) : ℝ) + (spPois (Nat.pow 2 (scPrec lamHi)) (scQN lamHi) (2 * lamHi.den)
            (scQN t) (2 * t.den) ExL ExU (scJ lamHi) : ℝ))
          ≤ (Nat.pow 2 (scPrec lamHi) : ℝ) * (1 + Sm) := by nlinarith
        _ = (Real.exp (-((lamHi : ℝ) / 2)) * (Real.exp ((lamHi : ℝ) / 2) * (Nat.pow 2 (scPrec lamHi) : ℝ))) * (1 + Sm) := by
            rw [← mul_assoc, hE]; ring
        _ ≤ (Real.exp (-((lamHi : ℝ) / 2)) * (Real.exp ((lamHi : ℝ) / 2) * (Nat.pow 2 (scPrec lamHi) : ℝ))) * (1 + Sm) := le_rfl
        _ ≤ _ := by
            have : Real.exp ((lamHi : ℝ) / 2) * (Nat.pow 2 (scPrec lamHi) : ℝ) ≤ EmU := by linarith
            have h6 : Real.exp (-((lamHi : ℝ) / 2)) * (Real.exp ((lamHi : ℝ) / 2) * (Nat.pow 2 (scPrec lamHi) : ℝ)) ≤ Real.exp (-((lamHi : ℝ) / 2)) * EmU :=
              mul_le_mul_of_nonneg_left this hEp.le
            have h7 : 0 ≤ 1 + Sm := by linarith
            calc _ ≤ (Real.exp (-((lamHi : ℝ) / 2)) * EmU) * (1 + Sm) := mul_le_mul_of_nonneg_right h6 h7
              _ = _ := by ring
    · -- second moment
      have hs := sp_sq_sound (q := Nat.pow 2 (scPrec lamHi)) (an := scQN lamHi) (ad := 2 * lamHi.den)
        (xn := scQN t) (xd := 2 * t.den) (EL := ExL) (EU := ExU) (K := scK lamHi t) (t := (t : ℝ))
        hq (by omega) (by omega) hExL0 htposR.le hx2 hex2.1 hex2.2
      rw [hx1] at hs
      have hxu := sc_le_powFacHi (Nat.pow 2 (scPrec lamHi)) (scQN t) (2 * t.den) (scK lamHi t + 1) (by omega)
      rw [hx2] at hxu
      refine le_trans (sp_sqIdeal_le hloR hlam htposR (scK lamHi t) hrQ) ?_
      unfold spSqBound
      have hS0 : 0 ≤ ∑ j ∈ range (scK lamHi t), spA (j + 1) * ((lamHi : ℝ) / 2) ^ (j + 1) * (1 - chiSf j (t : ℝ)) := by
        apply Finset.sum_nonneg; intro j _
        have := chiSf_le_one j htposR.le
        have : 0 ≤ 1 - chiSf j (t : ℝ) := by linarith
        unfold spA; positivity
      have hcc : 0 ≤ spA (scK lamHi t + 1) * ((lamHi : ℝ) / 2) ^ (scK lamHi t + 1) := by unfold spA; positivity
      have hxx0 : 0 ≤ ((t : ℝ) / 2) ^ (scK lamHi t + 1) / ((scK lamHi t + 1).factorial : ℝ) := by positivity
      have key2 := spns_tail1 (q := Nat.pow 2 (scPrec lamHi)) hq (Sg := ∑ j ∈ range (scK lamHi t), spA (j + 1) * ((lamHi : ℝ) / 2) ^ (j + 1) * (1 - chiSf j (t : ℝ)))
        hs.1 hs.2 hxu hcc hxx0
      have := spns_fin (q := Nat.pow 2 (scPrec lamHi)) hElE hElLR (by positivity) key2
      push_cast at this ⊢
      exact this
    · -- energy
      have hs := sp_en_sound (q := Nat.pow 2 (scPrec lamHi)) (an := scQN lamHi) (ad := 2 * lamHi.den)
        (xn := scQN t) (xd := 2 * t.den) (EL := ExL) (EU := ExU) (K := scK lamHi t) (t := (t : ℝ))
        hq (by omega) (by omega) hExL0 htposR.le hx2 hex2.1 hex2.2
      rw [hx1] at hs
      have hxu := sc_le_powFacHi (Nat.pow 2 (scPrec lamHi)) (scQN t) (2 * t.den) (scK lamHi t + 2) (by omega)
      rw [hx2] at hxu
      refine le_trans (sp_enIdeal_le hloR hlam htposR (scK lamHi t) hrE) ?_
      unfold spEnBound
      have hS0 : 0 ≤ ∑ k ∈ range (scK lamHi t), spCE2 k * ((lamHi : ℝ) / 2) ^ (k + 2) * (1 - chiSf (k + 1) (t : ℝ)) := by
        apply Finset.sum_nonneg; intro j _
        have := chiSf_le_one (j + 1) htposR.le
        have : 0 ≤ 1 - chiSf (j + 1) (t : ℝ) := by linarith
        unfold spCE2; positivity
      have hcc : 0 ≤ spCE2 (scK lamHi t) * ((lamHi : ℝ) / 2) ^ (scK lamHi t + 2) := by unfold spCE2; positivity
      have hxx0 : 0 ≤ ((t : ℝ) / 2) ^ (scK lamHi t + 2) / ((scK lamHi t + 2).factorial : ℝ) := by positivity
      have key := spns_tail (q := Nat.pow 2 (scPrec lamHi)) hq (Sg := ∑ k ∈ range (scK lamHi t), spCE2 k * ((lamHi : ℝ) / 2) ^ (k + 2) * (1 - chiSf (k + 1) (t : ℝ)))
        hs.1 hs.2 hxu hcc hxx0
      have := spns_fin (q := Nat.pow 2 (scPrec lamHi)) hElE hElLR (by positivity) key
      push_cast at this ⊢
      exact this
  · simp at h

end GwPaper.Sp

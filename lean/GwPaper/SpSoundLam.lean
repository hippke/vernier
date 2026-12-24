-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SdSumLemmas

/-!
# SpSoundLam

Physical λ clauses from the integer checks.
Plan: as `SdSoundLam`: unfold `lamRGW`, `aR2`, `epsInst`, cast, `field_simp; ring` (`i ≤ M` for `(M - i : ℕ)` casts);
range clauses by `div_le_div_iff` from `spCheckEdgeLocal_spec`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_lamRGW_eq (mb Dn Dd M i : ℕ) (hDn : 0 < Dn) (hDd : 0 < Dd) (hM : 0 < M) :
    lamRGW mb ((Dn : ℝ) / Dd) ((i : ℝ) / M) =
      3 * (spRpoly M i mb : ℝ) * ((Dd : ℝ) ^ 2) / (118400 * (M : ℝ) ^ 4 * (Dn : ℝ) ^ 2) := by
  have hDn' : (Dn : ℝ) ≠ 0 := by exact_mod_cast hDn.ne'
  have hDd' : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold lamRGW Sg.epsInst aR2 spRpoly
  push_cast
  field_simp
  ring

theorem sp_lamLGW_eq (mb Dn Dd M i : ℕ) (hDn : 0 < Dn) (hDd : 0 < Dd) (hM : 0 < M) (hi : i ≤ M) :
    lamLGW mb ((Dn : ℝ) / Dd) ((i : ℝ) / M) =
      3 * (spLpoly M i mb : ℝ) * ((Dd : ℝ) ^ 2) / (118400 * (M : ℝ) ^ 4 * (Dn : ℝ) ^ 2) := by
  have hDn' : (Dn : ℝ) ≠ 0 := by exact_mod_cast hDn.ne'
  have hDd' : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold lamLGW Sg.epsInst aL2 spLpoly
  push_cast [Nat.cast_sub hi]
  field_simp
  ring

/-- The local checks of `spCheckEdgeLocal` as natural-number facts (`i < M` and the four λ clauses). -/
private lemma sp_local_clauses {c : SpCert} {i : ℕ} {r : SpEdge} (h : spCheckEdgeLocal c i r = true) :
    i < c.M ∧
    r.lamRLoN * (118400 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) ≤
      2 ^ 32 * 3 * (c.Dd * c.Dd) * spRpoly c.M i r.mbB ∧
    2 ^ 32 * 3 * (c.Dd * c.Dd) * spRpoly c.M (i + 1) r.mbB ≤
      r.lamRHiN * (118400 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) ∧
    r.lamLLoN * (118400 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) ≤
      2 ^ 32 * 3 * (c.Dd * c.Dd) * spLpoly c.M (i + 1) r.mbB ∧
    2 ^ 32 * 3 * (c.Dd * c.Dd) * spLpoly c.M i r.mbB ≤
      r.lamLHiN * (118400 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) := by
  unfold spCheckEdgeLocal at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, and_assoc] at h
  obtain ⟨_, _, _, _, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h5, h6, h7, h8, h9⟩

theorem sp_lam_range {c : SpCert} {i : ℕ} {r : SpEdge} (hDn : 0 < c.Dn) (hDd : 0 < c.Dd) (hM : 0 < c.M)
    (h : spCheckEdgeLocal c i r = true) :
    ((r.toEdgePhysQ.lamRLo : ℚ) : ℝ) ≤ lamRGW r.mbB ((c.Dn : ℝ) / c.Dd) ((i : ℝ) / c.M) ∧
      lamRGW r.mbB ((c.Dn : ℝ) / c.Dd) (((i : ℝ) + 1) / c.M) ≤ ((r.toEdgePhysQ.lamRHi : ℚ) : ℝ) ∧
      ((r.toEdgePhysQ.lamLLo : ℚ) : ℝ) ≤ lamLGW r.mbB ((c.Dn : ℝ) / c.Dd) (((i : ℝ) + 1) / c.M) ∧
      lamLGW r.mbB ((c.Dn : ℝ) / c.Dd) ((i : ℝ) / c.M) ≤ ((r.toEdgePhysQ.lamLHi : ℚ) : ℝ) := by
  obtain ⟨hiM, h6, h7, h8, h9⟩ := sp_local_clauses h
  have hM0 : (0 : ℝ) < (c.M : ℝ) := by exact_mod_cast hM
  have hDn0 : (0 : ℝ) < (c.Dn : ℝ) := by exact_mod_cast hDn
  have hDd0 : (0 : ℝ) < (c.Dd : ℝ) := by exact_mod_cast hDd
  have h6' : (r.lamRLoN : ℝ) * (118400 * ((c.M : ℝ) * c.M * c.M * c.M) * ((c.Dn : ℝ) * c.Dn)) ≤
      2 ^ 32 * 3 * ((c.Dd : ℝ) * c.Dd) * (spRpoly c.M i r.mbB : ℝ) := by
    exact_mod_cast h6
  have h7' : 2 ^ 32 * 3 * ((c.Dd : ℝ) * c.Dd) * (spRpoly c.M (i + 1) r.mbB : ℝ) ≤
      (r.lamRHiN : ℝ) * (118400 * ((c.M : ℝ) * c.M * c.M * c.M) * ((c.Dn : ℝ) * c.Dn)) := by
    exact_mod_cast h7
  have h8' : (r.lamLLoN : ℝ) * (118400 * ((c.M : ℝ) * c.M * c.M * c.M) * ((c.Dn : ℝ) * c.Dn)) ≤
      2 ^ 32 * 3 * ((c.Dd : ℝ) * c.Dd) * (spLpoly c.M (i + 1) r.mbB : ℝ) := by
    exact_mod_cast h8
  have h9' : 2 ^ 32 * 3 * ((c.Dd : ℝ) * c.Dd) * (spLpoly c.M i r.mbB : ℝ) ≤
      (r.lamLHiN : ℝ) * (118400 * ((c.M : ℝ) * c.M * c.M * c.M) * ((c.Dn : ℝ) * c.Dn)) := by
    exact_mod_cast h9
  have hRi := sp_lamRGW_eq r.mbB c.Dn c.Dd c.M i hDn hDd hM
  have hRi1 := sp_lamRGW_eq r.mbB c.Dn c.Dd c.M (i + 1) hDn hDd hM
  push_cast at hRi1
  have hLi := sp_lamLGW_eq r.mbB c.Dn c.Dd c.M i hDn hDd hM hiM.le
  have hLi1 := sp_lamLGW_eq r.mbB c.Dn c.Dd c.M (i + 1) hDn hDd hM (Nat.succ_le_of_lt hiM)
  push_cast at hLi1
  simp only [SpEdge.toEdgePhysQ]
  rw [sd_mkRat_cast _ _ (by positivity), sd_mkRat_cast _ _ (by positivity),
    sd_mkRat_cast _ _ (by positivity), sd_mkRat_cast _ _ (by positivity)]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRi, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h6']
  · rw [hRi1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h7']
  · rw [hLi1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h8']
  · rw [hLi, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h9']

end GwPaper.Sp

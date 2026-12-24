-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgNumTau

/-!
# CgFacePart: every point of the box is `faceEmb J v` with `v ∈ faceU J` for some face `J`

Design notes step 1 ("`θ_z ∈ faceRelint J` for exactly one face J"); only existence is needed for the inequality.

## Proof plan
Given `θ ∈ Kbox`, put `J i := if θ i = loC i θ then 0 else if θ i = hiC i θ then 2 else 1` and `v i := θ i.1`.
* `loC i θ < hiC i θ` for every `i`: `20 < 1500`; `-(θ 0/τ) < 0` and `0 < 5 θ 0/τ²` since `θ 0 ≥ 20 > 0` (`cg_tauSD_pos`).
  Hence the three cases are exclusive and `J i = 1 ↔ loC i θ < θ i < hiC i θ` (using `θ ∈ Kbox`).
* `faceEmb J v = θ`: `funext c; fin_cases c`; unfold `faceEmb`; in each coordinate `split_ifs` / `simp [J, v]`: a free
  coordinate gives `θ c` (`dif_pos`); an active one gives the active bound, which equals `θ c` by the case hypothesis
  (coordinate 0 first, since the bounds of 1, 2 are evaluated at `c0 = θ 0`).
* `faceEmb J v ∈ faceRelint J`: rewrite with the previous identity and check the three clauses from the definition of `J`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The face of a box point: per coordinate `0` (lower bound active), `2` (upper bound active), `1` (free). -/
def cgfaceOf (θ : Θ) : Face := fun i => if θ i = loC i θ then 0 else if θ i = hiC i θ then 2 else 1

private theorem cgface_relint_of_mem {θ : Θ} (hθ : θ ∈ Kbox) : θ ∈ faceRelint (cgfaceOf θ) := by
  have hK : ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ := hθ
  simp only [faceRelint, Set.mem_setOf_eq, cgfaceOf]
  intro i
  obtain ⟨h1, h2⟩ := hK i
  by_cases ha : θ i = loC i θ
  · rw [if_pos ha]
    exact ⟨fun _ => ha, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · by_cases hb : θ i = hiC i θ
    · rw [if_neg ha, if_pos hb]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hb⟩
    · rw [if_neg ha, if_neg hb]
      exact ⟨fun h => absurd h (by decide),
        fun _ => ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb⟩,
        fun h => absurd h (by decide)⟩

private theorem cgface_faceEmb_eq {J : Face} {θ : Θ} (hθ : θ ∈ faceRelint J) :
    faceEmb J (fun i : FreeIdx J => θ i.1) = θ := by
  have hR : ∀ i, (J i = 0 → θ i = loC i θ) ∧ (J i = 1 → loC i θ < θ i ∧ θ i < hiC i θ) ∧
      (J i = 2 → θ i = hiC i θ) := hθ
  have hc : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have key0 : faceEmb J (fun i : FreeIdx J => θ i.1) 0 =
      (if _h : J 0 = 1 then θ 0 else if J 0 = 0 then fLo else fHi) := rfl
  have key1 : faceEmb J (fun i : FreeIdx J => θ i.1) 1 =
      (if _h : J 1 = 1 then θ 1 else if J 1 = 0 then -(faceEmb J (fun i : FreeIdx J => θ i.1) 0 / tauSD) else 0) :=
    rfl
  have key2 : faceEmb J (fun i : FreeIdx J => θ i.1) 2 =
      (if _h : J 2 = 1 then θ 2 else if J 2 = 0 then 0 else 5 * faceEmb J (fun i : FreeIdx J => θ i.1) 0 / tauSD ^ 2) :=
    rfl
  have e0 : faceEmb J (fun i : FreeIdx J => θ i.1) 0 = θ 0 := by
    rw [key0]
    obtain h | h | h := hc (J 0)
    · have h' : ¬ J 0 = 1 := by rw [h]; decide
      rw [dif_neg h', if_pos h]
      have hl := (hR 0).1 h
      have hb : loC 0 θ = fLo := by simp [loC]
      rw [hl, hb]
    · rw [dif_pos h]
    · have h' : ¬ J 0 = 1 := by rw [h]; decide
      have h'' : ¬ J 0 = 0 := by rw [h]; decide
      rw [dif_neg h', if_neg h'']
      have hr := (hR 0).2.2 h
      have hb : hiC 0 θ = fHi := by simp [hiC]
      rw [hr, hb]
  have e1 : faceEmb J (fun i : FreeIdx J => θ i.1) 1 = θ 1 := by
    rw [key1, e0]
    obtain h | h | h := hc (J 1)
    · have h' : ¬ J 1 = 1 := by rw [h]; decide
      rw [dif_neg h', if_pos h]
      have hl := (hR 1).1 h
      have hb : loC 1 θ = -(θ 0 / tauSD) := by simp [loC]
      rw [hl, hb]
    · rw [dif_pos h]
    · have h' : ¬ J 1 = 1 := by rw [h]; decide
      have h'' : ¬ J 1 = 0 := by rw [h]; decide
      rw [dif_neg h', if_neg h'']
      have hr := (hR 1).2.2 h
      have hb : hiC 1 θ = 0 := by simp [hiC]
      rw [hr, hb]
  have e2 : faceEmb J (fun i : FreeIdx J => θ i.1) 2 = θ 2 := by
    rw [key2, e0]
    obtain h | h | h := hc (J 2)
    · have h' : ¬ J 2 = 1 := by rw [h]; decide
      rw [dif_neg h', if_pos h]
      have hl := (hR 2).1 h
      have hb : loC 2 θ = 0 := by simp [loC]
      rw [hl, hb]
    · rw [dif_pos h]
    · have h' : ¬ J 2 = 1 := by rw [h]; decide
      have h'' : ¬ J 2 = 0 := by rw [h]; decide
      rw [dif_neg h', if_neg h'']
      have hr := (hR 2).2.2 h
      have hb : hiC 2 θ = 5 * θ 0 / tauSD ^ 2 := by simp [hiC]
      rw [hr, hb]
  funext c
  fin_cases c
  · exact e0
  · exact e1
  · exact e2

theorem cg_face_cover {θ : Θ} (hθ : θ ∈ Kbox) : ∃ J : Face, ∃ v ∈ faceU J, faceEmb J v = θ := by
  refine ⟨cgfaceOf θ, fun i => θ i.1, ?_, cgface_faceEmb_eq (cgface_relint_of_mem hθ)⟩
  show faceEmb (cgfaceOf θ) (fun i => θ i.1) ∈ faceRelint (cgfaceOf θ)
  rw [cgface_faceEmb_eq (cgface_relint_of_mem hθ)]
  exact cgface_relint_of_mem hθ

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import Hitting.Basic

/-!
# Sharpness of B2

For every model there is a prober (it uses only the free information: it probes a set of at most `C` cells with
the largest likelihood ratios, in a fixed order) whose hit probability equals the B2 bound. Hence
`sup over adaptive probers of P1(hit) = E_{R0}[sum of the C largest LR_u(F)] / N` exactly.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Hitting

variable {N : ℕ} {Φ Y : Type*} [Fintype Φ] [Fintype Y] [DecidableEq Y]

omit [Fintype Φ] in
lemma length_history (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (k : ℕ) : (history P f y k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history, ih]

/-- A maximising set for `topSum`. -/
lemma exists_topSum_set (C : ℕ) (a : Fin N → ℝ) :
    ∃ s : Finset (Fin N), s.card ≤ C ∧ topSum C a = ∑ u ∈ s, a u := by
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup'
    (s := (univ : Finset (Fin N)).powerset.filter (fun s => s.card ≤ C)) ⟨∅, by simp⟩
    (fun s => ∑ u ∈ s, a u)
  exact ⟨s, (mem_filter.1 hs).2, hsup⟩

/-- **Sharpness of B2.** There is a prober attaining the B2 bound with equality. -/
theorem exists_prober_hitProb_eq_topSum (hN : 0 < N) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0) (hac : ∀ u f, R0 f = 0 → R u f = 0)
    (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) :
    ∃ P : Prober N Φ Y, hitProb P R Q0 Q1 C = (∑ f, R0 f * topSum C (fun u => LR R R0 u f)) / N := by
  choose s hscard hseq using fun f => exists_topSum_set C (fun u => LR R R0 u f)
  let d : Fin N := ⟨0, hN⟩
  let P : Prober N Φ Y := ⟨fun f h => (s f).toList.getD h.length d⟩
  refine ⟨P, le_antisymm (hitProb_le_topSum P R R0 Q0 Q1 hR hR0 hac hQ0 hQ1 C) ?_⟩
  -- every cell of `s f` is probed, whatever the labels
  have hsub : ∀ f y, ∀ u ∈ s f, u ∈ probed P f y C := by
    intro f y u hu
    have hmem : u ∈ (s f).toList := mem_toList.2 hu
    obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hmem
    have hlen : (s f).toList.length = (s f).card := length_toList _
    simp only [probed, mem_image, mem_range]
    have hcard := hscard f
    refine ⟨i, by omega, ?_⟩
    simp only [cellAt, P, length_history]
    rw [List.getD_eq_getElem _ _ hi, hiu]
  have hg : ∀ u f, (if u ∈ s f then (1 : ℝ) else 0) ≤ gHit P Q0 C u f := by
    intro u f
    split_ifs with hu
    · calc (1 : ℝ) = ∑ y : Fin N → Y, nullLaw Q0 y := (sum_nullLaw Q0 hQ0.2).symm
        _ = gHit P Q0 C u f := by
          unfold gHit
          refine sum_congr rfl fun y _ => ?_
          rw [if_pos (hsub f y u hu), mul_one]
        _ ≤ gHit P Q0 C u f := le_rfl
    · exact gHit_nonneg P Q0 hQ0.1 C u f
  rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2, sum_comm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun f _ => ?_
  rw [hseq f, mul_sum]
  calc ∑ u ∈ s f, R0 f * LR R R0 u f = ∑ u, R u f * (if u ∈ s f then (1 : ℝ) else 0) := by
        have hterm : ∀ u, R u f * (if u ∈ s f then (1 : ℝ) else 0) =
            if u ∈ s f then R0 f * LR R R0 u f else 0 := by
          intro u
          split_ifs
          · rw [mul_one, R_eq_R0_mul_LR R R0 hac u f]
          · rw [mul_zero]
        rw [sum_congr rfl fun u _ => hterm u, ← sum_filter]
        congr 1
        ext u
        simp
    _ ≤ ∑ u, R u f * gHit P Q0 C u f :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg u f) ((hR u).1 f)

end Hitting

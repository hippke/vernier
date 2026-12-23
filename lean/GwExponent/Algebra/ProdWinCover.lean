-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdWinInterval

/-!
# Box counts transfer along coordinatewise scaling (package `ProdWinCover`)

Let `E : L ≃ L'`, `v l d = sc_d · w (E l) d` with `sc_d > 0`, `|v l d| ≤ 1/(4j)` (so `|∑_t ±v| ≤ 1/4`), sides
`M, M' ≥ 1` and `P_d` with `M'_d ≤ P_d sc_d M_d`. If `w` has the `j`-tuple box count `B` for the sides `M'`, then
`v` has the box count `(∏_d 2 P_d) · B` for the sides `M`.
Source: FACTORS.md Lemma 1.1 (b) proof ("covered by at most … native boxes, each containing ≤ Cbox8 n_A⁶ tuples").

Proof plan.
1. `tupleVec v e l d = sc_d · tupleVec w e (E ∘ l) d` (unfold `tupleVec`, `Finset.mul_sum`, `ring`), and
   `|tupleVec v e l d| ≤ j · 1/(4j) = 1/4` (`Finset.abs_sum_le_sum_abs`, `abs_mul`, `|esgn| = 1`, `Finset.card_fin`).
2. Fix `e`, `z`. By `cover_1d` (per coordinate, `X = tupleVec w e (E ∘ l) d`), every `l` in the filtered set lies in
   `⋃_{c : (d : Fin 3) → Fin 2 × Fin (P d)} F c`, `F c = {l : ∀ d, fract (tupleVec w e (E ∘ l) d - z'_c d) < 1/M'_d}`,
   `z'_c d = zc (sc d) (M' d) (z d) (c d).1 (c d).2` (choice of `i`, `p` per `d`: `Classical.choice` /
   `Classical.axiom_of_choice` via `choose` on the `∃`).
3. `card (F c) ≤ B`: `F c` is the preimage of the `w`-filter set under the bijection `l ↦ E ∘ l` of tuples
   (`Equiv.arrowCongr`/`Equiv.piCongrRight`; `Finset.card_map` / `Finset.card_le_card_of_injOn`), apply `hB e z'_c`.
4. `Finset.card_biUnion_le`, `Finset.sum_le_card_nsmul`, `Fintype.card_pi`, `Fintype.card_prod`, `Fintype.card_fin`:
   total `≤ (∏_d 2 P_d) B` (cast with `Nat.cast_prod`).
-/

open Finset

namespace GwExponent.Algebra

/-- Phase vectors scale: `tupleVec v e l d = sc d * tupleVec w e (E ∘ l) d` when `v l d = sc d * w (E l) d`. -/
private lemma tupleVec_scale {L L' : Type*} {j : ℕ} (E : L ≃ L') (v : L → Fin 3 → ℝ) (w : L' → Fin 3 → ℝ)
    (sc : Fin 3 → ℝ) (hvw : ∀ l d, v l d = sc d * w (E l) d) (e : Fin j → Bool) (l : Fin j → L) (d : Fin 3) :
    tupleVec v e l d = sc d * tupleVec w e (fun t => E (l t)) d := by
  simp only [tupleVec, Finset.mul_sum, hvw]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- A phase coordinate of a tuple sum is at most `1/4` in modulus when each term is at most `1/(4j)`. -/
private lemma tupleVec_abs_le {L : Type*} {j : ℕ} (hj : 1 ≤ j) (v : L → Fin 3 → ℝ)
    (hv : ∀ l d, |v l d| ≤ 1 / (4 * (j : ℝ))) (e : Fin j → Bool) (l : Fin j → L) (d : Fin 3) :
    |tupleVec v e l d| ≤ 1 / 4 := by
  unfold tupleVec
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ t ∈ (univ : Finset (Fin j)), |esgn (e t) * v (l t) d| ≤ 1 / (4 * (j : ℝ)) := by
    intro t _
    have hs : |esgn (e t)| = 1 := by
      unfold esgn
      split_ifs <;> simp
    rw [abs_mul, hs, one_mul]
    exact hv _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hj0 : (j : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  apply le_of_eq
  field_simp

theorem boxCount_scale {L L' : Type*} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] (E : L ≃ L')
    (v : L → Fin 3 → ℝ) (w : L' → Fin 3 → ℝ) (sc : Fin 3 → ℝ) (hsc : ∀ d, 0 < sc d)
    (hvw : ∀ l d, v l d = sc d * w (E l) d) (M M' : Fin 3 → ℕ) (hM : ∀ d, 1 ≤ M d) (hM' : ∀ d, 1 ≤ M' d)
    (P : Fin 3 → ℕ) (hP : ∀ d, (M' d : ℝ) ≤ P d * sc d * M d) {j : ℕ} (hj : 1 ≤ j)
    (hv : ∀ l d, |v l d| ≤ 1 / (4 * (j : ℝ))) {B : ℝ} (hB : BoxCount w M' j B) :
    BoxCount v M j ((∏ d, (2 * (P d : ℝ))) * B) := by
  unfold BoxCount at hB ⊢
  intro e z
  -- Each side has at least one native interval.
  have hPpos : ∀ d, 1 ≤ P d := by
    intro d
    by_contra hc
    have h0 : (P d : ℝ) = 0 := by
      have : P d = 0 := by omega
      simp [this]
    have h1 : (1 : ℝ) ≤ M' d := by exact_mod_cast hM' d
    have h2 := hP d
    rw [h0, zero_mul, zero_mul] at h2
    linarith
  -- Per coordinate, a native interval covering the one-dimensional preimage (choice of `(i, p)`).
  have hspec : ∀ (d : Fin 3) (x : ℝ), ∃ c : Fin 2 × Fin (P d),
      |sc d * x| ≤ 1 / 4 → Int.fract (sc d * x - z d) < 1 / (M d : ℝ) →
        Int.fract (x - zc (sc d) (M' d) (z d) c.1 c.2) < 1 / (M' d : ℝ) := by
    intro d x
    by_cases h : |sc d * x| ≤ 1 / 4 ∧ Int.fract (sc d * x - z d) < 1 / (M d : ℝ)
    · obtain ⟨i, p, hip⟩ := cover_1d (hM d) (hM' d) (hsc d) (hP d) h.1 h.2
      exact ⟨(i, p), fun _ _ => hip⟩
    · refine ⟨((0 : Fin 2), ⟨0, by have := hPpos d; omega⟩), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hspec
  -- Each box of `w` (on the native intervals) holds at most `B` tuples.
  set F : (∀ d, Fin 2 × Fin (P d)) → Finset (Fin j → L) := fun c =>
    univ.filter (fun l : Fin j → L => ∀ d, Int.fract (tupleVec w e (fun t => E (l t)) d -
      zc (sc d) (M' d) (z d) (c d).1 (c d).2) < 1 / (M' d : ℝ)) with hF
  have key : ∀ c, ((F c).card : ℝ) ≤ B := by
    intro c
    have hw := hB e (fun d => zc (sc d) (M' d) (z d) (c d).1 (c d).2)
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun l => fun t => E (l t)) ?_ ?_)) hw
    · intro l hl
      rw [hF, Finset.mem_coe, Finset.mem_filter] at hl
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨mem_univ _, hl.2⟩
    · intro l1 _ l2 _ h
      funext t
      exact E.injective (congrFun h t)
  -- Every tuple of `v` in the box lies in one of the boxes `F c`.
  have hsub : (univ.filter fun l : Fin j → L => ∀ d, Int.fract (tupleVec v e l d - z d) < 1 / (M d : ℝ))
      ⊆ univ.biUnion F := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_biUnion]
    refine ⟨fun d => f d (tupleVec w e (fun t => E (l t)) d), mem_univ _, ?_⟩
    rw [hF, Finset.mem_filter]
    refine ⟨mem_univ _, fun d => ?_⟩
    have habs := tupleVec_abs_le hj v hv e l d
    have hfr := hl.2 d
    rw [tupleVec_scale E v w sc hvw e l d] at habs hfr
    exact hf d _ habs hfr
  -- Count: at most `∏ d, 2 P_d` boxes, each with at most `B` tuples.
  have hcard : ((univ.filter fun l : Fin j → L => ∀ d, Int.fract (tupleVec v e l d - z d) < 1 / (M d : ℝ)).card : ℝ)
      ≤ ∑ c, ((F c).card : ℝ) := by
    calc ((univ.filter fun l : Fin j → L => ∀ d, Int.fract (tupleVec v e l d - z d) < 1 / (M d : ℝ)).card : ℝ)
        ≤ ((univ.biUnion F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((∑ c, (F c).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ c, ((F c).card : ℝ) := by push_cast; rfl
  have hsum : ∑ c, ((F c).card : ℝ) ≤ ∑ _c : (∀ d, Fin 2 × Fin (P d)), B :=
    Finset.sum_le_sum fun c _ => key c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcardR : ((Fintype.card (∀ d, Fin 2 × Fin (P d)) : ℕ) : ℝ) = ∏ d, (2 * (P d : ℝ)) := by
    simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Nat.cast_prod]
  rw [hcardR] at hsum
  linarith

end GwExponent.Algebra

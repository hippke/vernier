-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs

/-!
# Sd: the checkpoint clauses of `S2CertAt` from `sdCheckMbs` (package)

With `mb j = sdMb mbs j` (`mb₀ = 0`, `mb_{j+1} = mbs[j]`) on `Fin (mbs.length + 1)`:
`Monotone mb`, `0 < mb (j+1)`, `mb j ≤ nInst`.

Proof plans:
* `sdCheckMbs_spec`: unfold `sdCheckMbs`; `Bool.and_eq_true`, `List.all_eq_true`, `Nat.blt_eq`, `Nat.ble_eq`;
  the chain part by induction on the list (`sdChainLe`): `sdChainLe l = true ↔ List.Chain' (· ≤ ·) l`,
  then `List.chain'_iff_pairwise` (transitivity) gives `∀ i j, i ≤ j → l[i] ≤ l[j]`; state it with `getD`
  (`List.getD_eq_getElem`).
* `sdMb_mono`: `Fin` monotonicity from `j ≤ j'` on naturals: cases `j = 0` (`mb 0 = 0 ≤ _`) or both
  successors (pairwise part of the spec); `Fin.le_iff_val_le_val`, `sdMb`.
* `sdMb_pos`, `sdMb_le`: from the `all` part with `List.getD_eq_getElem` (`j < length`).
-/

namespace GwPaper.Sg

/-- The Boolean chain test gives the pairwise order (transitivity along the list). -/
private theorem sdChainLe_pairwise : ∀ l : List ℕ, sdChainLe l = true → List.Pairwise (· ≤ ·) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: ys, h => by
      simp only [sdChainLe, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨hxy, hrest⟩ := h
      have ih := sdChainLe_pairwise (y :: ys) hrest
      refine List.pairwise_cons.2 ⟨?_, ih⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hxy
      · exact le_trans hxy (List.rel_of_pairwise_cons ih hb)

theorem sdCheckMbs_spec {mbs : List ℕ} (h : sdCheckMbs mbs = true) :
    (∀ j, j < mbs.length → 0 < mbs.getD j 0 ∧ mbs.getD j 0 ≤ nInst) ∧
    (∀ j j', j ≤ j' → j' < mbs.length → mbs.getD j 0 ≤ mbs.getD j' 0) := by
  unfold sdCheckMbs at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j hj => ?_, fun j j' hjj' hj' => ?_⟩
  · rw [List.getD_eq_getElem (hn := hj)]
    have hm := List.all_eq_true.1 h1 _ (List.getElem_mem hj)
    simpa only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] using hm
  · rw [List.getD_eq_getElem (hn := lt_of_le_of_lt hjj' hj'), List.getD_eq_getElem (hn := hj')]
    rcases Nat.eq_or_lt_of_le hjj' with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 (sdChainLe_pairwise mbs h2) j j' _ hj' hlt

/-- Monotonicity of `sdMb` on naturals. -/
private theorem sdMb_nat_mono {mbs : List ℕ} (h : sdCheckMbs mbs = true) :
    ∀ j j', j ≤ j' → j' ≤ mbs.length → sdMb mbs j ≤ sdMb mbs j' := by
  intro j j' hjj' hj'
  obtain ⟨_, hpw⟩ := sdCheckMbs_spec h
  cases j with
  | zero => simp [sdMb]
  | succ j =>
    cases j' with
    | zero => omega
    | succ j' =>
      simp only [sdMb]
      exact hpw j j' (by omega) (by omega)

theorem sdMb_mono {mbs : List ℕ} (h : sdCheckMbs mbs = true) :
    Monotone (fun j : Fin (mbs.length + 1) => sdMb mbs j) := by
  intro a b hab
  have hab' : (a : ℕ) ≤ (b : ℕ) := Fin.le_iff_val_le_val.1 hab
  have hb' : (b : ℕ) ≤ mbs.length := Nat.lt_succ_iff.1 b.isLt
  exact sdMb_nat_mono h _ _ hab' hb'

theorem sdMb_pos {mbs : List ℕ} (h : sdCheckMbs mbs = true) (j : Fin mbs.length) :
    0 < sdMb mbs ((j.succ : Fin (mbs.length + 1)) : ℕ) := by
  obtain ⟨hsp, _⟩ := sdCheckMbs_spec h
  have hj := (hsp j j.isLt).1
  simp only [Fin.val_succ, sdMb]
  exact hj

theorem sdMb_le {mbs : List ℕ} (h : sdCheckMbs mbs = true) (j : Fin (mbs.length + 1)) :
    sdMb mbs j ≤ nInst := by
  obtain ⟨j, hj⟩ := j
  show sdMb mbs j ≤ nInst
  obtain ⟨hsp, _⟩ := sdCheckMbs_spec h
  cases j with
  | zero => simp [sdMb]
  | succ j =>
    simp only [sdMb]
    exact (hsp j (by omega)).2

end GwPaper.Sg

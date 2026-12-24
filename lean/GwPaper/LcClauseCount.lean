-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcUnionChains

/-!
# Part Lc: width and number of the activation and alarm clauses (package `LcClauseCount`)

With `N = #V` templates, at most `P` parents per template (`L.ParentsLE P`) and all caps `≤ w` (`L.CapLE w`):
* `lc_card_idx`: `#(LcIdx K V) = (K + 1) · N · 2` (number of gates).
* `lc_act_count`, `lc_act_width`: every activation event has at most `lcClauseBound K w N P` clauses, each of at most
  `(w + 1)(K + 1)` gates (in fact at most `P^K` clauses of at most `K` gates).
* `lc_alarm_count`, `lc_alarm_width`: the alarm event has at most `lcClauseBound K w N P
  = (2K+3)(N+1)^(w+1)(P+1)^((w+1)(K+1))` clauses, each of at most `(w + 1)(K + 1)` gates.
So the widths are polylogarithmic iff `(w+1)(K+1)` is, and the clause numbers are polynomial in `D` iff
`(w+1) log(N+1) + (w+1)(K+1) log(P+1) = O(log D)`: bounded caps `w`, and `K log P = O(log D)` (e.g. a bounded number of
stages, or `K = O(log D)` stages with a bounded number of parents per template).

Proof plans.
* `lc_card_idx`: `Fintype.card_prod`, `Fintype.card_fin`, `Fintype.card_bool`; `ring`.
* `lc_act_count`: unfold `Ladder.lcAct`, `split_ifs` (empty: `0 ≤ _`); else `lc_anc_card` (`k = i.1 ≤ K`), then
  `P^k ≤ (P+1)^k ≤ (P+1)^((w+1)(K+1))` (`Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `k ≤ (w+1)(K+1)` by
  `nlinarith`/`Nat.le_mul_of_pos_left`) and `1 ≤ (2K+3)(N+1)^(w+1)` (`Nat.one_le_iff_ne_zero`, `positivity`).
* `lc_act_width`: `lc_anc_width` (`≤ k ≤ K ≤ (w+1)(K+1)`).
* `lc_alarm_count`: `Finset.card_union_le` twice and `Finset.card_biUnion_le` at each level:
  final part `≤ N · P^K` (`lc_full_card`, `Finset.card_le_univ`); early part `≤ (K+1) · N · P^K` (`lc_efull_card`);
  overflow part: for each `k ≤ K` with `cap k = some c` (`c ≤ w`):
  `#(powersetCard (c+1) (bank k)) = choose(#bank k, c+1) ≤ (N+1)^(c+1) ≤ (N+1)^(w+1)` (`Finset.card_powersetCard`,
  `Nat.choose_le_pow`, `Finset.card_filter_le`) times `(P^k)^(c+1) ≤ (P+1)^((w+1)(K+1))` (`lc_unionChains_card`;
  `Finset.mem_powersetCard` gives `#C = c+1`); sum over `K+1` stages. Collect:
  `N P^K + (K+1) N P^K + (K+1)(N+1)^(w+1)(P+1)^((w+1)(K+1)) ≤ (2K+3)(N+1)^(w+1)(P+1)^((w+1)(K+1))`
  (each `N P^K ≤ (N+1)^(w+1)(P+1)^((w+1)(K+1))`; `nlinarith` or `calc` with `Nat.mul_le_mul`).
* `lc_alarm_width`: final/early chains `≤ K + 1` (`lc_full_width`, `lc_efull_width`); overflow witnesses
  `≤ (c+1)(k+1) ≤ (w+1)(K+1)` (`lc_unionChains_width`, `Nat.mul_le_mul`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

private theorem lcc_pow_le {P K w k c : ℕ} (hk : k ≤ K) (hc : c ≤ w) :
    (P ^ k) ^ (c + 1) ≤ (P + 1) ^ ((w + 1) * (K + 1)) := by
  rw [← pow_mul, mul_comm k]
  calc P ^ ((c + 1) * k) ≤ (P + 1) ^ ((c + 1) * k) := Nat.pow_le_pow_left (Nat.le_succ P) _
    _ ≤ (P + 1) ^ ((w + 1) * (K + 1)) :=
        Nat.pow_le_pow_right (Nat.succ_pos P) (Nat.mul_le_mul (by omega) (by omega))

private theorem lcc_pow_le' {P K w k : ℕ} (hk : k ≤ K) :
    P ^ k ≤ (P + 1) ^ ((w + 1) * (K + 1)) := by
  have := lcc_pow_le (P := P) (w := w) (c := 0) hk (Nat.zero_le _)
  simpa using this

theorem lc_card_idx : Fintype.card (LcIdx K V) = (K + 1) * Fintype.card V * 2 := by
  simp [LcIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem lc_act_count {P : ℕ} (hP : L.ParentsLE P) (w : ℕ) (i : LcIdx K V) :
    (L.lcAct i).clauses.card ≤ lcClauseBound K w (Fintype.card V) P := by
  classical
  have hk : (i.1 : ℕ) ≤ K := Nat.lt_succ_iff.mp i.1.2
  have h1 : 1 ≤ (2 * K + 3) * (Fintype.card V + 1) ^ (w + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold Ladder.lcAct lcClauseBound
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · calc (L.lcAnc i.1 i.2.1).card ≤ P ^ (i.1 : ℕ) := L.lc_anc_card hP _ _
      _ ≤ (P + 1) ^ ((w + 1) * (K + 1)) := lcc_pow_le' hk
      _ = 1 * (P + 1) ^ ((w + 1) * (K + 1)) := (one_mul _).symm
      _ ≤ ((2 * K + 3) * (Fintype.card V + 1) ^ (w + 1)) * (P + 1) ^ ((w + 1) * (K + 1)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring

theorem lc_act_width (w : ℕ) (i : LcIdx K V) :
    ∀ cl ∈ (L.lcAct i).clauses, cl.card ≤ (w + 1) * (K + 1) := by
  classical
  intro cl hcl
  have hk : (i.1 : ℕ) ≤ K := Nat.lt_succ_iff.mp i.1.2
  unfold Ladder.lcAct at hcl
  dsimp only at hcl
  split_ifs at hcl with h
  · simp at hcl
  · calc cl.card ≤ (i.1 : ℕ) := L.lc_anc_width _ _ cl hcl
      _ ≤ K + 1 := by omega
      _ ≤ (w + 1) * (K + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos w)

private theorem lcc_decl_card {P w : ℕ} (hP : L.ParentsLE P) (hw : L.CapLE w) (k : ℕ) (hk : k ≤ K) :
    (L.lcDeclCl k).card ≤ (Fintype.card V + 1) ^ (w + 1) * (P + 1) ^ ((w + 1) * (K + 1)) := by
  classical
  unfold Ladder.lcDeclCl
  cases hc : L.cap k with
  | none => simp
  | some c =>
    have hcw : c ≤ w := hw k c hc
    simp only
    calc _ ≤ ∑ C ∈ ((L.bank k).powersetCard (c + 1)).filter (fun C => (C.image L.tile).card ≤ 1),
          (L.lcUnionChains k C).card := Finset.card_biUnion_le
      _ ≤ ∑ C ∈ ((L.bank k).powersetCard (c + 1)).filter (fun C => (C.image L.tile).card ≤ 1),
          (P + 1) ^ ((w + 1) * (K + 1)) := by
        apply Finset.sum_le_sum
        intro C hC
        have hCc : C.card = c + 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hC).1).2
        calc (L.lcUnionChains k C).card ≤ (P ^ k) ^ C.card := L.lc_unionChains_card hP k C
          _ ≤ _ := by rw [hCc]; exact lcc_pow_le hk hcw
      _ = (((L.bank k).powersetCard (c + 1)).filter (fun C => (C.image L.tile).card ≤ 1)).card *
          (P + 1) ^ ((w + 1) * (K + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card V + 1) ^ (w + 1) * (P + 1) ^ ((w + 1) * (K + 1)) := by
        apply Nat.mul_le_mul_right
        calc _ ≤ ((L.bank k).powersetCard (c + 1)).card := Finset.card_filter_le _ _
          _ = ((L.bank k).card).choose (c + 1) := Finset.card_powersetCard _ _
          _ ≤ ((L.bank k).card) ^ (c + 1) := Nat.choose_le_pow _ _
          _ ≤ (Fintype.card V + 1) ^ (c + 1) :=
              Nat.pow_le_pow_left (Nat.le_succ_of_le (Finset.card_le_univ _)) _
          _ ≤ (Fintype.card V + 1) ^ (w + 1) :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem lc_alarm_count {P w : ℕ} (hP : L.ParentsLE P) (hw : L.CapLE w) :
    L.lcAlarmEv.clauses.card ≤ lcClauseBound K w (Fintype.card V) P := by
  classical
  set N := Fintype.card V with hN
  set M := (N + 1) ^ (w + 1) with hM
  set Q := (P + 1) ^ ((w + 1) * (K + 1)) with hQ
  have hM1 : N ≤ M := by
    calc N ≤ N + 1 := Nat.le_succ _
      _ = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ M := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _)
  have hbank : ∀ k, (L.bank k).card ≤ N := fun k => Finset.card_le_univ _
  -- final part
  have hF : ((L.bank K).biUnion (L.lcFull K)).card ≤ M * Q := by
    calc _ ≤ ∑ v ∈ L.bank K, (L.lcFull K v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ L.bank K, Q := Finset.sum_le_sum (fun v _ =>
          (L.lc_full_card hP K v).trans (lcc_pow_le' le_rfl))
      _ = (L.bank K).card * Q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * Q := Nat.mul_le_mul_right _ ((hbank K).trans hM1)
  -- early part
  have hE : ((Finset.range (K + 1)).biUnion (fun k => (L.bank k).biUnion (L.lcEFull k))).card
      ≤ (K + 1) * (M * Q) := by
    calc _ ≤ ∑ k ∈ Finset.range (K + 1), ((L.bank k).biUnion (L.lcEFull k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (K + 1), M * Q := by
        apply Finset.sum_le_sum
        intro k hk
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.1 hk)
        calc _ ≤ ∑ v ∈ L.bank k, (L.lcEFull k v).card := Finset.card_biUnion_le
          _ ≤ ∑ v ∈ L.bank k, Q := Finset.sum_le_sum (fun v _ =>
              (L.lc_efull_card hP k v).trans (lcc_pow_le' hkK))
          _ = (L.bank k).card * Q := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ M * Q := Nat.mul_le_mul_right _ ((hbank k).trans hM1)
      _ = (K + 1) * (M * Q) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- overflow part
  have hD : ((Finset.range (K + 1)).biUnion L.lcDeclCl).card ≤ (K + 1) * (M * Q) := by
    calc _ ≤ ∑ k ∈ Finset.range (K + 1), (L.lcDeclCl k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (K + 1), M * Q := Finset.sum_le_sum (fun k hk =>
          L.lcc_decl_card hP hw k (Nat.lt_succ_iff.mp (Finset.mem_range.1 hk)))
      _ = (K + 1) * (M * Q) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold Ladder.lcAlarmEv lcClauseBound
  dsimp only
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (((L.bank K).biUnion (L.lcFull K) ∪
        (Finset.range (K + 1)).biUnion (fun k => (L.bank k).biUnion (L.lcEFull k))).card
        + ((Finset.range (K + 1)).biUnion L.lcDeclCl).card) := le_rfl
    _ ≤ (((L.bank K).biUnion (L.lcFull K)).card +
        ((Finset.range (K + 1)).biUnion (fun k => (L.bank k).biUnion (L.lcEFull k))).card)
        + ((Finset.range (K + 1)).biUnion L.lcDeclCl).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ M * Q + (K + 1) * (M * Q) + (K + 1) * (M * Q) := by omega
    _ = (2 * K + 3) * M * Q := by ring

theorem lc_alarm_width {w : ℕ} (hw : L.CapLE w) :
    ∀ cl ∈ L.lcAlarmEv.clauses, cl.card ≤ (w + 1) * (K + 1) := by
  classical
  have hKw : K + 1 ≤ (w + 1) * (K + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos w)
  intro cl hcl
  unfold Ladder.lcAlarmEv at hcl
  simp only [Finset.mem_union, Finset.mem_biUnion] at hcl
  rcases hcl with (⟨v, _, h⟩ | ⟨k, hk, v, _, h⟩) | ⟨k, hk, h⟩
  · have hK : K ≤ K := le_rfl
    exact (L.lc_full_width K v cl h).trans hKw
  · have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.1 hk)
    exact ((L.lc_efull_width k v cl h).trans (by omega)).trans hKw
  · have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.1 hk)
    unfold Ladder.lcDeclCl at h
    cases hc : L.cap k with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Finset.mem_biUnion, Finset.mem_filter] at h
      obtain ⟨C, ⟨hC, _⟩, hcl⟩ := h
      have hCc : C.card = c + 1 := (Finset.mem_powersetCard.1 hC).2
      have hcw : c ≤ w := hw k c hc
      calc cl.card ≤ C.card * (k + 1) := L.lc_unionChains_width k C cl hcl
        _ ≤ (w + 1) * (K + 1) := by rw [hCc]; exact Nat.mul_le_mul (by omega) (by omega)

end Ladder

end GwPaper.Lc

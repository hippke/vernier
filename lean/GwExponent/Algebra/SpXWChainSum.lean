-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXWSupp

/-!
# Weighted spine decomposition: the chain terms sum to `P_D` (SPINE2 Lemma 2.3 (a), (b)) (package `SpXWChainSum`)

For a 0/1 weight `wt` (`∀ a, wt a ≤ 1`) with total weight `W = w(univ) ≥ 2·3^d`:
`∑_{c ∈ Ch^w_d} T^w_c = P_D`. The heavy path follows the larger weight (ties left), and stops at the first node of
weight `≤ 2 n0/3`; the stop set `S` has `n0 < 3 w(S) ≤ 2 n0` (SPINE2 Lemma 2.3 (a)).
`hw` is needed: a leaf (input, one row) must have weight `≤ 1 < 2 n0 / 3` (`n0 ≥ 2`), otherwise the recursion could
enter an input gate and lose its mass (the weighted form of the Spine designer's finding "chain sums need
`j ≥ 2·3^d`"). Weight-`0` rows are allowed anywhere.

Proof plan. Copy `SpineChainSum` (proved) with `card ↦ wsum wt`:
1. `chain_sum_valW` by induction on `d`, inside `val_induction`, hypothesis `2 * n0 < 3 * wsum wt I` (the node is
   still heavy): `add` linear; `var`/`const`: components vanish unless `|I| ≤ 1`, but then `wsum wt I ≤ 1` and
   `2 * n0 ≥ 4`, contradiction (`hw`, `Finset.sum_le_card_nsmul`); `mul`: split `∑_{I1 ⊆ I}`, the heavy factor `H`
   either recurses (`2 n0 < 3 w(H)`) or stops; in the stop case `w(H) ≥ w(I)/2 > n0/3`, so `H` passes the filter
   of `chainsFromW`, and below `H` the hypothesis `2·3^(d-1) ≤ w(H)` holds; `Finset.sum_biUnion`, `sum_image`
   (`List.cons` injective), `spvW_val_supp` for chains whose head is not `H`.
2. `chain_sumW`: `I = U = univ`, `n0 = W`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Weights are at most the sizes: `w(S) ≤ |S|` when `wt ≤ 1`. -/
private theorem wsum_le_card_W (wt : Fin j → ℕ) (hw : ∀ a, wt a ≤ 1) (S : Finset (Fin j)) :
    wsum wt S ≤ S.card := by
  unfold wsum
  calc ∑ a ∈ S, wt a ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum (fun a _ => hw a)
    _ = S.card := by simp

/-- Weighted chains of depth `0` form the single empty chain. -/
private theorem chW_zero (wt : Fin j → ℕ) (n0 : ℕ) (U : Finset (Fin j)) : chainsFromW wt 0 n0 U = {[]} := by
  rw [chainsFromW]

/-- Chains of depth `d + 1` split by their first set `S` (the chain `S :: rest`, `rest` of depth `d` below `S`). -/
private theorem chW_sum_succ (wt : Fin j → ℕ) (G : List (Finset (Fin j)) → ℝ) (d n0 : ℕ) (U : Finset (Fin j)) :
    ∑ c ∈ chainsFromW wt (d + 1) n0 U, G c =
      ∑ S ∈ U.powerset.filter (fun S => n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0),
        ∑ rest ∈ chainsFromW wt d (wsum wt S) S, G (S :: rest) := by
  rw [chainsFromW, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact List.cons_injective hxy
  · intro S _ S' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨r', _, hr⟩ := Finset.mem_image.1 hc'
    exact hne (List.cons_eq_cons.1 hr).1.symm

/-- The statement of `chain_sum_valW` for one value `v`, at every depth `d`. -/
private def ChainIdW (wt : Fin j → ℕ) (v : SpVal ι j) : Prop :=
  ∀ (d n0 : ℕ) (U I : Finset (Fin j)) (w : Fin j → ι), 2 * 3 ^ d ≤ n0 → 2 * n0 < 3 * wsum wt I → I ⊆ U →
    ∑ c ∈ chainsFromW wt d n0 U, spv v I n0 c w = v.1 I w

/-- The stopped contributions of the heavy factor on `H` (weighted MLS Lemma 3.1, stop branch): recursion
(`2 n0 < 3 w(H)`) gives the chain identity of `v` at `H`; stop (`n0 < 3 w(H) ≤ 2 n0`) keeps only `S = H`, and the
identity of `v` at depth `d` on `H` with threshold `w(H)` gives the component. -/
private theorem chW_stop_sum (wt : Fin j → ℕ) (v : SpVal ι j) (hv : ChainIdW wt v) (d n0 : ℕ) (U H : Finset (Fin j))
    (w : Fin j → ι) (hn0 : 2 * 3 ^ (d + 1) ≤ n0) (hH : 2 * 3 ^ d ≤ wsum wt H) (hHn : n0 < 3 * wsum wt H)
    (hHU : H ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S => n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0),
      ∑ rest ∈ chainsFromW wt d (wsum wt S) S, spStopW wt v H n0 S rest w = v.1 H w := by
  by_cases hrec : 2 * n0 < 3 * wsum wt H
  · have hsp : ∀ S rest, spStopW wt v H n0 S rest w = spv v H n0 (S :: rest) w := by
      intro S rest
      unfold spStopW
      rw [if_pos hrec]
      rfl
    simp only [hsp]
    exact (chW_sum_succ wt (fun c => spv v H n0 c w) d n0 U).symm.trans
      (hv (d + 1) n0 U H w hn0 hrec hHU)
  · have hsp : ∀ S rest, spStopW wt v H n0 S rest w = if H = S then spv v S (wsum wt S) rest w else 0 := by
      intro S rest
      unfold spStopW
      rw [if_neg hrec]
    have hHF : H ∈ U.powerset.filter (fun S => n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hHU, by omega, by omega⟩
    simp only [hsp]
    rw [Finset.sum_eq_single_of_mem H hHF]
    · simp only [if_true]
      exact hv d (wsum wt H) H H w hH (by omega) Finset.Subset.rfl
    · intro S _ hS
      simp [Ne.symm hS]

/-- Products preserve the weighted chain identity: the row convolution splits over `I1 ⊆ I`, and for each `I1` the
heavy side (larger weight) is handled by `chW_stop_sum`. -/
private theorem chW_mul (wt : Fin j → ℕ) (p q : SpVal ι j) (hp : ChainIdW wt p) (hq : ChainIdW wt q) :
    ChainIdW wt (spMulW wt p q) := by
  intro d n0 U I w hn0 hI hIU
  cases d with
  | zero => simp only [chW_zero, Finset.sum_singleton, spv]
  | succ d =>
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hn0' : 6 * 3 ^ d ≤ n0 := by
      rw [pow_succ] at hn0
      omega
    rw [chW_sum_succ]
    simp only [spv, spMulW, rconv]
    rw [Finset.sum_congr rfl (fun S _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I1 hI1 => ?_)
    have hI1' : I1 ⊆ I := Finset.mem_powerset.1 hI1
    have hsplit : wsum wt (I \ I1) + wsum wt I1 = wsum wt I := by
      unfold wsum
      exact Finset.sum_sdiff hI1'
    have hI1U : I1 ⊆ U := hI1'.trans hIU
    have hJU : I \ I1 ⊆ U := Finset.sdiff_subset.trans hIU
    by_cases hJ : wsum wt (I \ I1) ≤ wsum wt I1
    · simp only [if_pos hJ, ← Finset.sum_mul]
      rw [chW_stop_sum wt p hp d n0 U I1 w hn0 (by omega) (by omega) hI1U]
    · simp only [if_neg hJ, ← Finset.mul_sum]
      rw [chW_stop_sum wt q hq d n0 U (I \ I1) w hn0 (by omega) (by omega) hJU]

/-- Zero, input and constant values: their chain values vanish, and their components vanish on row sets of
size `≥ 2`, which every row set with `2 n0 < 3 w(I)` has (`n0 ≥ 2`, `w(I) ≤ |I|`). -/
private theorem chW_of_zero (wt : Fin j → ℕ) (hw : ∀ a, wt a ≤ 1) (v : SpVal ι j)
    (h2 : ∀ I n0 ch w, v.2 I n0 ch w = 0)
    (hz : ∀ (I : Finset (Fin j)) (w : Fin j → ι), 2 ≤ I.card → v.1 I w = 0) : ChainIdW wt v := by
  intro d n0 U I w hn0 hI hIU
  cases d with
  | zero => simp only [chW_zero, Finset.sum_singleton, spv]
  | succ d =>
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hcard : 2 ≤ I.card := by
      have := wsum_le_card_W wt hw I
      rw [pow_succ] at hn0
      omega
    rw [chW_sum_succ, hz I w hcard]
    simp [spv, h2]

/-- The chain values of a sum are the sums of the chain values. -/
private theorem spvW_add_apply (wt : Fin j → ℕ) (a b : SpVal ι j) (I : Finset (Fin j)) (n0 : ℕ)
    (c : List (Finset (Fin j))) (w : Fin j → ι) :
    spv ((spIW wt).add a b) I n0 c w = spv a I n0 c w + spv b I n0 c w := by
  cases c <;> rfl

private theorem chW_add (wt : Fin j → ℕ) (a b : SpVal ι j) (ha : ChainIdW wt a) (hb : ChainIdW wt b) :
    ChainIdW wt ((spIW wt).add a b) := by
  intro d n0 U I w hn0 hI hIU
  simp only [spvW_add_apply]
  rw [Finset.sum_add_distrib, ha d n0 U I w hn0 hI hIU, hb d n0 U I w hn0 hI hIU]
  rfl

theorem chain_sum_valW (wt : Fin j → ℕ) (hw : ∀ a, wt a ≤ 1) (gs : List (Gate ι)) (k : ℕ) (d n0 : ℕ)
    (U I : Finset (Fin j)) (hn0 : 2 * 3 ^ d ≤ n0) (hI : 2 * n0 < 3 * wsum wt I) (hIU : I ⊆ U) (w : Fin j → ι) :
    ∑ c ∈ chainsFromW wt d n0 U, spv ((spIW wt).val gs k) I n0 c w = (polI j).val gs k I w := by
  have hP : ChainIdW wt ((spIW wt).val gs k) :=
    Interp.val_induction (spIW wt) (ChainIdW wt)
      (chW_of_zero wt hw _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
      (fun i => chW_of_zero wt hw _ (fun _ _ _ _ => rfl) (fun I w hI => polVar_eq_zero i hI w))
      (fun c => chW_of_zero wt hw _ (fun _ _ _ _ => rfl)
        (fun I w hI => polConst_eq_zero c (Finset.card_pos.1 (by omega)) w))
      (fun a b ha hb => chW_add wt a b ha hb)
      (fun a b ha hb => chW_mul wt a b ha hb) gs k
  have key := hP d n0 U I w hn0 hI hIU
  rw [spIW_val_fst] at key
  exact key

theorem chain_sumW (wt : Fin j → ℕ) (hw : ∀ a, wt a ≤ 1) (C : Circuit ι) {d : ℕ}
    (hW : 2 * 3 ^ d ≤ wsum wt univ) (w : Fin j → ι) :
    ∑ c ∈ chainsW wt d, chainTermW wt C c w = polTensor C j w := by
  have hP : ChainIdW wt ((spIW wt).run C) :=
    Interp.run_induction (spIW wt) (ChainIdW wt)
      (chW_of_zero wt hw _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
      (fun i => chW_of_zero wt hw _ (fun _ _ _ _ => rfl) (fun I w hI => polVar_eq_zero i hI w))
      (fun c => chW_of_zero wt hw _ (fun _ _ _ _ => rfl)
        (fun I w hI => polConst_eq_zero c (Finset.card_pos.1 (by omega)) w))
      (fun a b ha hb => chW_add wt a b ha hb)
      (fun a b ha hb => chW_mul wt a b ha hb) C
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hW2 : 2 * wsum wt univ < 3 * wsum wt univ := by omega
  have key := hP d (wsum wt univ) univ univ w hW hW2 (Finset.Subset.refl _)
  rw [spIW_run_fst] at key
  show ∑ c ∈ chainsFromW wt d (wsum wt univ) univ, spv ((spIW wt).run C) univ (wsum wt univ) c w = polTensor C j w
  rw [key]
  rfl

/-- SPINE2 Lemma 2.3 (a): weights of the chain sets and of the train blocks. -/
theorem chainsW_weights (wt : Fin j → ℕ) {d n0 : ℕ} {U : Finset (Fin j)} {c : List (Finset (Fin j))}
    (hc : c ∈ chainsFromW wt d n0 U) :
    c.length = d ∧ ∀ t < d, ∀ (ht : t < c.length),
      n0 < 3 ^ (t + 1) * wsum wt (c.get ⟨t, ht⟩) ∧ c.get ⟨t, ht⟩ ⊆ U := by
  induction d generalizing n0 U c with
  | zero =>
    rw [chW_zero, Finset.mem_singleton] at hc
    subst hc
    exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ d ih =>
    rw [chainsFromW] at hc
    obtain ⟨S, hS, hc'⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨rest, hrest, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨hSp, hSn, -⟩ := Finset.mem_filter.1 hS
    have hSU : S ⊆ U := Finset.mem_powerset.1 hSp
    obtain ⟨hlen, hIH⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro t ht ht'
    rcases t with _ | t
    · show n0 < 3 ^ (0 + 1) * wsum wt S ∧ S ⊆ U
      exact ⟨by simpa using hSn, hSU⟩
    · have hlt : t < rest.length := by
        simp only [List.length_cons] at ht'
        omega
      obtain ⟨h1, h2⟩ := hIH t (by omega) hlt
      show n0 < 3 ^ (t + 1 + 1) * wsum wt (rest.get ⟨t, hlt⟩) ∧ rest.get ⟨t, hlt⟩ ⊆ U
      have key : n0 < 3 ^ (t + 1 + 1) * wsum wt (rest.get ⟨t, hlt⟩) := by
        have e : 3 ^ (t + 1 + 1) * wsum wt (rest.get ⟨t, hlt⟩) =
            3 * (3 ^ (t + 1) * wsum wt (rest.get ⟨t, hlt⟩)) := by ring
        rw [e]
        linarith
      exact ⟨key, h2.trans hSU⟩

end GwExponent.Algebra

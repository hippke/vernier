-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineChainSupp

/-!
# The chain terms sum to the polarised tensor (package `SpineChainSum`, MLS Lemma 3.1 (a), (b))

If `2 · 3^d ≤ n0`, then for every row set `I ⊆ U` with `3|I| > 2 n0`:
`∑_{c ∈ chainsFrom d n0 U} spv v I n0 c = v.1 I` for every gate value `v`; in particular
`∑_{c ∈ Ch_d(j)} T_c = P_j` for `2 · 3^d ≤ j`.
The hypothesis `2 · 3^d ≤ n0` makes every chain set have `≥ 2` rows (MLS Lemma 3.1 (a): `|S_t| > j/3^t ≥ 2`), so the
first balanced node is never an input leaf; without it the identity fails (an input on a one-row set `S_d` is
dropped by `spv` with a nonempty rest, and `chainsFrom` is empty below one row).

Proof plan. Induction on `d` (generalising `n0`, `U`, `I`), inside it `Interp.val_induction` on the value with the
predicate "for all `n0 U I` with the hypotheses, the identity holds" (stated for this `d`).
* `d = 0`: `chainsFrom 0 = {[]}`, `spv v I n0 [] = v.1 I`.
* `d + 1`, value `zero`/`var`/`const`: the chain values are `0`, and `v.1 I = 0` because `|I| ≥ 2`
  (`polVar_eq_zero`, `polConst_eq_zero`; `3|I| > 2 n0 ≥ 4 · 3^d`).
* `add`: `Finset.sum_add_distrib`.
* `mul`: `spMul` on `S :: rest`; exchange `∑_c` and `∑_{I1}` (`Finset.sum_comm`); for each `I1`, the heavy side `H`
  (`I1` or `I \ I1`) has `2|H| ≥ |I|`; if `3|H| > 2 n0` use the inner hypothesis for the factor at `H ⊆ U`;
  otherwise `∑_{c} spStop … = ∑_{rest ∈ chainsFrom d |H| H} spv p H |H| rest` (only `S = H` contributes;
  `Finset.sum_biUnion` with pairwise disjoint images under `List.cons`, `Finset.sum_image` with `List.cons_injective`;
  `H` is in the filter because `n0 < 3|H| ≤ 2 n0`), which is `p.1 H` by the outer induction hypothesis
  (`2 · 3^d ≤ |H|` from `3|H| > n0 ≥ 2 · 3^{d+1}`). Sum back with `rconv`.
* `chain_sum`: `run` version (the output operand is a gate, an input or a constant) with `U = I = univ`, `n0 = j`,
  then `spI_run_fst`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Chains of depth `d` below `U`: the sum of any function over them splits by the first set `S`
(the chain `S :: rest` with `S` in the filter, `rest` a chain of depth `d` below `S`). -/
private theorem sum_chainsFrom_succ (G : List (Finset (Fin j)) → ℝ) (d n0 : ℕ) (U : Finset (Fin j)) :
    ∑ c ∈ chainsFrom (d + 1) n0 U, G c =
      ∑ S ∈ U.powerset.filter (fun S => n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0),
        ∑ rest ∈ chainsFrom d S.card S, G (S :: rest) := by
  rw [chainsFrom, Finset.sum_biUnion]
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

/-- Chains of depth `0` form the single empty chain. -/
private theorem chainsFrom_zero (n0 : ℕ) (U : Finset (Fin j)) : chainsFrom 0 n0 U = {[]} := by
  rw [chainsFrom]

/-- The statement to be proved for one value `v`, at every depth `d`: for `2 · 3^d ≤ n0`, `2n0 < 3|I|`, `I ⊆ U`
the chain sum over `chainsFrom d n0 U` of the chain values at `I` is the component at `I`. -/
private def ChainId (v : SpVal ι j) : Prop :=
  ∀ (d n0 : ℕ) (U I : Finset (Fin j)) (w : Fin j → ι), 2 * 3 ^ d ≤ n0 → 2 * n0 < 3 * I.card → I ⊆ U →
    ∑ c ∈ chainsFrom d n0 U, spv v I n0 c w = v.1 I w

/-- The stopped contributions of the heavy factor on `H` sum to its component (MLS Lemma 3.1, stop branch).
Recursion (`2n0 < 3|H|`): the chain identity of `v` at `H`. Stop (`n0 < 3|H| ≤ 2n0`): only `S = H` contributes, and
the identity of `v` at depth `d` on `H` gives the component. -/
private theorem chain_stop_sum (v : SpVal ι j) (hv : ChainId v) (d n0 : ℕ) (U H : Finset (Fin j))
    (w : Fin j → ι) (hn0 : 2 * 3 ^ (d + 1) ≤ n0) (hH : 2 * 3 ^ d ≤ H.card) (hHn : n0 < 3 * H.card)
    (hHU : H ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S => n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0),
      ∑ rest ∈ chainsFrom d S.card S, spStop v H n0 S rest w = v.1 H w := by
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  by_cases hrec : 2 * n0 < 3 * H.card
  · have hsp : ∀ S rest, spStop v H n0 S rest w = spv v H n0 (S :: rest) w := by
      intro S rest
      unfold spStop
      rw [if_pos hrec]
      rfl
    simp only [hsp]
    exact (sum_chainsFrom_succ (fun c => spv v H n0 c w) d n0 U).symm.trans
      (hv (d + 1) n0 U H w hn0 hrec hHU)
  · have hsp : ∀ S rest, spStop v H n0 S rest w = if H = S then spv v S S.card rest w else 0 := by
      intro S rest
      unfold spStop
      rw [if_neg hrec]
    have hHF : H ∈ U.powerset.filter (fun S => n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hHU, by omega, by omega⟩
    simp only [hsp]
    rw [Finset.sum_eq_single_of_mem H hHF]
    · simp only [if_true]
      exact hv d H.card H H w hH (by omega) Finset.Subset.rfl
    · intro S _ hS
      simp [Ne.symm hS]

/-- Value of the chain semantics of a product: the row convolution of the components. -/
private theorem chainId_mul (p q : SpVal ι j) (hp : ChainId p) (hq : ChainId q) : ChainId (spMul p q) := by
  intro d n0 U I w hn0 hI hIU
  cases d with
  | zero => simp only [chainsFrom_zero, Finset.sum_singleton, spv]
  | succ d =>
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hn0' : 6 * 3 ^ d ≤ n0 := by
      rw [pow_succ] at hn0
      omega
    rw [sum_chainsFrom_succ]
    simp only [spv, spMul, rconv]
    rw [Finset.sum_congr rfl (fun S _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I1 hI1 => ?_)
    have hI1' : I1 ⊆ I := Finset.mem_powerset.1 hI1
    have hcard : (I \ I1).card + I1.card = I.card := Finset.card_sdiff_add_card_eq_card hI1'
    have hI1U : I1 ⊆ U := hI1'.trans hIU
    have hJU : I \ I1 ⊆ U := Finset.sdiff_subset.trans hIU
    by_cases hJ : (I \ I1).card ≤ I1.card
    · simp only [if_pos hJ, ← Finset.sum_mul]
      rw [chain_stop_sum p hp d n0 U I1 w hn0 (by omega) (by omega) hI1U]
    · simp only [if_neg hJ, ← Finset.mul_sum]
      rw [chain_stop_sum q hq d n0 U (I \ I1) w hn0 (by omega) (by omega) hJU]

/-- Chains of depth `d` with the constant-zero chain values on a value with `v.2 = 0` and components vanishing on
row sets of size `≥ 2`: the chain sum is zero for `d ≥ 1` and the identity holds for `d = 0`. -/
private theorem chainId_of_zero (v : SpVal ι j) (h2 : ∀ I n0 ch w, v.2 I n0 ch w = 0)
    (hz : ∀ (I : Finset (Fin j)) (w : Fin j → ι), 2 ≤ I.card → v.1 I w = 0) : ChainId v := by
  intro d n0 U I w hn0 hI hIU
  cases d with
  | zero => simp only [chainsFrom_zero, Finset.sum_singleton, spv]
  | succ d =>
    have hcard : 2 ≤ I.card := by
      have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ] at hn0
      omega
    rw [sum_chainsFrom_succ, hz I w hcard]
    simp [spv, h2]

/-- Sums of two chain semantics: the chain values and the components add. -/
private theorem spv_spI_add (a b : SpVal ι j) (I : Finset (Fin j)) (n0 : ℕ) (c : List (Finset (Fin j)))
    (w : Fin j → ι) : spv ((spI j).add a b) I n0 c w = spv a I n0 c w + spv b I n0 c w := by
  cases c <;> rfl

private theorem chainId_add (a b : SpVal ι j) (ha : ChainId a) (hb : ChainId b) : ChainId ((spI j).add a b) := by
  intro d n0 U I w hn0 hI hIU
  simp only [spv_spI_add]
  rw [Finset.sum_add_distrib, ha d n0 U I w hn0 hI hIU, hb d n0 U I w hn0 hI hIU]
  rfl

theorem chain_sum_val (gs : List (Gate ι)) (k : ℕ) (d n0 : ℕ) (U I : Finset (Fin j))
    (hn0 : 2 * 3 ^ d ≤ n0) (hI : 2 * n0 < 3 * I.card) (hIU : I ⊆ U) (w : Fin j → ι) :
    ∑ c ∈ chainsFrom d n0 U, spv ((spI j).val gs k) I n0 c w = (polI j).val gs k I w := by
  have hP : ChainId ((spI j).val gs k) :=
    Interp.val_induction (spI j) ChainId
      (chainId_of_zero _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
      (fun i => chainId_of_zero _ (fun _ _ _ _ => rfl) (fun I w hI => polVar_eq_zero i hI w))
      (fun c => chainId_of_zero _ (fun _ _ _ _ => rfl)
        (fun I w hI => polConst_eq_zero c (Finset.card_pos.1 (by omega)) w))
      (fun a b ha hb => chainId_add a b ha hb)
      (fun a b ha hb => chainId_mul a b ha hb) gs k
  have key := hP d n0 U I w hn0 hI hIU
  rw [spI_val_fst] at key
  exact key

theorem chain_sum (C : Circuit ι) {d : ℕ} (hj : 2 * 3 ^ d ≤ j) (w : Fin j → ι) :
    ∑ c ∈ chains j d, chainTerm C c w = polTensor C j w := by
  have hP : ChainId ((spI j).run C) :=
    Interp.run_induction (spI j) ChainId
      (chainId_of_zero _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
      (fun i => chainId_of_zero _ (fun _ _ _ _ => rfl) (fun I w hI => polVar_eq_zero i hI w))
      (fun c => chainId_of_zero _ (fun _ _ _ _ => rfl)
        (fun I w hI => polConst_eq_zero c (Finset.card_pos.1 (by omega)) w))
      (fun a b ha hb => chainId_add a b ha hb)
      (fun a b ha hb => chainId_mul a b ha hb) C
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hj2 : 2 * j < 3 * (Finset.univ : Finset (Fin j)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have key := hP d j Finset.univ Finset.univ w hj hj2 (Finset.Subset.refl _)
  rw [spI_run_fst] at key
  show ∑ c ∈ chainsFrom d j Finset.univ, spv ((spI j).run C) Finset.univ j c w = polTensor C j w
  rw [key]
  rfl

end GwExponent.Algebra

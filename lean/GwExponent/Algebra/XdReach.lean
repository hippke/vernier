-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdTransfer
import GwExponent.Algebra.XdBlockAlg
import GwExponent.Algebra.XdNxChain
import GwExponent.Algebra.SrSetSub

/-!
# Xd: every permutation graph is reached, and so is its crossing element (package `XdReach`)

Source: MSR.md sect. 3, Lemma 3.1 (b) "every monomial of `P_j` is reached", and proof of Theorem D, "Chains"
("by Lemma 3.1 (b) every `τ_i` is reached").

Statements.
* `xd_wit_graph` (`f` matching-full, `8 ≤ J ≤ jhi`): `XdWit δ b jhi (walshT f) e J (graph σ)` for every `σ`, any `δ`.
* `xd_reach` (`1 ≤ b`, admissible `δ`, `kLeaf b ≤ κ`): for all fuel `n` and `τ` with `|τ| ≤ jhi`, a witness for `τ`
  gives one for `dbarCross (xdNx e b δ) κ n τ` (at its own size).

Proof plan (about 90 lines).
* `xd_wit_graph`: `refine ⟨dbarGraph_card σ, walshT f J, srClosure_gen δ b jhi _ J (mem_Icc.2 ⟨h8, hJ⟩), walsh f,
  fun w => rfl, ?_, ?_⟩` (`SetForm (walshT f J) (walsh f)` holds by definition of `walshT`).
  - `walsh f (e (graph σ)) ≠ 0`: `(hmf _ (by rw [card_map, dbarGraph_card])).2 ⟨σ, rfl⟩`.
  - homogeneity: `S` with `|S| = J`, `walsh f S ≠ 0` gives `S = e (graph σ')` (`(hmf S hS).1`); witness `graph σ'`,
    `xd_graph_pm σ'` and `xd_graph_pm σ` (both weights are `(univ, univ)`).
* `xd_reach`: induction on `n` (pattern of `dbarCross_reach`, DbarChain). Fuel `0`: `dbarCross … 0 τ = τ`.
  Fuel `n+1`: if `|τ| ≤ κ`, `dbarCross … (n+1) τ = τ` (unfold, `if_pos`); otherwise it is
  `dbarCross … n (xdNx e b δ τ)` (unfold, `if_neg`), and `xd_transfer hδ (by omega) hτ hw` gives the witness for
  `xdNx e b δ τ`; its size is `≤ |τ| ≤ jhi` (`xd_chainOK e hb δ τ (by omega)`: `nx τ ⊆ τ`, `Finset.card_le_card`);
  apply the induction hypothesis.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_wit_graph (δ : Finset ι → SrDatum ι) (b jhi : ℕ) {e : DLet J ↪ ι} {f : (ι → Bool) → ℝ}
    (hmf : XdMatchFull e f) (h8 : 8 ≤ J) (hJ : J ≤ jhi) (σ : Equiv.Perm (Fin J)) :
    XdWit δ b jhi (walshT f) e J (dbarGraph σ) := by
  have hcard : ((dbarGraph σ).map e).card = J := by
    rw [Finset.card_map, dbarGraph_card]
  unfold XdWit
  refine ⟨dbarGraph_card σ, walshT f J, srClosure_gen δ b jhi (walshT f) J (mem_Icc.2 ⟨h8, hJ⟩), walsh f,
    fun w => rfl, (hmf _ hcard).2 ⟨σ, rfl⟩, ?_⟩
  intro S hS hwS
  obtain ⟨σ', hσ'⟩ := (hmf S hS).1 hwS
  unfold XdHom
  refine ⟨dbarGraph σ', hσ', (xd_graph_pm σ').1, ?_⟩
  rw [(xd_graph_pm σ').2, (xd_graph_pm σ).2]

/-- For a letter set of size `> κ`, one step of `dbarCross` continues with the chain map `nx`. -/
private lemma dbarCross_succ_of_gt (nx : Finset (DLet J) → Finset (DLet J)) (κ n : ℕ)
    (τ : Finset (DLet J)) (h : ¬ τ.card ≤ κ) :
    dbarCross nx κ (n + 1) τ = dbarCross nx κ n (nx τ) := by
  simp [dbarCross, h]

theorem xd_reach {δ : Finset ι → SrDatum ι} {b jhi κ : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} (hb : 1 ≤ b) (hδ : IsSrRule b jhi δ) (hκ : kLeaf b ≤ κ) :
    ∀ (n : ℕ) (τ : Finset (DLet J)), τ.card ≤ jhi → XdWit δ b jhi Q e τ.card τ →
      XdWit δ b jhi Q e (dbarCross (xdNx e b δ) κ n τ).card (dbarCross (xdNx e b δ) κ n τ) := by
  intro n
  induction n with
  | zero =>
    intro τ _ hw
    simpa [dbarCross] using hw
  | succ n ih =>
    intro τ hτ hw
    by_cases h : τ.card ≤ κ
    · have hfix : dbarCross (xdNx e b δ) κ (n + 1) τ = τ := by simp [dbarCross, h]
      rw [hfix]
      exact hw
    · have hk : kLeaf b ≤ τ.card := by
        have := not_le.1 h
        omega
      have hnx : XdWit δ b jhi Q e (xdNx e b δ τ).card (xdNx e b δ τ) :=
        xd_transfer hδ hk hτ hw
      have hsub : (xdNx e b δ τ).card ≤ τ.card :=
        Finset.card_le_card (xd_chainOK e hb δ τ hk).1
      rw [dbarCross_succ_of_gt _ κ n τ h]
      exact ih (xdNx e b δ τ) (le_trans hsub hτ) hnx

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBRowSum
import GwExponent.Algebra.CircRows

/-!
# Row evaluation is a homomorphism on component families (package `CircBRowHom`)

`rowEval y ε P I = ∑_w P I w ∏_c ω_I(c, w c)` (CircBDefs) with `∑ ε = 1`:
* products: for families with `RowsDep I (P I)` for all `I` (true for every value of the component semantics),
  `rowEval (rconv P Q) I = ∑_{I₁ ⊆ I} rowEval P I₁ · rowEval Q (I \ I₁)`;
* the copy sum `∑_c var (l, c)` evaluates to `y l` on one-row sets and to `0` otherwise;
* constants evaluate to `k` on `∅` and to `0` otherwise; addition and zero are linear.
Rows = copies: the colouring is `Prod.snd : ι × Fin D → Fin D`.
Source: CANCEL.md sect. 3, Thm B ("the output's one-variable-per-copy part is `D! P_D`").

Proof plan.
1. `rowEval_add`, `rowEval_zero`: unfold, `Finset.sum_add_distrib`, `add_mul`; `zero_mul`, `sum_const_zero`.
2. `rowEval_rconv`: unfold `rowEval`, `rconv`; `Finset.sum_mul`, `Finset.sum_comm` to put `I₁` outside; for each
   `I₁ ⊆ I` (`Finset.mem_powerset`): `I = I₁ ∪ (I \ I₁)` (`Finset.union_sdiff_of_subset`), disjoint
   (`Finset.disjoint_sdiff`), and `sum_rowsDep_mul` (CircBRowSum) with `u z = y z.1`; `rowWt` unfolds to the
   `if` of `sum_rowsDep_mul` (`rfl` after `unfold rowWt`).
3. `rowEval_var`: unfold `compI`, `compMap`, `sqI`. Cases on `I.card`:
   `≥ 2`: every summand is `0` (`compMap_var_eq_zero`, CircRows). `I = ∅`: `∅.image w = ∅ ≠ {(l, c)}` gives `0`.
   `I = {c₀}` (`Finset.card_eq_one`): `∑_c [SecOn] [{w c₀} = {(l, c)}] = [w c₀ = (l, c₀)]`
   (`Finset.singleton_inj`, `Prod.ext_iff`, the section condition `(w c₀).2 = c₀`); then the word sum is
   `y l · ∏_{c ≠ c₀} ∑_z ε z = y l` (`Fintype.prod_sum`-type factorisation over `Fin D → ι × Fin D`, as in
   `sum_rowsDep_mul` with `F = [w c₀ = (l, c₀)]`, or split `w` with `Function.update`; `hε`).
4. `rowEval_const`: `I` nonempty: `compMap_const_eq_zero` (CircRows). `I = ∅`: the value is `k` for every word,
   and `∑_w ∏_c ε (w c) = (∑ ε)^D = 1` (`Finset.prod_univ_sum`, `hε`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row weight of a singleton row set `{c}`: `y` on the row `c` itself, `ε` elsewhere. -/
private theorem rowWt_eq {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (I : Finset (Fin D)) (c : Fin D)
    (z : ι × Fin D) : rowWt y ε I c z = if c ∈ I then y z.1 else ε z := rfl

/-- The weights `ε` sum to one over all words: `∑_w ∏_c ε (w c) = 1`. -/
private theorem sum_prod_eps {D : ℕ} (ε : ι × Fin D → ℝ) (hε : ∑ z, ε z = 1) :
    ∑ w : Fin D → ι × Fin D, ∏ c, ε (w c) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin D) (z : ι × Fin D) => ε z)
  simp only [hε, Finset.prod_const_one] at h
  exact h.symm

/-- The value of the variable component on a row set is read off from the `sqI` coefficient. -/
private theorem compI_var_apply {D : ℕ} (l : ι) (c : Fin D) (I : Finset (Fin D))
    (w : Fin D → ι × Fin D) :
    (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) I w =
      compMap Prod.snd (sqI.var (l, c)) I w := rfl

/-- The value of the constant component on a row set is read off from the `sqI` coefficient. -/
private theorem compI_const_apply {D : ℕ} (k : ℝ) (I : Finset (Fin D))
    (w : Fin D → ι × Fin D) :
    (compI (Prod.snd : ι × Fin D → Fin D)).const k I w =
      compMap Prod.snd (sqI.const k) I w := rfl

/-- The per-row factor of the singleton row set `{c₀}` with the variable `(l, c₀)` inside: its word
product is `[w c₀ = (l, c₀)] · y` on the row `c₀`, and `ε` on the other rows. -/
private noncomputable def singH {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (l : ι) (c₀ c : Fin D)
    (z : ι × Fin D) : ℝ :=
  if c = c₀ then (if z = (l, c₀) then y z.1 else 0) else ε z

/-- Sum over the copies `c` of the single-row component of `∑_c var (l, c)` on `{c₀}`: it is the
indicator `[w c₀ = (l, c₀)]`. -/
private theorem sum_compMap_single {D : ℕ} (l : ι) (c₀ : Fin D) (w : Fin D → ι × Fin D) :
    ∑ c : Fin D, compMap (Prod.snd : ι × Fin D → Fin D) (sqI.var (l, c)) {c₀} w =
      if w c₀ = (l, c₀) then 1 else 0 := by
  have hsec : SecOn (Prod.snd : ι × Fin D → Fin D) {c₀} w ↔ (w c₀).2 = c₀ :=
    ⟨fun h => h c₀ (Finset.mem_singleton_self c₀),
      fun h c hc => by rw [Finset.mem_singleton.mp hc]; exact h⟩
  have hterm : ∀ c : Fin D, compMap (Prod.snd : ι × Fin D → Fin D) (sqI.var (l, c)) {c₀} w =
      if w c₀ = (l, c) ∧ (w c₀).2 = c₀ then 1 else 0 := by
    intro c
    unfold compMap
    simp only [sqI, Finset.image_singleton, Finset.singleton_inj]
    by_cases hs : SecOn (Prod.snd : ι × Fin D → Fin D) {c₀} w
    · have hs' := hsec.mp hs
      by_cases h : w c₀ = (l, c)
      · rw [if_pos hs, if_pos h, if_pos ⟨h, hs'⟩]
      · simp [hs, h]
    · have hs' : ¬ (w c₀).2 = c₀ := fun h => hs (hsec.mpr h)
      simp [hs, hs']
  simp only [hterm]
  by_cases hw : w c₀ = (l, c₀)
  · rw [if_pos hw, Finset.sum_eq_single c₀]
    · rw [if_pos ⟨hw, by simp [hw]⟩]
    · intro c _ hc
      rw [if_neg]
      rintro ⟨h1, -⟩
      rw [hw] at h1
      exact hc (Prod.mk.inj h1).2.symm
    · intro h
      exact absurd (Finset.mem_univ c₀) h
  · rw [if_neg hw]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hw
    rw [h1] at h2 ⊢
    have hc : c = c₀ := h2
    rw [hc]

theorem rowEval_add {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ)
    (P Q : Finset (Fin D) → (Fin D → ι × Fin D) → ℝ) (I : Finset (Fin D)) :
    rowEval y ε (fun I w => P I w + Q I w) I = rowEval y ε P I + rowEval y ε Q I := by
  unfold rowEval
  simp only [add_mul, Finset.sum_add_distrib]

theorem rowEval_zero {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (I : Finset (Fin D)) :
    rowEval y ε (fun _ _ => 0) I = 0 := by
  unfold rowEval
  simp

theorem rowEval_rconv {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (hε : ∑ z, ε z = 1)
    (P Q : Finset (Fin D) → (Fin D → ι × Fin D) → ℝ) (hP : ∀ I, RowsDep I (P I))
    (hQ : ∀ I, RowsDep I (Q I)) (I : Finset (Fin D)) :
    rowEval y ε (rconv P Q) I = ∑ I1 ∈ I.powerset, rowEval y ε P I1 * rowEval y ε Q (I \ I1) := by
  have hL : ∑ w : Fin D → ι × Fin D, rconv P Q I w * ∏ c, rowWt y ε I c (w c) =
      ∑ I1 ∈ I.powerset, ∑ w : Fin D → ι × Fin D,
        P I1 w * Q (I \ I1) w * ∏ c, rowWt y ε I c (w c) := by
    simp only [rconv, Finset.sum_mul]
    exact Finset.sum_comm
  unfold rowEval
  rw [hL]
  refine Finset.sum_congr rfl (fun I1 hI1 => ?_)
  have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
  have key := sum_rowsDep_mul (fun z : ι × Fin D => y z.1) ε hε Finset.disjoint_sdiff
    (hP I1) (hQ (I \ I1))
  rw [Finset.union_sdiff_of_subset hsub] at key
  exact key

theorem rowEval_var {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (hε : ∑ z, ε z = 1) (l : ι)
    (I : Finset (Fin D)) :
    rowEval y ε (fun I w => ∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) I w) I =
      if I.card = 1 then y l else 0 := by
  obtain h0 | h1 | h2 : I.card = 0 ∨ I.card = 1 ∨ 2 ≤ I.card := by omega
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [if_neg (show ¬ (∅ : Finset (Fin D)).card = 1 by simp)]
    unfold rowEval
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have hz : ∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) ∅ w = 0 := by
      refine Finset.sum_eq_zero (fun c _ => ?_)
      rw [compI_var_apply]
      unfold compMap
      simp [sqI]
    show (∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) ∅ w) * _ = 0
    rw [hz, zero_mul]
  · obtain ⟨c₀, rfl⟩ := Finset.card_eq_one.mp h1
    rw [if_pos (Finset.card_singleton c₀)]
    have hsplit : ∀ f : Fin D → ℝ, ∏ c, f c = f c₀ * ∏ c ∈ Finset.univ.erase c₀, f c :=
      fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c₀)).symm
    have hR : ∀ w : Fin D → ι × Fin D,
        ∏ c, rowWt y ε {c₀} c (w c) = y (w c₀).1 * ∏ c ∈ Finset.univ.erase c₀, ε (w c) := by
      intro w
      rw [hsplit]
      congr 1
      · rw [rowWt_eq, if_pos (Finset.mem_singleton_self c₀)]
      · refine Finset.prod_congr rfl (fun c hc => ?_)
        rw [rowWt_eq, if_neg (fun h => Finset.ne_of_mem_erase hc (Finset.mem_singleton.mp h))]
    have hH : ∀ w : Fin D → ι × Fin D,
        ∏ c, singH y ε l c₀ c (w c) =
          (if w c₀ = (l, c₀) then y (w c₀).1 else 0) * ∏ c ∈ Finset.univ.erase c₀, ε (w c) := by
      intro w
      rw [hsplit]
      congr 1
      · simp [singH]
      · refine Finset.prod_congr rfl (fun c hc => ?_)
        simp [singH, Finset.ne_of_mem_erase hc]
    have hpt : ∀ w : Fin D → ι × Fin D,
        (∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) {c₀} w) *
          ∏ c, rowWt y ε {c₀} c (w c) = ∏ c, singH y ε l c₀ c (w c) := by
      intro w
      simp only [compI_var_apply]
      rw [sum_compMap_single, hR, hH]
      by_cases hw : w c₀ = (l, c₀) <;> simp [hw]
    unfold rowEval
    refine Eq.trans (Finset.sum_congr rfl (fun w _ => hpt w)) ?_
    refine Eq.trans (Fintype.prod_sum (fun (c : Fin D) (z : ι × Fin D) => singH y ε l c₀ c z)).symm ?_
    have hsum : ∀ c : Fin D, ∑ z : ι × Fin D, singH y ε l c₀ c z =
        if c = c₀ then y l else 1 := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp [singH]
      · simp [singH, hc, hε]
    simp only [hsum]
    simp
  · rw [if_neg (show ¬ I.card = 1 by omega)]
    have hz : ∀ c : Fin D, compMap (Prod.snd : ι × Fin D → Fin D) (sqI.var (l, c)) I = 0 :=
      fun c => compMap_var_eq_zero Prod.snd (l, c) h2
    unfold rowEval
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have hsum : ∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) I w = 0 :=
      Finset.sum_eq_zero (fun c _ => by rw [compI_var_apply, hz c, Pi.zero_apply])
    show (∑ c : Fin D, (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) I w) * _ = 0
    rw [hsum, zero_mul]

theorem rowEval_const {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (hε : ∑ z, ε z = 1) (k : ℝ)
    (I : Finset (Fin D)) :
    rowEval y ε ((compI (Prod.snd : ι × Fin D → Fin D)).const k) I = if I = ∅ then k else 0 := by
  by_cases hI : I = ∅
  · subst hI
    rw [if_pos rfl]
    have hc : ∀ w : Fin D → ι × Fin D,
        compMap (Prod.snd : ι × Fin D → Fin D) (sqI.const k) ∅ w = k := by
      intro w
      unfold compMap
      simp [sqI, SecOn]
    have hw : ∀ w : Fin D → ι × Fin D,
        (compI (Prod.snd : ι × Fin D → Fin D)).const k ∅ w * ∏ c, rowWt y ε ∅ c (w c) =
          k * ∏ c, ε (w c) := by
      intro w
      rw [compI_const_apply, hc w]
      congr 1
    unfold rowEval
    refine Eq.trans (Finset.sum_congr rfl (fun w _ => hw w)) ?_
    rw [← Finset.mul_sum, sum_prod_eps ε hε, mul_one]
  · rw [if_neg hI]
    unfold rowEval
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have h0 : (compI (Prod.snd : ι × Fin D → Fin D)).const k I w = 0 := by
      rw [compI_const_apply]
      exact congrFun (compMap_const_eq_zero Prod.snd k (Finset.nonempty_iff_ne_empty.mpr hI)) w
    rw [h0, zero_mul]

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs
import GwExponent.Algebra.TorusCatOwn

/-!
# Compiling formulas into circuits (package `StrExpr`)

`compileE e gs` appends the gates of `e` to `gs`. Every interpretation reads the formula's value at the returned operand,
and every product gate that was appended comes from a product node `mul e1 e2` of `e` whose operands read `e1`, `e2`.

Proof plan. Induction on `e` (generalising `gs`, `hs`, `t`).
- `compileE_prefix`: direct (`List.append_assoc`).
- `compileE_opd`: var/const: `rfl`. add/mul: the new gate has index `L = r2.1.length`; for `t ≥ L + 1`,
  `I.opd (I.pre (r2.1 ++ [g] ++ hs) t) (.gate L) = I.val … L` (`Interp.opd_pre_gate`), `= I.step (I.pre r2.1 L) g`
  (`val_append_left`/`pre_append_left` from `TorusCatOwn`, `Interp.val_eq_step`); the operands of `g` are read at
  position `L = r2.1.length`, where the IH (with extension `[]` resp. the gates of `e2` as the extension for `e1`) gives
  `evalI e1`, `evalI e2`.
- `compileE_mul`: an index `t` of `(compileE e gs).1` is in `gs`, or in the gates of `e1`, or of `e2`, or is the last
  gate (`List.getElem?_append_left/right`); recurse with the IH; for the last gate of a `mul` node take `e1, e2` and
  `compileE_opd` with `I = suppI` (and `SExpr.evalI suppI e = e.supp`, `supp_evalI`, by induction).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gate list of a sum node: the gates of `e2` after those of `e1`, then the sum gate. -/
private theorem compileE_add_fst (e1 e2 : SExpr ι) (gs : List (Gate ι)) :
    (compileE (.add e1 e2) gs).1 = (compileE e2 (compileE e1 gs).1).1 ++
      [Gate.add (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2] := rfl

/-- Operand of a sum node: the sum gate, which is the last gate of the list. -/
private theorem compileE_add_snd (e1 e2 : SExpr ι) (gs : List (Gate ι)) :
    (compileE (.add e1 e2) gs).2 = .gate (compileE e2 (compileE e1 gs).1).1.length := rfl

/-- Gate list of a product node: the gates of `e2` after those of `e1`, then the product gate. -/
private theorem compileE_mul_fst (e1 e2 : SExpr ι) (gs : List (Gate ι)) :
    (compileE (.mul e1 e2) gs).1 = (compileE e2 (compileE e1 gs).1).1 ++
      [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2] := rfl

/-- Operand of a product node: the product gate, which is the last gate of the list. -/
private theorem compileE_mul_snd (e1 e2 : SExpr ι) (gs : List (Gate ι)) :
    (compileE (.mul e1 e2) gs).2 = .gate (compileE e2 (compileE e1 gs).1).1.length := rfl

/-- The operand of the last gate of `L ++ [g] ++ hs`, read at a position after it, is the step of `g` on `L`. -/
private theorem opd_gate_last {V : Type*} (I : Interp ι V) (L hs : List (Gate ι)) (g : Gate ι) {t : ℕ}
    (ht : L.length < t) :
    I.opd (I.pre (L ++ [g] ++ hs) t) (Opd.gate L.length) = I.step (I.pre L L.length) g := by
  have hlt : L.length < (L ++ [g] ++ hs).length := by simp
  have hg : (L ++ [g] ++ hs)[L.length] = g := by simp
  have hp : I.pre (L ++ [g] ++ hs) L.length = I.pre L L.length := by
    rw [List.append_assoc]
    exact pre_append_left I L _ le_rfl
  rw [Interp.opd_pre_gate, if_pos ht, Interp.val_eq_step I _ hlt, hg, hp]

theorem supp_evalI (e : SExpr ι) : e.evalI suppI = e.supp := by
  induction e with
  | var i => rfl
  | const c => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [SExpr.evalI, SExpr.supp, ih1, ih2]
    rfl
  | mul e1 e2 ih1 ih2 =>
    simp only [SExpr.evalI, SExpr.supp, ih1, ih2]
    rfl

theorem evalR_evalI (y : ι → ℝ) (e : SExpr ι) : e.evalI (realI y) = e.evalR y := by
  induction e with
  | var i => rfl
  | const c => rfl
  | add e1 e2 ih1 ih2 =>
    show e1.evalI (realI y) + e2.evalI (realI y) = e1.evalR y + e2.evalR y
    rw [ih1, ih2]
  | mul e1 e2 ih1 ih2 =>
    show e1.evalI (realI y) * e2.evalI (realI y) = e1.evalR y * e2.evalR y
    rw [ih1, ih2]

theorem compileE_prefix (e : SExpr ι) (gs : List (Gate ι)) : ∃ hs, (compileE e gs).1 = gs ++ hs := by
  induction e generalizing gs with
  | var i => exact ⟨[], by simp [compileE]⟩
  | const c => exact ⟨[], by simp [compileE]⟩
  | add e1 e2 ih1 ih2 =>
    obtain ⟨hs1, h1⟩ := ih1 gs
    obtain ⟨hs2, h2⟩ := ih2 (compileE e1 gs).1
    refine ⟨hs1 ++ hs2 ++ [Gate.add (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2], ?_⟩
    rw [compileE_add_fst, h2, h1]
    simp
  | mul e1 e2 ih1 ih2 =>
    obtain ⟨hs1, h1⟩ := ih1 gs
    obtain ⟨hs2, h2⟩ := ih2 (compileE e1 gs).1
    refine ⟨hs1 ++ hs2 ++ [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2], ?_⟩
    rw [compileE_mul_fst, h2, h1]
    simp

/-- Values of the prefix `L ++ hs` at a position `≤ L.length` do not see the appended gates of `e2`. -/
private theorem pre_add_left {V : Type*} (I : Interp ι V) (e1 e2 : SExpr ι) (gs : List (Gate ι)) (t : ℕ)
    (ht : t ≤ (compileE e1 gs).1.length) :
    I.pre (compileE (.add e1 e2) gs).1 t = I.pre (compileE e1 gs).1 t := by
  obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
  rw [compileE_add_fst, pre_append_left I _ _ (by rw [h2, List.length_append]; omega), h2,
    pre_append_left I _ _ ht]

/-- Values of the prefix of a sum node up to the second summand's gates. -/
private theorem pre_add_right {V : Type*} (I : Interp ι V) (e1 e2 : SExpr ι) (gs : List (Gate ι)) (t : ℕ)
    (ht : t ≤ (compileE e2 (compileE e1 gs).1).1.length) :
    I.pre (compileE (.add e1 e2) gs).1 t = I.pre (compileE e2 (compileE e1 gs).1).1 t := by
  rw [compileE_add_fst, pre_append_left I _ _ ht]

/-- Values of the prefix `L ++ hs` at a position `≤ L.length` do not see the appended gates of `e2`. -/
private theorem pre_mul_left {V : Type*} (I : Interp ι V) (e1 e2 : SExpr ι) (gs : List (Gate ι)) (t : ℕ)
    (ht : t ≤ (compileE e1 gs).1.length) :
    I.pre (compileE (.mul e1 e2) gs).1 t = I.pre (compileE e1 gs).1 t := by
  obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
  rw [compileE_mul_fst, pre_append_left I _ _ (by rw [h2, List.length_append]; omega), h2,
    pre_append_left I _ _ ht]

/-- Values of the prefix of a product node up to the second factor's gates. -/
private theorem pre_mul_right {V : Type*} (I : Interp ι V) (e1 e2 : SExpr ι) (gs : List (Gate ι)) (t : ℕ)
    (ht : t ≤ (compileE e2 (compileE e1 gs).1).1.length) :
    I.pre (compileE (.mul e1 e2) gs).1 t = I.pre (compileE e2 (compileE e1 gs).1).1 t := by
  rw [compileE_mul_fst, pre_append_left I _ _ ht]

theorem compileE_opd {V : Type*} (I : Interp ι V) (e : SExpr ι) (gs hs : List (Gate ι)) (t : ℕ)
    (ht1 : (compileE e gs).1.length ≤ t) (ht2 : t ≤ ((compileE e gs).1 ++ hs).length) :
    I.opd (I.pre ((compileE e gs).1 ++ hs) t) (compileE e gs).2 = e.evalI I := by
  induction e generalizing gs hs t with
  | var i => rfl
  | const c => rfl
  | add e1 e2 ih1 ih2 =>
    obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
    rw [compileE_add_fst] at ht1 ht2 ⊢
    rw [compileE_add_snd, opd_gate_last I _ hs _ (by simp at ht1; omega)]
    have k1 := ih1 gs hs2 (compileE e2 (compileE e1 gs).1).1.length (by simp [h2])
      (by simp [h2])
    rw [← h2] at k1
    have k2 := ih2 (compileE e1 gs).1 [] (compileE e2 (compileE e1 gs).1).1.length le_rfl (by simp)
    simp only [List.append_nil] at k2
    simp only [Interp.step, SExpr.evalI, k1, k2]
  | mul e1 e2 ih1 ih2 =>
    obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
    rw [compileE_mul_fst] at ht1 ht2 ⊢
    rw [compileE_mul_snd, opd_gate_last I _ hs _ (by simp at ht1; omega)]
    have k1 := ih1 gs hs2 (compileE e2 (compileE e1 gs).1).1.length (by simp [h2])
      (by simp [h2])
    rw [← h2] at k1
    have k2 := ih2 (compileE e1 gs).1 [] (compileE e2 (compileE e1 gs).1).1.length le_rfl (by simp)
    simp only [List.append_nil] at k2
    simp only [Interp.step, SExpr.evalI, k1, k2]

theorem compileE_mul (sp : Finset ι → Finset ι) (e : SExpr ι) (he : e.OK sp) (gs : List (Gate ι)) (t : ℕ)
    (a b : Opd ι) (h : (compileE e gs).1[t]? = some (Gate.mul a b)) :
    (gs[t]? = some (Gate.mul a b)) ∨
      ∃ e1 e2 : SExpr ι, (SExpr.mul e1 e2).OK sp ∧
        suppI.opd (suppI.pre (compileE e gs).1 t) a = e1.supp ∧
        suppI.opd (suppI.pre (compileE e gs).1 t) b = e2.supp := by
  induction e generalizing gs t a b with
  | var i => exact Or.inl (by simpa [compileE] using h)
  | const c => exact Or.inl (by simpa [compileE] using h)
  | add e1 e2 ih1 ih2 =>
    obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
    rw [compileE_add_fst] at h
    rcases Nat.lt_or_ge t (compileE e2 (compileE e1 gs).1).1.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at h
      rcases Nat.lt_or_ge t (compileE e1 gs).1.length with hlt1 | hge1
      · have h1 : (compileE e1 gs).1[t]? = some (Gate.mul a b) := by
          rw [h2, List.getElem?_append_left hlt1] at h
          exact h
        rcases ih1 he.1 gs t a b h1 with hg | ⟨e1', e2', hok, ha, hb⟩
        · exact Or.inl hg
        · refine Or.inr ⟨e1', e2', hok, ?_, ?_⟩
          · rw [pre_add_left suppI e1 e2 gs t hlt1.le]
            exact ha
          · rw [pre_add_left suppI e1 e2 gs t hlt1.le]
            exact hb
      · rcases ih2 he.2 (compileE e1 gs).1 t a b h with hg | ⟨e1', e2', hok, ha, hb⟩
        · exfalso
          simp [List.getElem?_eq_none hge1] at hg
        · refine Or.inr ⟨e1', e2', hok, ?_, ?_⟩
          · rw [pre_add_right suppI e1 e2 gs t hlt.le]
            exact ha
          · rw [pre_add_right suppI e1 e2 gs t hlt.le]
            exact hb
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        simp at h
      · rw [List.getElem?_eq_none] at h
        · simp at h
        · simp
          omega
  | mul e1 e2 ih1 ih2 =>
    obtain ⟨hs2, h2⟩ := compileE_prefix e2 (compileE e1 gs).1
    rw [compileE_mul_fst] at h
    rcases Nat.lt_or_ge t (compileE e2 (compileE e1 gs).1).1.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at h
      rcases Nat.lt_or_ge t (compileE e1 gs).1.length with hlt1 | hge1
      · have h1 : (compileE e1 gs).1[t]? = some (Gate.mul a b) := by
          rw [h2, List.getElem?_append_left hlt1] at h
          exact h
        rcases ih1 he.1 gs t a b h1 with hg | ⟨e1', e2', hok, ha, hb⟩
        · exact Or.inl hg
        · refine Or.inr ⟨e1', e2', hok, ?_, ?_⟩
          · rw [pre_mul_left suppI e1 e2 gs t hlt1.le]
            exact ha
          · rw [pre_mul_left suppI e1 e2 gs t hlt1.le]
            exact hb
      · rcases ih2 he.2.1 (compileE e1 gs).1 t a b h with hg | ⟨e1', e2', hok, ha, hb⟩
        · exfalso
          simp [List.getElem?_eq_none hge1] at hg
        · refine Or.inr ⟨e1', e2', hok, ?_, ?_⟩
          · rw [pre_mul_right suppI e1 e2 gs t hlt.le]
            exact ha
          · rw [pre_mul_right suppI e1 e2 gs t hlt.le]
            exact hb
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · -- the index is the product gate itself
        subst heq
        have hg : ((compileE e2 (compileE e1 gs).1).1 ++
            [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2])[
              (compileE e2 (compileE e1 gs).1).1.length]? =
            some (Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2) := by
          simp
        rw [hg] at h
        obtain ⟨rfl, rfl⟩ := Gate.mul.inj (Option.some.inj h)
        have hlist : (compileE (.mul e1 e2) gs).1 =
            (compileE e1 gs).1 ++ (hs2 ++ [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2]) := by
          rw [compileE_mul_fst, h2]
          simp [List.append_assoc]
        refine Or.inr ⟨e1, e2, he, ?_, ?_⟩
        · have k := compileE_opd suppI e1 gs (hs2 ++ [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2])
            (compileE e2 (compileE e1 gs).1).1.length (by simp [h2]) (by simp [h2])
          rw [supp_evalI] at k
          rw [hlist]
          exact k
        · have k := compileE_opd suppI e2 (compileE e1 gs).1
            [Gate.mul (compileE e1 gs).2 (compileE e2 (compileE e1 gs).1).2]
            (compileE e2 (compileE e1 gs).1).1.length le_rfl (by simp)
          rw [supp_evalI] at k
          rw [compileE_mul_fst]
          exact k
      · rw [List.getElem?_eq_none] at h
        · simp at h
        · simp
          omega

end GwExponent.Algebra

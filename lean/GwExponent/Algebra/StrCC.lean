-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrExprOK
import GwExponent.Algebra.StrTrie

/-!
# Membership: colour-coded matched-filter products are structured (package `StrCC`)

SPLIT.md Cor 1 "Scope": `p = ∑_θ w_θ ∏_{c} ℓ_{θ,c}`, `ℓ_{θ,c}` a linear form in the letters of colour class `c`, the
`2^d` factors multiplied along a fixed balanced binary tree over the colours. With colour `c(i) = addr i / 2^e` and
addresses `< 2^(d+e)` the compiled circuit is structured for the trie split of depth `d + e`, and it computes the
intended polynomial.

Proof plan.
- `supp_linE`: `supp (linE a S) ⊆ S.toFinset` (induction on the list); hence `supp (linE a (colourList addr e c)) ⊆
  {i | addr i / 2^e = c}` (`Finset.mem_toList`, `Finset.mem_filter`).
- `supp_prodE`: `∀ i ∈ supp (prodE lin t p), addr i / 2^(e+t) = p` (induction on `t`; `Nat.div_div_eq_div_mul`,
  `pow_succ`, `(2p)/2 = p`, `(2p+1)/2 = p`, `Nat.add_mul_div_left`).
- `cc_ok`: unfold; `sumE` and `.mul (.const _) _` nodes are trivial (empty support of constants); a `prodE` node at level
  `t + 1 ≤ d` and block `p`: `trieSplit_halves addr (s := e + t) (by omega)` with `supp_prodE` for `2p`, `2p+1`; disjointness
  from `2p ≠ 2p + 1`. `linE` nodes `mul (const) (var)` trivial.
- `cc_structured`: `toCirc_structuredSyn (trieSplit_rule addr hinj hlt) _ cc_ok`.
- `prodE_evalR`: `(prodE lin t p).evalR y = ∏_{c ∈ Ico (p 2^t) ((p+1) 2^t)} (lin c).evalR y` (induction on `t`,
  `Finset.prod_Ico_consecutive` at `(2p+1) 2^t`); `linE_evalR`: list sum = `Finset.sum` (`Finset.sum_toList`).
  `cc_eval`: `toCirc_evalR`, induction on `l`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ok_add_iff`: the syntactic condition of a sum node is the conjunction of its operands' conditions. -/
private lemma ok_add_iff (sp : Finset ι → Finset ι) (e1 e2 : SExpr ι) :
    (SExpr.add e1 e2).OK sp ↔ e1.OK sp ∧ e2.OK sp := Iff.rfl

/-- `ok_mul_iff`: unfolding of the syntactic condition of a product node. -/
private lemma ok_mul_iff (sp : Finset ι → Finset ι) (e1 e2 : SExpr ι) :
    (SExpr.mul e1 e2).OK sp ↔ e1.OK sp ∧ e2.OK sp ∧ Disjoint e1.supp e2.supp ∧
      ∀ T1 ⊆ e1.supp, ∀ T2 ⊆ e2.supp, T1.Nonempty → T2.Nonempty → sp (T1 ∪ T2) = T1 := Iff.rfl

/-- The linear form `linE a S` has its letters in the list `S`. -/
private lemma supp_linE (a : ι → ℝ) : ∀ S : List ι, ∀ x ∈ (linE a S).supp, x ∈ S
  | [] => by simp [linE, SExpr.supp]
  | j :: S => by
    intro x hx
    simp [linE, SExpr.supp] at hx
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (supp_linE a S x hx)

/-- Letters of `linE a (colourList addr e c)` have colour `c`. -/
private lemma colour_of_linE (addr : ι → ℕ) (e c : ℕ) (a : ι → ℝ) :
    ∀ x ∈ (linE a (colourList addr e c)).supp, addr x / 2 ^ e = c := by
  intro x hx
  have hx' := supp_linE a _ x hx
  unfold colourList at hx'
  exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx')).2

/-- Letters of `prodE lin t p` lie in the dyadic block `p` of level `e + t`. -/
private lemma supp_prodE (addr : ι → ℕ) (e : ℕ) (lin : ℕ → SExpr ι)
    (hlin : ∀ c, ∀ x ∈ (lin c).supp, addr x / 2 ^ e = c) :
    ∀ t p, ∀ x ∈ (prodE lin t p).supp, addr x / 2 ^ (e + t) = p := by
  intro t
  induction t with
  | zero => intro p x hx; simpa using hlin p x hx
  | succ t ih =>
    intro p x hx
    have hdiv : addr x / 2 ^ (e + (t + 1)) = addr x / 2 ^ (e + t) / 2 := by
      rw [Nat.div_div_eq_div_mul, show e + (t + 1) = e + t + 1 by omega, pow_succ]
    simp only [prodE, SExpr.supp, Finset.mem_union] at hx
    rcases hx with h | h
    · rw [hdiv, ih (2 * p) x h]; omega
    · rw [hdiv, ih (2 * p + 1) x h]; omega

/-- A product tree over the colours of `[0, 2^d)` satisfies the syntactic condition with the trie split. -/
private lemma prodE_OK (addr : ι → ℕ) (d e : ℕ) (lin : ℕ → SExpr ι)
    (hlin : ∀ c, ∀ x ∈ (lin c).supp, addr x / 2 ^ e = c)
    (hOK : ∀ c, (lin c).OK (trieSplit addr (d + e))) :
    ∀ t, t ≤ d → ∀ p, (prodE lin t p).OK (trieSplit addr (d + e)) := by
  intro t
  induction t with
  | zero => intro _ p; exact hOK p
  | succ t ih =>
    intro ht p
    rw [prodE, ok_mul_iff]
    refine ⟨ih (by omega) (2 * p), ih (by omega) (2 * p + 1), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := supp_prodE addr e lin hlin t (2 * p) x hx1
      have h2 := supp_prodE addr e lin hlin t (2 * p + 1) x hx2
      have h3 := h1.symm.trans h2
      omega
    · intro T1 hT1 T2 hT2 hn1 hn2
      exact trieSplit_halves addr (dep := d + e) (s := e + t) (p := p) (by omega)
        (fun i hi => supp_prodE addr e lin hlin t (2 * p) i (hT1 hi))
        (fun i hi => supp_prodE addr e lin hlin t (2 * p + 1) i (hT2 hi)) hn1 hn2

/-- A linear form satisfies the syntactic condition for every split rule. -/
private lemma linE_OK (sp : Finset ι → Finset ι) (a : ι → ℝ) : ∀ S : List ι, (linE a S).OK sp
  | [] => trivial
  | j :: S => by
    rw [linE, ok_add_iff]
    refine ⟨?_, linE_OK sp a S⟩
    rw [ok_mul_iff]
    refine ⟨trivial, trivial, by simp [SExpr.supp], fun T1 hT1 => ?_⟩
    · intro T2 _ h1 _
      have hT : T1 = ∅ := by simpa [SExpr.supp] using hT1
      rw [hT] at h1
      exact absurd h1 Finset.not_nonempty_empty

/-- A constant times a sub-formula satisfies the syntactic condition whenever the sub-formula does. -/
private lemma term_OK (sp : Finset ι → Finset ι) (w : ℝ) (P : SExpr ι) (hP : P.OK sp) :
    (SExpr.mul (.const w) P).OK sp := by
  rw [ok_mul_iff]
  refine ⟨trivial, hP, by simp [SExpr.supp], fun T1 hT1 T2 _ h1 _ => ?_⟩
  have hT : T1 = ∅ := by simpa [SExpr.supp] using hT1
  rw [hT] at h1
  exact absurd h1 Finset.not_nonempty_empty

/-- A sum of formulas satisfies the syntactic condition whenever each summand does. -/
private lemma sumE_OK {Θ : Type*} (sp : Finset ι → Finset ι) (F : Θ → SExpr ι) (hF : ∀ θ, (F θ).OK sp) :
    ∀ l : List Θ, (sumE F l).OK sp := by
  intro l
  induction l with
  | nil => trivial
  | cons θ l ih => rw [sumE, ok_add_iff]; exact ⟨hF θ, ih⟩

/-- Value of a linear form: the list sum of `a i * y i`. -/
private lemma linE_evalR (a y : ι → ℝ) : ∀ S : List ι, (linE a S).evalR y = (S.map (fun i => a i * y i)).sum
  | [] => by simp [linE, SExpr.evalR]
  | j :: S => by
    simp only [linE, SExpr.evalR, List.map_cons, List.sum_cons, linE_evalR a y S]

/-- Value of a colour class: the finset sum over the letters of colour `c`. -/
private lemma linE_colour_evalR (addr : ι → ℕ) (e c : ℕ) (a y : ι → ℝ) :
    (linE a (colourList addr e c)).evalR y = ∑ i ∈ univ.filter (fun i => addr i / 2 ^ e = c), a i * y i := by
  rw [linE_evalR]
  unfold colourList
  rw [Finset.sum_map_toList]

/-- Value of a balanced product tree: the product over the block of colours. -/
private lemma prodE_evalR (lin : ℕ → SExpr ι) (y : ι → ℝ) :
    ∀ t p, (prodE lin t p).evalR y = ∏ c ∈ Ico (p * 2 ^ t) ((p + 1) * 2 ^ t), (lin c).evalR y := by
  intro t
  induction t with
  | zero => intro p; simp [prodE]
  | succ t ih =>
    intro p
    have e1 : p * 2 ^ (t + 1) = 2 * p * 2 ^ t := by rw [pow_succ]; ring
    have e2 : (p + 1) * 2 ^ (t + 1) = (2 * p + 1 + 1) * 2 ^ t := by rw [pow_succ]; ring
    have h1 : 2 * p * 2 ^ t ≤ (2 * p + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * p + 1) * 2 ^ t ≤ (2 * p + 1 + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    simp only [prodE, SExpr.evalR]
    rw [ih (2 * p), ih (2 * p + 1), e1, e2, prod_Ico_consecutive _ h1 h2]

/-- Value of a sum of formulas: the list sum of the values. -/
private lemma sumE_evalR {Θ : Type*} (F : Θ → SExpr ι) (y : ι → ℝ) :
    ∀ l : List Θ, (sumE F l).evalR y = (l.map (fun θ => (F θ).evalR y)).sum := by
  intro l
  induction l with
  | nil => simp [sumE, SExpr.evalR]
  | cons θ l ih => simp only [sumE, SExpr.evalR, List.map_cons, List.sum_cons, ih]

theorem cc_ok {Θ : Type*} (l : List Θ) (wt : Θ → ℝ) (a : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    (ccExpr l wt a addr d e).OK (trieSplit addr (d + e)) := by
  unfold ccExpr
  apply sumE_OK
  intro θ
  apply term_OK
  exact prodE_OK addr d e _ (fun c => colour_of_linE addr e c (a θ))
    (fun c => linE_OK _ (a θ) _) d le_rfl 0

theorem cc_structured {Θ : Type*} (l : List Θ) (wt : Θ → ℝ) (a : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ)
    (hinj : Function.Injective addr) (hlt : ∀ i, addr i < 2 ^ (d + e)) :
    StructuredSyn (ccExpr l wt a addr d e).toCirc (trieSplit addr (d + e)) := by
  exact toCirc_structuredSyn (trieSplit_rule addr hinj hlt) _ (cc_ok l wt a addr d e)

theorem cc_eval {Θ : Type*} (l : List Θ) (wt : Θ → ℝ) (a : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) (y : ι → ℝ) :
    evalR (ccExpr l wt a addr d e).toCirc y =
      (l.map (fun θ => wt θ * ∏ c ∈ range (2 ^ d),
        ∑ i ∈ univ.filter (fun i => addr i / 2 ^ e = c), a θ i * y i)).sum := by
  rw [toCirc_evalR]
  unfold ccExpr
  rw [sumE_evalR]
  congr 1
  apply List.map_congr_left
  intro θ _
  simp only [SExpr.evalR, prodE_evalR, zero_mul, zero_add, one_mul, ← Finset.range_eq_Ico]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  exact linE_colour_evalR addr e c (a θ) y

end GwExponent.Algebra

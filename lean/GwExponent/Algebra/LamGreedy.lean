-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamProjRank
import GwExponent.Algebra.LamProjFix
import GwExponent.Algebra.LamProjPyth
import GwExponent.Algebra.LamProjPreserve

/-!
# Greedy orthogonal re-decomposition along nest-ordered sides (package `LamGreedy`, part Lam; core of Thm L)

Statement. Let `X : Fin K → Finset κ` be `NestOrdered` and `CutRankLE (X k) R (Ts k)` for all `k`. Then there are `Ts'` with
`∑_k Ts' k = ∑_k Ts k`, `CutRankLE (X k) R (Ts' k)` for all `k`, and `∑_k tNormSq (Ts' k) = tNormSq (∑_k Ts k)`.
No norm assumption on the `Ts k`; repeated sides are allowed.

Proof plan. `induction K` with the statement generalised over `X`, `Ts` (`∀ X Ts, ...`).
* `K = 0`: `Ts' = 0`-family (`Fin.elim0`); both sums are `0` (`Finset.univ_eq_empty`, `tNormSq` of `0` is `0`).
* `K + 1`: let `g = ∑_k Ts k`. `exists_projX_fix (X 0) (hT 0)` gives `e` (`OrthoZ`) with `projX (X 0) e (Ts 0) = Ts 0`.
  Tail terms `Tt l := Ts l.succ - projX (X 0) e (Ts l.succ)` on sides `X ∘ Fin.succ`:
  - rank: `cutRank_sub_projX (hnest 0 l.succ (Fin.succ_pos l)) e (hT l.succ)`;
  - `NestOrdered (X ∘ Fin.succ)`: from `hnest` and `Fin.succ_lt_succ_iff`;
  - `∑_l Tt l = g - projX (X 0) e g`: `Fin.sum_univ_succ`, `projX_sum`, `projX_sub`, and `Ts 0 - projX (X 0) e (Ts 0) = 0`.
  IH on `Tt` gives `Tt'`. Put `Ts' := Fin.cons (projX (X 0) e g) Tt'`.
  - sum: `Fin.sum_univ_succ`, `Fin.cons_zero`, `Fin.cons_succ`; `projX g + (g - projX g) = g` (`add_sub_cancel`);
  - ranks: `k = 0` by `cutRank_projX`, `k = l.succ` from the IH (`Fin.cases`);
  - norms: `tNormSq (projX g) + ∑ tNormSq (Tt' l) = tNormSq (projX g) + tNormSq (g - projX g) = tNormSq g`
    (`tNormSq_projX_pyth (X 0) he g`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Sum of the tail after the greedy step: `∑_l (T_{l+1} - Π T_{l+1}) = g - Π g` when `Π T_0 = T_0`
and `g = ∑_k T_k`. Here `Π` is `projX (X 0) e`. -/
private theorem tail_sum_eq {R K : ℕ} (X : Fin (K + 1) → Finset κ) {e : Fin R → (SideA (X 0) → ι) → ℝ}
    (Ts : Fin (K + 1) → (κ → ι) → ℝ) (hfix : projX (X 0) e (Ts 0) = Ts 0) :
    ∑ l : Fin K, (Ts l.succ - projX (X 0) e (Ts l.succ)) = ∑ k, Ts k - projX (X 0) e (∑ k, Ts k) := by
  have h1 : ∑ l : Fin K, Ts l.succ = ∑ k, Ts k - Ts 0 := by
    rw [Fin.sum_univ_succ Ts]
    abel
  rw [Finset.sum_sub_distrib, ← projX_sum, h1, projX_sub, hfix]
  abel

/-- Sum over `Fin (n + 1)` of a `Fin.cons`-built family: the head plus the tail sum. -/
private theorem sum_cons_eq {K : ℕ} {β : Type*} [AddCommMonoid β] (a : β) (b : Fin K → β) :
    ∑ k : Fin (K + 1), (Fin.cons a b : Fin (K + 1) → β) k = a + ∑ l, b l := by
  rw [Fin.sum_univ_succ]
  simp

/-- Induction step data, generalised over the sides: `K = 0` and `K + 1` cases of `lam_greedy`. -/
private theorem lam_greedy_aux {R : ℕ} (K : ℕ) : ∀ (X : Fin K → Finset κ), NestOrdered X →
    ∀ Ts : Fin K → (κ → ι) → ℝ, (∀ k, CutRankLE (X k) R (Ts k)) →
    ∃ Ts' : Fin K → (κ → ι) → ℝ, ∑ k, Ts' k = ∑ k, Ts k ∧ (∀ k, CutRankLE (X k) R (Ts' k)) ∧
      ∑ k, tNormSq (Ts' k) = tNormSq (∑ k, Ts k) := by
  induction K with
  | zero =>
    intro X _ Ts _
    refine ⟨fun k => k.elim0, ?_, fun k => k.elim0, ?_⟩
    · simp
    · simp [tNormSq]
  | succ K ih =>
    intro X hnest Ts hT
    -- greedy step: orthonormal-or-zero `e` with `Π Ts 0 = Ts 0` on the side `X 0`
    obtain ⟨e, he, hfix⟩ := exists_projX_fix (X 0) (hT 0)
    -- the tail sides keep the nest order
    have hnest' : NestOrdered (fun l : Fin K => X l.succ) := by
      intro k l hkl
      exact hnest k.succ l.succ (Fin.succ_lt_succ_iff.mpr hkl)
    -- tail terms keep their cut rank on their own sides
    have hT' : ∀ l : Fin K, CutRankLE (X l.succ) R (Ts l.succ - projX (X 0) e (Ts l.succ)) :=
      fun l => cutRank_sub_projX (hnest 0 l.succ (Fin.succ_pos l)) e (hT l.succ)
    obtain ⟨Tt', hsum', hrank', hnorm'⟩ := ih (fun l => X l.succ) hnest'
      (fun l => Ts l.succ - projX (X 0) e (Ts l.succ)) hT'
    have hTsum := tail_sum_eq X Ts hfix
    refine ⟨Fin.cons (projX (X 0) e (∑ k, Ts k)) Tt', ?_, ?_, ?_⟩
    · -- the sum is preserved
      rw [sum_cons_eq]
      have hs : ∑ l, Tt' l = ∑ k, Ts k - projX (X 0) e (∑ k, Ts k) := hsum'.trans hTsum
      rw [hs]
      abel
    · -- ranks: the head by `cutRank_projX`, the tail by the induction hypothesis
      intro k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cons_zero]
        exact cutRank_projX (X 0) e _
      · simp only [Fin.cons_succ]
        exact hrank' l
    · -- norms: Pythagoras for the head, then the induction hypothesis on the tail
      have hc : ∑ k : Fin (K + 1), tNormSq ((Fin.cons (projX (X 0) e (∑ k, Ts k)) Tt' :
            Fin (K + 1) → (κ → ι) → ℝ) k) =
          tNormSq (projX (X 0) e (∑ k, Ts k)) + ∑ l, tNormSq (Tt' l) := by
        rw [Fin.sum_univ_succ]
        simp
      have hn : ∑ l, tNormSq (Tt' l) = tNormSq (∑ k, Ts k - projX (X 0) e (∑ k, Ts k)) :=
        hnorm'.trans (congrArg tNormSq hTsum)
      rw [hc, hn]
      exact (tNormSq_projX_pyth (X 0) he _).symm

theorem lam_greedy {R K : ℕ} (X : Fin K → Finset κ) (hnest : NestOrdered X)
    (Ts : Fin K → (κ → ι) → ℝ) (hT : ∀ k, CutRankLE (X k) R (Ts k)) :
    ∃ Ts' : Fin K → (κ → ι) → ℝ, ∑ k, Ts' k = ∑ k, Ts k ∧ (∀ k, CutRankLE (X k) R (Ts' k)) ∧
      ∑ k, tNormSq (Ts' k) = tNormSq (∑ k, Ts k) := by
  exact lam_greedy_aux K X hnest Ts hT

end GwExponent.Algebra

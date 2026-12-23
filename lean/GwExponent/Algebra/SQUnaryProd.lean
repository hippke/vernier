-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Model (a) and the product model agree on unary queries (package `SQUnaryProd`)

Source: SQ.md sect. 1.1 (a): "For a unary query φ : Z → [0,1], E_{D_θ} φ = E_θ P_φ with P_φ(X) := (1/n) ∑_l φ(l, X_l),
the empirical mean of φ over the actual data set. So model (a) and the product model agree on every unary query."

Statements.
* `mlExt_uStat`: `mlExt (uStat φ) y = uMean y φ` for every `y : L × Fin 2 → ℝ` (polynomial identity; for `|y| ≤ 1`
  the left side is `E_y P_φ` in the product model).
* `shift_uStat`: `shift μ (uStat φ) θ = uShiftSum (μ θ) φ / n`.

Proof plan.
* `mlExt_uStat`: `mlExt f y = ∑_x prodLaw y x f x`; linearity in `f` (`Finset.sum_div`, `Finset.mul_sum`,
  `Finset.sum_comm`) reduces to the marginal identity, for fixed `l`,
  `∑_x prodLaw y x · ψ (fun b => x (l, b)) = ∑_s prodLaw (fun b => y (l, b)) s · ψ s`.
  Proof of the marginal identity: reindex `x` by `Equiv.curry`-type equivalence `(L × Fin 2 → Bool) ≃ (L → Fin 2 → Bool)`
  (`Equiv.curry`), `prodLaw y x = ∏_{l'} prodLaw (y (l', ·)) (x l')` (`Fintype.prod_prod_type`), then
  `Fintype.sum_pow`/`Finset.prod_univ_sum` style factorisation: `∑_{X} ∏_{l'} F_{l'}(X l') = ∏_{l'} ∑_s F_{l'} s`
  (`Finset.prod_univ_sum` / `Fintype.prod_sum` read backwards), with `F_l = prodLaw · ψ` at `l` and `F_{l'} = prodLaw` for
  `l' ≠ l`, whose sums are `1` (copy `prodLaw_sum'` from Streaming/Truncate.lean, private there).
  Use `Finset.prod_eq_single`/`Finset.mul_prod_erase` to isolate `l`.
* `shift_uStat`: unfold `shift`, `mlExt_uStat` twice (at `μ θ` and `0`), `uMean`, `uShiftSum`, `Finset.sum_sub_distrib`,
  `sub_div`; note `(fun b => (0 : L × Fin 2 → ℝ) (l, b)) = 0` (`rfl`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] [DecidableEq L] {Θ : Type*} [Fintype Θ]

/-- Sign weights of a coordinate sum to one. -/
private lemma sum_sgnWeight (a : ℝ) : ∑ c : Bool, (1 + a * sgn c) / 2 = 1 := by
  simp [sgn]
  ring

/-- Marginal of a product law on one block: `∑_x P_y(x) 1[x_l = s] = P_{y_l}(s)`. -/
private lemma prodLaw_block_ind (y : L × Fin 2 → ℝ) (l : L) (s : Fin 2 → Bool) :
    ∑ x : L × Fin 2 → Bool, prodLaw y x * (if (fun b => x (l, b)) = s then 1 else 0)
      = prodLaw (fun b => y (l, b)) s := by
  have hprod : ∏ j, ∑ c : Bool, (1 + y j * sgn c) / 2 *
      (if j.1 = l then (if c = s j.2 then (1 : ℝ) else 0) else 1)
      = ∑ x : L × Fin 2 → Bool, ∏ j, (1 + y j * sgn (x j)) / 2 *
      (if j.1 = l then (if x j = s j.2 then (1 : ℝ) else 0) else 1) :=
    Fintype.prod_sum (fun j c => (1 + y j * sgn c) / 2 *
      (if j.1 = l then (if c = s j.2 then (1 : ℝ) else 0) else 1))
  have hsum : ∀ j : L × Fin 2, ∑ c : Bool, (1 + y j * sgn c) / 2 *
      (if j.1 = l then (if c = s j.2 then (1 : ℝ) else 0) else 1)
      = if j.1 = l then (1 + y j * sgn (s j.2)) / 2 else 1 := by
    intro j
    by_cases hj : j.1 = l
    · simp [hj, mul_ite, Finset.sum_ite_eq']
    · simp only [if_neg hj, mul_one]
      exact sum_sgnWeight _
  have hL : ∏ j, ∑ c : Bool, (1 + y j * sgn c) / 2 *
      (if j.1 = l then (if c = s j.2 then (1 : ℝ) else 0) else 1)
      = prodLaw (fun b => y (l, b)) s := by
    simp only [hsum]
    rw [Fintype.prod_prod_type, Finset.prod_eq_single l]
    · simp [prodLaw]
    · intro a _ ha
      simp [ha]
    · simp
  have hpt : ∀ x : L × Fin 2 → Bool, ∏ j, (1 + y j * sgn (x j)) / 2 *
      (if j.1 = l then (if x j = s j.2 then (1 : ℝ) else 0) else 1)
      = prodLaw y x * (if (fun b => x (l, b)) = s then 1 else 0) := by
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type, Finset.prod_eq_single l]
    · simp [funext_iff, Finset.prod_boole]
    · intro a _ ha
      simp [ha]
    · simp
  calc ∑ x : L × Fin 2 → Bool, prodLaw y x * (if (fun b => x (l, b)) = s then 1 else 0)
      = ∑ x : L × Fin 2 → Bool, ∏ j, (1 + y j * sgn (x j)) / 2 *
          (if j.1 = l then (if x j = s j.2 then (1 : ℝ) else 0) else 1) :=
        Finset.sum_congr rfl (fun x _ => (hpt x).symm)
    _ = ∏ j, ∑ c : Bool, (1 + y j * sgn c) / 2 *
          (if j.1 = l then (if c = s j.2 then (1 : ℝ) else 0) else 1) := hprod.symm
    _ = prodLaw (fun b => y (l, b)) s := hL

/-- Marginal of a unary test on one block: `∑_x P_y(x) ψ(x_l) = ∑_s P_{y_l}(s) ψ(s)`. -/
private lemma sum_block_test (y : L × Fin 2 → ℝ) (l : L) (ψ : (Fin 2 → Bool) → ℝ) :
    ∑ x : L × Fin 2 → Bool, prodLaw y x * ψ (fun b => x (l, b))
      = ∑ s : Fin 2 → Bool, prodLaw (fun b => y (l, b)) s * ψ s := by
  calc ∑ x : L × Fin 2 → Bool, prodLaw y x * ψ (fun b => x (l, b))
      = ∑ x : L × Fin 2 → Bool, ∑ s : Fin 2 → Bool,
          prodLaw y x * (if (fun b => x (l, b)) = s then ψ s else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Fintype.sum_eq_single (fun b => x (l, b))]
        · simp
        · intro s hs
          simp [Ne.symm hs]
    _ = ∑ s : Fin 2 → Bool, ∑ x : L × Fin 2 → Bool,
          prodLaw y x * (if (fun b => x (l, b)) = s then ψ s else 0) := Finset.sum_comm
    _ = ∑ s : Fin 2 → Bool, ψ s * prodLaw (fun b => y (l, b)) s := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have h : ∀ x : L × Fin 2 → Bool, prodLaw y x * (if (fun b => x (l, b)) = s then ψ s else 0)
            = ψ s * (prodLaw y x * (if (fun b => x (l, b)) = s then 1 else 0)) := by
          intro x
          split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.mul_sum, prodLaw_block_ind]
    _ = ∑ s : Fin 2 → Bool, prodLaw (fun b => y (l, b)) s * ψ s :=
        Finset.sum_congr rfl (fun s _ => mul_comm _ _)

theorem mlExt_uStat (φ : L → (Fin 2 → Bool) → ℝ) (y : L × Fin 2 → ℝ) :
    mlExt (uStat φ) y = uMean y φ := by
  rw [uMean]
  calc mlExt (uStat φ) y = ∑ x : L × Fin 2 → Bool, prodLaw y x * uStat φ x := rfl
    _ = ∑ x : L × Fin 2 → Bool, (∑ l, prodLaw y x * φ l (fun b => x (l, b))) / Fintype.card L :=
        Finset.sum_congr rfl (fun x _ => by
          unfold uStat
          rw [mul_div_assoc', Finset.mul_sum])
    _ = (∑ x : L × Fin 2 → Bool, ∑ l, prodLaw y x * φ l (fun b => x (l, b))) / Fintype.card L := by
        rw [Finset.sum_div]
    _ = (∑ l, ∑ x : L × Fin 2 → Bool, prodLaw y x * φ l (fun b => x (l, b))) / Fintype.card L := by
        rw [Finset.sum_comm]
    _ = (∑ l, mlExt (φ l) (fun b => y (l, b))) / Fintype.card L := by
        congr 1
        exact Finset.sum_congr rfl (fun l _ => sum_block_test y l (φ l))

theorem shift_uStat (μ : Θ → L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ) (θ : Θ) :
    shift μ (uStat φ) θ = uShiftSum (μ θ) φ / Fintype.card L := by
  unfold shift uShiftSum
  rw [mlExt_uStat φ (μ θ), mlExt_uStat φ 0, uMean, uMean, ← sub_div, Finset.sum_sub_distrib]
  rfl

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbSqInt
import GwPaper.IbChiTail

/-!
# IbSqTail: tail bound of the truncated second moment, `ibSqInt λ t ≤ sqUp λ t J` (package)

For `n` with `0 ≤ t ≤ n + 3` (`x = t/2`): `1 - chiSf (n+1) t ≤ 2 e^{-x} x^{n+2}/(n+2)!` (`ib_one_sub_chiSf_le`, `m = n+1`)
and `cSq n ≤ 4^{n+1}/(n!(n+2)!)` (`ib_cSq_le`) give
`ibSqTerm λ t n ≤ 4^{n+1}/(n!(n+2)!) · (λ/2)ⁿ (n+1)! · 2 e^{-x} xⁿ x²/(n+2)!
 = 8 e^{-x} x² (λt)ⁿ (n+1)/((n+2)!)² ≤ 8 e^{-x} x² ibSqB λ t n` (`(n+1)(n+1)! ≤ (n+2)!`).
`ibSqB (n+1) = ibSqB n · λt/((n+2)(n+3))`, ratio `≤ ρ = λt/((J+2)(J+3)) < 1` for `n ≥ J`, so the geometric tail
(`ib_tsum_le_of_dom`) gives exactly the tail term of `sqUp`.
* `ib_ibSqB_nonneg`, `ib_ibSqB_succ`, `ib_ibSqB_ratio`, `ib_ibSqTerm_le`, `ib_sqInt_le'` (= `IbMain.ib_sqInt_le`).

## Proof plan
1. `ib_ibSqB_nonneg`: `unfold ibSqB; positivity` (needs `0 ≤ λt`).
2. `ib_ibSqB_succ`: `unfold ibSqB`; `pow_succ`; `Nat.factorial_succ` for `(n+2)! = (n+2)(n+1)!` and `(n+3)! = (n+3)(n+2)!`;
   `push_cast`; `field_simp`; `ring`.
3. `ib_ibSqB_ratio`: `rw [ib_ibSqB_succ, mul_comm]`; `mul_le_mul_of_nonneg_right _ (ib_ibSqB_nonneg ..)`;
   `div_le_div_of_nonneg_left (mul_nonneg hlam ht) (by positivity)` with `(J+2)(J+3) ≤ (n+2)(n+3)` (`Nat.cast_le.2`, `nlinarith`).
4. `ib_ibSqTerm_le`: `unfold ibSqTerm ibSqB`. Bound the factors: `ib_cSq_le n` (`gcongr`, all other factors `≥ 0`) and
   `ib_one_sub_chiSf_le (n+1) ht (by push_cast; linarith)`. Then a pure algebra inequality:
   `4^{n+1}/(n!(n+2)!) · (λ/2)ⁿ · (n+1)! · (2 e^{-x} x^{n+2}/(n+2)!) ≤ 8 e^{-x} x² (λt)ⁿ/((n+1)!(n+2)!)`.
   Rewrite `(n+1)! = (n+1) n!`, `(n+2)! = (n+2)(n+1)!` (`Nat.factorial_succ`, `push_cast`), `x^{n+2} = xⁿ x²`,
   `4^{n+1} (λ/2)ⁿ xⁿ = 4 (λt)ⁿ` (`← mul_pow`, `ring_nf` with `x = t/2`); the remaining inequality is
   `(n+1)/((n+2)!) ≤ 1/((n+1)!)`, i.e. `(n+1)(n+1)! ≤ (n+2)(n+1)!`: `div_le_div_iff₀`, `nlinarith`/`gcongr`.
   (If the direct `gcongr` chain is awkward: prove the algebra step as a separate `have` with all factorials as positive
   real variables `a = n!`, `b = (n+1)! = (n+1) a`, `c = (n+2)! = (n+2) b`, then `field_simp; ring_nf; nlinarith`.)
5. `ib_sqInt_le'` (this script was checked against the sorried lemmas; it compiles):
   ```
   rw [ib_sqInt_series lam ht, ib_sqUp_eq]
   refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
   have hl : (0:ℝ) ≤ lam := lam.2
   have hC : 0 ≤ 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 := by positivity
   refine ib_tsum_le_of_dom (g := fun n => 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * ibSqB lam t n)
     (ib_ibSqTerm_nonneg hl ht) (ib_summable_ibSqTerm hl ht) ?_ (by positivity) ?_ ?_
   · intro n hn
     exact ib_ibSqTerm_le hl ht (by have := (Nat.cast_le (α := ℝ)).2 hn; linarith)
   · rw [div_lt_one (by positivity)]; exact hJ
   · intro n hn
     have := mul_le_mul_of_nonneg_left (ib_ibSqB_ratio hl ht J n hn) hC
     linarith [this]
   ```
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_ibSqB_nonneg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ ibSqB lam t n := by
  unfold ibSqB
  have := mul_nonneg hlam ht
  positivity

theorem ib_ibSqB_succ (lam t : ℝ) (n : ℕ) :
    ibSqB lam t (n + 1) = ibSqB lam t n * (lam * t / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  unfold ibSqB
  have f1 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((n + 1 + 2).factorial : ℝ) = ((n : ℝ) + 3) * ((n + 2).factorial : ℝ) := by
    rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
  have f3 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
  rw [f1, f2, pow_succ, f3]
  have h1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  field_simp

theorem ib_ibSqB_ratio {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (J : ℕ) :
    ∀ n, J ≤ n → ibSqB lam t (n + 1) ≤ lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3)) * ibSqB lam t n := by
  intro n hn
  rw [ib_ibSqB_succ, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (ib_ibSqB_nonneg hlam ht n)
  have hJn : (J : ℝ) ≤ n := Nat.cast_le.2 hn
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine div_le_div_of_nonneg_left (mul_nonneg hlam ht) (by positivity) ?_
  nlinarith

theorem ib_ibSqTerm_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) {n : ℕ} (htn : t ≤ (n : ℝ) + 3) :
    ibSqTerm lam t n ≤ 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * ibSqB lam t n := by
  have hc := ib_cSq_le n
  have hs := ib_one_sub_chiSf_le (n + 1) ht (by push_cast; linarith)
  have hs0 := sub_nonneg.2 (GwQ1.chiSf_le_one (n + 1) ht)
  have hcs0 := ib_cSq_nonneg n
  unfold ibSqTerm ibSqB
  have hfac : (0 : ℝ) ≤ (lam / 2) ^ n * ((n + 1).factorial : ℝ) := by positivity
  calc cSq n * (lam / 2) ^ n * ((n + 1).factorial : ℝ) * (1 - GwQ1.chiSf (n + 1) t)
      ≤ ((4 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 2).factorial : ℝ))) * (lam / 2) ^ n *
        ((n + 1).factorial : ℝ) *
        (2 * Real.exp (-(t / 2)) * ((t / 2) ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ))) := by
        gcongr
    _ ≤ _ := by
        have hP : (4 : ℝ) ^ (n + 1) * (lam / 2) ^ n * (t / 2) ^ n = 4 * (lam * t) ^ n := by
          have h4 : (4 : ℝ) * (lam / 2) * (t / 2) = lam * t := by ring
          calc (4 : ℝ) ^ (n + 1) * (lam / 2) ^ n * (t / 2) ^ n
              = 4 * (4 * (lam / 2) * (t / 2)) ^ n := by rw [mul_pow, mul_pow, pow_succ]; ring
            _ = _ := by rw [h4]
        have e1 : (n + 1 + 1).factorial = (n + 2).factorial := rfl
        have e2 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have e3 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
          rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
        have hx : (t / 2) ^ (n + 1 + 1) = (t / 2) ^ n * (t / 2) ^ 2 := by ring
        rw [e1, hx]
        have ha : (0 : ℝ) < (n.factorial : ℝ) := by positivity
        have hb : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
        have hc' : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
        generalize ((n + 1).factorial : ℝ) = b at *
        generalize ((n + 2).factorial : ℝ) = c at *
        generalize (n.factorial : ℝ) = a at *
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hE : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
        have hX : 0 ≤ (t / 2) ^ 2 := by positivity
        have hQ : 0 ≤ (lam * t) ^ n := by have := mul_nonneg hlam ht; positivity
        have hnn : 0 ≤ 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ n := by positivity
        have hl : (4 : ℝ) ^ (n + 1) / (a * c) * (lam / 2) ^ n * b *
            (2 * Real.exp (-(t / 2)) * ((t / 2) ^ n * (t / 2) ^ 2 / c)) =
            8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ n * (b / (a * c * c)) := by
          calc _ = ((4 : ℝ) ^ (n + 1) * (lam / 2) ^ n * (t / 2) ^ n) *
                (2 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * b / (a * c * c)) := by ring
            _ = _ := by rw [hP]; ring
        have hr : 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * ((lam * t) ^ n / (b * c)) =
            8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ n * (1 / (b * c)) := by ring
        rw [hl, hr]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hbc : b * b ≤ a * c := by
          rw [e3, e2]
          nlinarith [mul_pos ha ha, mul_nonneg hn (mul_pos ha ha).le]
        nlinarith [hbc]

theorem ib_sqInt_le' (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) (htJ : t ≤ (J : ℝ) + 3)
    (hJ : (lam : ℝ) * t < ((J : ℝ) + 2) * ((J : ℝ) + 3)) :
    ibSqInt lam t ≤ sqUp lam t J := by
  rw [ib_sqInt_series lam ht, ib_sqUp_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hl : (0:ℝ) ≤ lam := lam.2
  have hC : 0 ≤ 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 := by positivity
  refine ib_tsum_le_of_dom (g := fun n => 8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * ibSqB lam t n)
    (ib_ibSqTerm_nonneg hl ht) (ib_summable_ibSqTerm hl ht) ?_ (by positivity) ?_ ?_
  · intro n hn
    exact ib_ibSqTerm_le hl ht (by have := (Nat.cast_le (α := ℝ)).2 hn; linarith)
  · rw [div_lt_one (by positivity)]; exact hJ
  · intro n hn
    have := mul_le_mul_of_nonneg_left (ib_ibSqB_ratio hl ht J n hn) hC
    linarith [this]

end GwPaper.Ik

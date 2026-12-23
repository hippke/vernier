-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Chi-square of finite product sign laws (package `YoFinChi`, part Yo)

Statements. For sign means `b` with `|bⱼ| < 1` and any `a`:
* `prodLaw b x > 0` for every `x`;
* `∑ₓ prodLaw a x ² / prodLaw b x = chiProd a b = ∏ⱼ (1 + (aⱼ - bⱼ)²/(1 - bⱼ²))` (so `χ²(prodLaw a ‖ prodLaw b) =
  chiProd a b - 1`); `∑ₓ prodLaw a x = 1`.

Proof plan.
* Positivity: `unfold prodLaw`; `Finset.prod_pos`; `1 + bⱼ sgn xⱼ > 0` from `|bⱼ| < 1` (`cases x j <;> simp [sgn]`,
  `abs_lt`).
* Identity: `prodLaw a x ^ 2 / prodLaw b x = ∏ⱼ ((1 + aⱼ s)/2)² / ((1 + bⱼ s)/2)` (`Finset.prod_pow`,
  `Finset.prod_div_distrib`), then `Fintype.prod_sum` read right to left (`κ j = Bool`); one factor:
  `∑_{s = ±1} ((1+a s)/2)²/((1+b s)/2) = 1 + (a-b)²/(1-b²)` (`Fintype.sum_bool`, `simp [sgn]`, `field_simp`
  with `1 + b ≠ 0`, `1 - b ≠ 0`, `1 - b² ≠ 0`, `ring`).
* Mass: `Fintype.prod_sum` with factor `∑_s (1 + a s)/2 = 1` (or reuse `prodLaw_sum_one` in
  `SpreadCriteria.lean`, not imported here to keep the dependency small).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One factor of a sign law is positive when `|b| < 1`: `1 + b s > 0` for `s = ±1`. -/
private lemma yo_sign_factor_pos (b : ℝ) (hb : |b| < 1) (s : Bool) : 0 < 1 + b * sgn s := by
  have h := abs_lt.mp hb
  cases s <;> simp [sgn] <;> linarith [h.1, h.2]

/-- Positivity of the product sign law `prodLaw b x` when `|bⱼ| < 1`. -/
theorem yo_prodLaw_pos (b : ι → ℝ) (hb : ∀ j, |b j| < 1) (x : ι → Bool) : 0 < prodLaw b x := by
  unfold prodLaw
  apply Finset.prod_pos
  intro j _
  exact div_pos (yo_sign_factor_pos (b j) (hb j) (x j)) (by norm_num)

/-- Mass one of the product sign law: `∑ₓ prodLaw a x = 1`. -/
theorem yo_prodLaw_sum (a : ι → ℝ) : ∑ x, prodLaw a x = 1 := by
  have h1 : ∀ j : ι, ∑ s : Bool, (1 + a j * sgn s) / 2 = 1 := by
    intro j
    rw [Fintype.sum_bool]
    norm_num [sgn] <;> ring
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j s => (1 + a j * sgn s) / 2)
  simp only [h1, Finset.prod_const_one, Fintype.piFinset_univ] at h2
  unfold prodLaw
  exact h2.symm

/-- One coordinate of the chi-square identity:
`∑_s ((1 + a s)/2)² / ((1 + b s)/2) = 1 + (a - b)²/(1 - b²)` for `|b| < 1`. -/
private lemma yo_chi_factor (a b : ℝ) (hb : |b| < 1) :
    ∑ s : Bool, ((1 + a * sgn s) / 2) ^ 2 / ((1 + b * sgn s) / 2) = 1 + (a - b) ^ 2 / (1 - b ^ 2) := by
  have hp : 0 < 1 + b := by linarith [(abs_lt.mp hb).1]
  have hm : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
  have hq : 1 - b ^ 2 ≠ 0 := by nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  have hp' : 1 + b ≠ 0 := hp.ne'
  have hm' : 1 - b ≠ 0 := hm.ne'
  rw [Fintype.sum_bool]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  have e1 : (1 + b * -1) = 1 - b := by ring
  rw [e1]
  have hq2 : (1 - b ^ 2) = (1 + b) * (1 - b) := by ring
  rw [hq2]
  field_simp
  ring

/-- Chi-square identity for product sign laws:
`∑ₓ prodLaw a x² / prodLaw b x = ∏ⱼ (1 + (aⱼ - bⱼ)²/(1 - bⱼ²)) = chiProd a b`. -/
theorem yo_prodLaw_chi (a b : ι → ℝ) (hb : ∀ j, |b j| < 1) :
    ∑ x, prodLaw a x ^ 2 / prodLaw b x = chiProd a b := by
  have hfac : ∀ x : ι → Bool, prodLaw a x ^ 2 / prodLaw b x
      = ∏ j, ((1 + a j * sgn (x j)) / 2) ^ 2 / ((1 + b j * sgn (x j)) / 2) := by
    intro x
    unfold prodLaw
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hsum := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j s => ((1 + a j * sgn s) / 2) ^ 2 / ((1 + b j * sgn s) / 2))
  simp only [Fintype.piFinset_univ] at hsum
  rw [Finset.sum_congr rfl (fun x _ => hfac x), ← hsum]
  unfold chiProd
  apply Finset.prod_congr rfl
  intro j _
  exact yo_chi_factor (a j) (b j) (hb j)

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CutWalshMul

/-!
# Walsh degree bounds and linearity of `degPart` (package `CircBDeg`)

`DegLE f d` (Walsh degree `≤ d`) is closed under sums, scalar multiples and products (degrees add);
`sgn x_i` has degree `1`; a product of `k` coordinate signs has degree `≤ k`; the cube function of a polynomial `q`
(`x ↦ q(sgn x)`) has degree `≤ totalDegree q`. `degPart` is linear in the function and vanishes above the degree.
Source: CANCEL.md sect. 3, Thm B ("`φ_i` lies in the span of the `α_r`, so it has degree `≤ |A_κ|`") and the step
"`F_j = 0` for `j > D_max`".

Proof plan.
1. Linearity: `degPart_add`, `degPart_smul`, `degPart_sum` from `walsh_add`, `walsh_smul`, `walsh_sum`
   (ValWalshOrth), `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_comm`.
2. `degLE_add`, `degLE_smul`, `degLE_sum`, `degLE_mono`: the same three Walsh lemmas.
3. `degLE_const`: `walsh_const` (only `S = ∅`). `degLE_sgn`: `sgn (x i) = chi {i} x`, `walsh_chi`.
4. `degLE_mul`: `walsh_mul` (CutWalshMul); a nonzero term needs `|S| ≤ d1`, `|S'| ≤ d2`, and
   `|S Δ S'| ≤ |S| + |S'|` (`Finset.card_symmDiff_le` or `card_union_le` with `symmDiff ⊆ S ∪ S'`).
5. `degLE_prod`: `Finset.induction_on` with `degLE_const` (empty product `= 1`) and `degLE_mul`.
6. `degLE_prod_sgn`: step 5 with `d a = 1` (`Finset.sum_const`, `Finset.card_univ`).
7. `degLE_eval_sgn`: `MvPolynomial.eval_eq`: `∑_{m ∈ support} coeff m q · ∏_i (sgn x_i)^{m i}`; each product is a
   product over `m.support` of powers, degree `≤ ∑ m i = m.degree ≤ totalDegree q` (`MvPolynomial.le_totalDegree`,
   powers via `degLE_prod` over `range (m i)` or `pow` induction with `degLE_mul`); `degLE_sum`, `degLE_smul`,
   `degLE_mono`. (`Finsupp.prod`/`Finset.prod` bookkeeping: `Finsupp.prod_pow`, `Finsupp.degree`.)
8. `degPart_eq_zero_of_degLE`: every `S` in `powersetCard j` has `|S| = j > d`, so `walsh f S = 0`.
9. `degLE_ofCoef`: `walsh_ofCoef`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Main statements -/

theorem degPart_add (f g : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    degPart (fun x => f x + g x) j y = degPart f j y + degPart g j y := by
  unfold degPart
  simp only [walsh_add, add_mul, Finset.sum_add_distrib]

theorem degPart_smul (r : ℝ) (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    degPart (fun x => r * f x) j y = r * degPart f j y := by
  unfold degPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walsh_smul]
  ring

theorem degPart_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    degPart (fun x => ∑ a ∈ s, F a x) j y = ∑ a ∈ s, degPart (F a) j y := by
  unfold degPart
  simp only [walsh_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem degLE_mono {f : (ι → Bool) → ℝ} {d d' : ℕ} (hf : DegLE f d) (hd : d ≤ d') : DegLE f d' := by
  intro S hS
  exact hf S (lt_of_le_of_lt hd hS)

theorem degLE_add {f g : (ι → Bool) → ℝ} {d : ℕ} (hf : DegLE f d) (hg : DegLE g d) :
    DegLE (fun x => f x + g x) d := by
  intro S hS
  rw [walsh_add, hf S hS, hg S hS, add_zero]

theorem degLE_smul (r : ℝ) {f : (ι → Bool) → ℝ} {d : ℕ} (hf : DegLE f d) :
    DegLE (fun x => r * f x) d := by
  intro S hS
  rw [walsh_smul, hf S hS, mul_zero]

theorem degLE_sum {α : Type*} (s : Finset α) {F : α → (ι → Bool) → ℝ} {d : ℕ}
    (hF : ∀ a ∈ s, DegLE (F a) d) : DegLE (fun x => ∑ a ∈ s, F a x) d := by
  intro S hS
  rw [walsh_sum]
  exact Finset.sum_eq_zero fun a ha => hF a ha S hS

theorem degLE_const (r : ℝ) : DegLE (fun _ : ι → Bool => r) 0 := by
  intro S hS
  rw [walsh_const]
  split_ifs with h
  · subst h
    simp at hS
  · rfl

theorem degLE_sgn (i : ι) : DegLE (fun x : ι → Bool => sgn (x i)) 1 := by
  intro S hS
  have hf : (fun x : ι → Bool => sgn (x i)) = chi {i} := by
    funext x
    simp [chi]
  rw [hf, walsh_chi, if_neg]
  rintro rfl
  simp at hS

theorem degLE_mul {f g : (ι → Bool) → ℝ} {d1 d2 : ℕ} (hf : DegLE f d1) (hg : DegLE g d2) :
    DegLE (fun x => f x * g x) (d1 + d2) := by
  intro S hS
  rw [walsh_mul]
  refine Finset.sum_eq_zero fun S1 _ => Finset.sum_eq_zero fun S2 _ => ?_
  split_ifs with h
  · by_cases h1 : d1 < S1.card
    · rw [hf S1 h1, zero_mul]
    by_cases h2 : d2 < S2.card
    · rw [hg S2 h2, mul_zero]
    exfalso
    push_neg at h1 h2
    rw [← h] at hS
    have hsub : symmDiff S1 S2 ⊆ S1 ∪ S2 := by
      intro i hi
      rw [mem_symmDiff] at hi
      rw [mem_union]
      tauto
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.card_union_le S1 S2
    omega
  · rfl

theorem degLE_prod {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) (d : α → ℕ)
    (hF : ∀ a ∈ s, DegLE (F a) (d a)) : DegLE (fun x => ∏ a ∈ s, F a x) (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact degLE_const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact degLE_mul (hF a (mem_insert_self a s))
      (ih fun b hb => hF b (mem_insert_of_mem hb))

theorem degLE_prod_sgn {α : Type*} [Fintype α] (g : α → ι) :
    DegLE (fun x : ι → Bool => ∏ a, sgn (x (g a))) (Fintype.card α) := by
  have h := degLE_prod (ι := ι) (Finset.univ : Finset α) (fun a x => sgn (x (g a)))
    (fun _ => 1) (fun a _ => degLE_sgn (g a))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h

/-! ### Private helper for the polynomial case -/

/-- A power of a coordinate sign has Walsh degree at most the exponent. -/
private lemma cbd_degLE_pow_sgn (i : ι) (n : ℕ) :
    DegLE (fun x : ι → Bool => sgn (x i) ^ n) n := by
  induction n with
  | zero =>
    have h : DegLE (fun _ : ι → Bool => (1 : ℝ)) 0 := by
      intro S hS
      rw [walsh_const, if_neg]
      rintro rfl
      simp at hS
    simpa using h
  | succ n ih =>
    have h := degLE_mul ih (degLE_sgn (ι := ι) i)
    have e : ∀ x : ι → Bool, sgn (x i) ^ (n + 1) = sgn (x i) ^ n * sgn (x i) :=
      fun x => pow_succ _ _
    simp only [e]
    exact h

theorem degLE_eval_sgn (q : MvPolynomial ι ℝ) :
    DegLE (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) q) q.totalDegree := by
  have hfun : (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) q)
      = fun x => ∑ m ∈ q.support, q.coeff m * ∏ i, sgn (x i) ^ m i := by
    funext x
    rw [MvPolynomial.eval_eq']
  rw [hfun]
  refine degLE_sum q.support (F := fun m x => q.coeff m * ∏ i, sgn (x i) ^ m i)
    (fun m hm => ?_)
  have h1 := degLE_prod (ι := ι) (Finset.univ : Finset ι) (fun i x => sgn (x i) ^ m i)
    (fun i => m i) (fun i _ => cbd_degLE_pow_sgn i (m i))
  have h2 : ∑ i ∈ (Finset.univ : Finset ι), m i ≤ q.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h
  exact degLE_smul (q.coeff m) (degLE_mono h1 h2)

theorem degPart_eq_zero_of_degLE {f : (ι → Bool) → ℝ} {d j : ℕ} (hf : DegLE f d) (hj : d < j)
    (y : ι → ℝ) : degPart f j y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  rw [hf S (by rw [hS.2]; exact hj), zero_mul]

theorem degLE_ofCoef {e : Finset ι → ℝ} {d : ℕ} (he : ∀ S : Finset ι, d < S.card → e S = 0) :
    DegLE (ofCoef e) d := by
  intro S hS
  rw [walsh_ofCoef, he S hS]

end GwExponent.Algebra

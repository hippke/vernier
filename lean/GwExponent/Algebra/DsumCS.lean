-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumDefs

/-!
# Cauchy-Schwarz over segments; sum of chi-squares vs chi-square of the union (package `DsumCS`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC). Direct-sum lemma part (c), real-number core.

Statements (finite index `κ`, real numbers):
* `dsum_cs_weights`: `s_q² ≤ w_q v_q`, `w_q ≥ 0`, `v_q ≥ 0` for all `q` ⇒ `(∑ s_q)² ≤ (∑ w_q)(∑ v_q)`.
* `dsum_cs_rho`: `s_q² ≤ ρ_q² v_q`, `v_q ≥ 0` ⇒ `(∑ s_q)² ≤ (∑ ρ_q²)(∑ v_q)` (no sign condition on `ρ` needed).
* `dsum_one_le_prod`: `1 ≤ ∏_{i ∈ W} (1 + y_i²)`.
* `dsum_chi2_nonneg`: `0 ≤ dsumChi2 A y`.
* `dsum_one_add_sum_le_prod`: `a_q ≥ 0` ⇒ `1 + ∑_{q ∈ s} a_q ≤ ∏_{q ∈ s} (1 + a_q)`.
* `dsum_chi2_le_union`: for pairwise disjoint `A q`: `∑_q (∏_{A q}(1 + y²) - 1) ≤ ∏_{⋃ A q}(1 + y²) - 1`: the per-segment
  (incoherent) sum is never larger than the coherent window chi-square of the union (linear vs exponential in the energy).

Proof plan.
1. `dsum_cs_weights`: `|s_q| ≤ √w_q √v_q` from `Real.sqrt_le_sqrt (h q)`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul (hw q)`.
   Then `(∑ s)² ≤ (∑ |s|)²` (`sq_le_sq'` with `Finset.abs_sum_le_sum_abs`, or `abs_le` + `pow_le_pow_left₀` on `|∑ s|`),
   `(∑ |s|)² ≤ (∑ √w √v)²` (`Finset.sum_le_sum`, `pow_le_pow_left₀`), and
   `Finset.sum_mul_sq_le_sq_mul_sq univ (fun q => √(w q)) (fun q => √(v q))` with `Real.sq_sqrt (hw q)`, `Real.sq_sqrt (hv q)`.
2. `dsum_cs_rho`: `dsum_cs_weights (fun q => sq_nonneg (ρ q)) hv h`.
3. `dsum_one_le_prod`: `Finset.one_le_prod'`-style: `Finset.prod_le_prod₀` against the constant `1` and `simpa`
   (copy of `wch_one_le_prod` in WchBound, which is private).
4. `dsum_chi2_nonneg`: `Finset.sum_nonneg`, each term `sub_nonneg.mpr (dsum_one_le_prod _ _)`.
5. `dsum_one_add_sum_le_prod`: `Finset.induction_on s`; step: `prod_insert`, `sum_insert`;
   `(1 + a)(P) ≥ (1 + a)(1 + S) ≥ 1 + a + S` using `P ≥ 1 + S`, `S ≥ 0` (`Finset.sum_nonneg`), `a ≥ 0`: `nlinarith`.
6. `dsum_chi2_le_union`: `rw [Finset.prod_biUnion]` with `(↑(univ : Finset κ) : Set κ).PairwiseDisjoint A` from `hA`
   (`fun q _ q' _ hqq' => hA q q' hqq'`); then `dsumChi2 A y = ∑_q a_q` with `a_q = ∏_{A q} - 1 ≥ 0` and
   `∏_q ∏_{A q} = ∏_q (1 + a_q)` (`sub_add_cancel` / `ring`), and step 5 with `s = univ`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

/-- Cauchy-Schwarz with weights. -/
theorem dsum_cs_weights {s w v : κ → ℝ} (hw : ∀ q, 0 ≤ w q) (hv : ∀ q, 0 ≤ v q)
    (h : ∀ q, s q ^ 2 ≤ w q * v q) : (∑ q, s q) ^ 2 ≤ (∑ q, w q) * (∑ q, v q) := by
  -- pointwise: |s q| ≤ √(w q) √(v q)
  have hb : ∀ q, |s q| ≤ √(w q) * √(v q) := by
    intro q
    have h' := Real.sqrt_le_sqrt (h q)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hw q)] at h'
    exact h'
  -- (∑ s)² ≤ (∑ √w √v)²
  have h1 : (∑ q, s q) ^ 2 ≤ (∑ q, √(w q) * √(v q)) ^ 2 := by
    have h2 : |∑ q, s q| ≤ ∑ q, √(w q) * √(v q) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hb q)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs] at h3
  -- Cauchy-Schwarz for the square roots
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun q => √(w q)) (fun q => √(v q))
  have e1 : ∑ q, √(w q) ^ 2 = ∑ q, w q := Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hw q)
  have e2 : ∑ q, √(v q) ^ 2 = ∑ q, v q := Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hv q)
  have h4 : (∑ q, √(w q) * √(v q)) ^ 2 ≤ (∑ q, w q) * ∑ q, v q := by
    rw [← e1, ← e2]
    exact h3
  exact h1.trans h4

/-- Cauchy-Schwarz with per-segment ratios `ρ_q`. -/
theorem dsum_cs_rho {s ρ v : κ → ℝ} (hv : ∀ q, 0 ≤ v q) (h : ∀ q, s q ^ 2 ≤ ρ q ^ 2 * v q) :
    (∑ q, s q) ^ 2 ≤ (∑ q, ρ q ^ 2) * (∑ q, v q) := by
  exact dsum_cs_weights (s := s) (w := fun q => ρ q ^ 2) (v := v) (fun q => sq_nonneg (ρ q)) hv h

/-- Each factor `1 + y_i²` is at least one, so any finite product of them is at least one. -/
private lemma dsum_one_le_prod_aux (y : ι → ℝ) (W : Finset ι) : 1 ≤ ∏ i ∈ W, (1 + y i ^ 2) := by
  have h := Finset.prod_le_prod₀ (s := W) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + y i ^ 2)
    (fun i _ => zero_le_one) (fun i _ => by show (1 : ℝ) ≤ 1 + y i ^ 2; linarith [sq_nonneg (y i)])
  simpa using h

theorem dsum_one_le_prod (y : ι → ℝ) (W : Finset ι) : 1 ≤ ∏ i ∈ W, (1 + y i ^ 2) := by
  exact dsum_one_le_prod_aux y W

theorem dsum_chi2_nonneg (A : κ → Finset ι) (y : ι → ℝ) : 0 ≤ dsumChi2 A y := by
  unfold dsumChi2
  exact Finset.sum_nonneg fun q _ => sub_nonneg.mpr (dsum_one_le_prod y (A q))

theorem dsum_one_add_sum_le_prod (s : Finset κ) {a : κ → ℝ} (ha : ∀ q, 0 ≤ a q) :
    1 + ∑ q ∈ s, a q ≤ ∏ q ∈ s, (1 + a q) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro q s hq ih
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have hS : 0 ≤ ∑ r ∈ s, a r := Finset.sum_nonneg fun r _ => ha r
    have h1 : (1 + a q) * (1 + ∑ r ∈ s, a r) ≤ (1 + a q) * ∏ r ∈ s, (1 + a r) :=
      mul_le_mul_of_nonneg_left ih (by linarith [ha q])
    nlinarith [mul_nonneg (ha q) hS, h1]

/-- The incoherent sum of segment chi-squares is at most the coherent chi-square of the union. -/
theorem dsum_chi2_le_union [DecidableEq κ] {A : κ → Finset ι} (hA : DsumDisj A) (y : ι → ℝ) :
    dsumChi2 A y ≤ ∏ i ∈ univ.biUnion A, (1 + y i ^ 2) - 1 := by
  have hdisj : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint A := by
    intro q _ q' _ hqq'
    exact hA q q' hqq'
  have ha : ∀ q, 0 ≤ ∏ i ∈ A q, (1 + y i ^ 2) - 1 :=
    fun q => sub_nonneg.mpr (dsum_one_le_prod y (A q))
  have key : 1 + ∑ q ∈ univ, (∏ i ∈ A q, (1 + y i ^ 2) - 1) ≤
      ∏ q ∈ univ, ∏ i ∈ A q, (1 + y i ^ 2) := by
    have h := dsum_one_add_sum_le_prod (univ : Finset κ)
      (a := fun q => ∏ i ∈ A q, (1 + y i ^ 2) - 1) ha
    have e : ∀ q, 1 + (∏ i ∈ A q, (1 + y i ^ 2) - 1) = ∏ i ∈ A q, (1 + y i ^ 2) :=
      fun q => by ring
    simpa only [e] using h
  unfold dsumChi2
  rw [Finset.prod_biUnion hdisj]
  linarith [key]

end GwExponent.Algebra

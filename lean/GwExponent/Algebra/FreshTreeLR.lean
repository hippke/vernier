-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshBridge
import GwExponent.Algebra.FreshLawBind
import GwExponent.Algebra.FreshMomE
import GwExponent.Algebra.FreshMomBridge
import GwExponent.Streaming.BlockKL

/-!
# Reverse KL of one tree as `E₀ φ(Z)`; the linearisation error on the input (package `FreshTreeLR`)

Source: FRESH.md, proof: "The output H of the epoch is just the next state or a halt bit and result. Write
`Z = E₀[L_q | H]`." With `φ(z) = z - 1 - log z` the reverse KL of the output is `E₀ φ(Z(H))`
(as in `STREAMING.md` (1) / `Streaming.weak_block`, with one adaptive block).

Statements (`T` never re-reads, `H = T.eval`, `L x = pathLR μ (T.path x)`):
* `expect_resid_tree`: `|μ| ≤ β`, `depth ≤ q`, `q β² ≤ 1/4` ⇒
  `E₀ (L - 1 - pathLin μ (T.path x))² ≤ 4 q β⁴ nR T`.
* `kl_tree_eq_phi`: `|μ| ≤ 1/2` ⇒
  `klFin (T.law 0) (T.law μ) = ∑_t tLaw₀(t) · (Z t - 1 - log Z t)`, `Z t = condE0 T.eval L t`.

Proof plan.
* `expect_resid_tree`: `FreshBridge.freshE_eq_expect` (`μ = 0`, `nullLaw = prodLaw 0` by `rfl`,
  `Φ p _ = (1 * pathLR μ p - 1 - pathLin μ p)²`), `FreshMomBridge.eM_eq` with `c = a = 1`, `FreshMomE.resid_le`.
* `kl_tree_eq_phi`: rewrite `T.law 0 = tLaw nullLaw T.eval` and `T.law μ t = tLaw (prodLaw μ) T.eval t =
  ∑_{fibre} nullLaw x · L x = tLaw₀(t) · Z t` (`FreshBridge.law_eq_tLaw`, `tLaw_eq_sum_pathLR`, `condE0`,
  `mul_div_cancel₀` on `tLaw₀ t ≠ 0`). Termwise for `tLaw₀ t > 0`: `log(p₀/(p₀ Z)) = -log Z`
  (`Z > 0`: fibre sum of positive terms, `BKA.one_add_mul_sgn_pos`, `List.prod_pos`, `BKA.nullLaw_pos`);
  for `tLaw₀ t = 0` both terms vanish. Finally `∑_t tLaw₀(t) (Z t - 1) = ∑_t law_μ t - ∑_t law₀ t = 0`
  (`FreshLawBind.sum_law`), so `-∑ p₀ log Z = ∑ p₀ (Z - 1 - log Z)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- `1 + μ sgn b > 0` when `|μ| ≤ 1/2`. -/
private lemma one_add_mul_sgn_pos_LR {μ : ℝ} (hμ : |μ| ≤ 1 / 2) (b : Bool) :
    0 < 1 + μ * sgn b := by
  have h := abs_le.mp hμ
  cases b <;> norm_num [sgn] <;> linarith [h.1, h.2]

omit [Fintype ι] [DecidableEq ι] in
/-- The likelihood ratio of any path is positive when `|μ j| ≤ 1/2`. -/
private lemma pathLR_pos_LR (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (p : List (ι × Bool)) :
    0 < pathLR μ p := by
  unfold pathLR
  apply List.prod_pos
  intro a ha
  obtain ⟨jb, _, rfl⟩ := List.mem_map.mp ha
  exact one_add_mul_sgn_pos_LR (hμ jb.1) jb.2

omit [DecidableEq ι] in
/-- The null law of every input is positive. -/
private lemma nullLaw_pos_LR (x : ι → Bool) : 0 < nullLaw x := by
  simp only [nullLaw, prodLaw, zero_mul, add_zero]
  exact Finset.prod_pos fun j _ => by norm_num

/-- The null conditional expectation of the likelihood ratio is positive on a transcript of positive
null probability. -/
private lemma condE0_pos_LR [DecidableEq α] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2)
    (T : QTree ι α) (t : α) (hP : 0 < tLaw nullLaw T.eval t) :
    0 < condE0 T.eval (fun x => pathLR μ (T.path x)) t := by
  have hne : (univ.filter (fun x => T.eval x = t)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : tLaw nullLaw T.eval t = 0 := by
      unfold tLaw
      rw [h, Finset.sum_empty]
    linarith
  unfold condE0
  refine div_pos ?_ hP
  exact Finset.sum_pos (fun x _ => mul_pos (nullLaw_pos_LR x) (pathLR_pos_LR μ hμ _)) hne

/-- The output law is the transcript law times the null conditional expectation of the likelihood ratio:
`T.law μ t = P₀(H = t) · E₀[L | H = t]` (both sides vanish when `P₀(H = t) = 0`). -/
private lemma law_eq_mul_condE0_LR [Fintype α] [DecidableEq α] (μ : ι → ℝ)
    (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup) (t : α) :
    T.law μ t = tLaw nullLaw T.eval t * condE0 T.eval (fun x => pathLR μ (T.path x)) t := by
  rw [law_eq_tLaw μ T hT t, tLaw_eq_sum_pathLR μ T hT t]
  by_cases hP : tLaw nullLaw T.eval t = 0
  · have hfib : ∑ x ∈ univ.filter (fun x => T.eval x = t), nullLaw x = 0 := hP
    have hF : ∑ x ∈ univ.filter (fun x => T.eval x = t), nullLaw x * pathLR μ (T.path x) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (nullLaw_pos_LR y).le)).mp hfib x hx
        exact absurd h0 (nullLaw_pos_LR x).ne'
    rw [hF, hP, zero_mul]
  · unfold condE0
    rw [mul_div_cancel₀ _ hP]

/-- Expectation of the squared linearisation error of one tree under the null law, from the fresh
moment bounds. -/
theorem expect_resid_tree (μ : ι → ℝ) {β : ℝ} (hμ : ∀ j, |μ j| ≤ β) {q : ℕ} (T : QTree ι α)
    (hT : ∀ x, (T.reads x).Nodup) (hq : T.depth ≤ q) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) :
    expect nullLaw (fun x => (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2) ≤
      4 * q * β ^ 4 * T.nR := by
  have hX : expect nullLaw (fun x => (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2) =
      T.freshE (fun _ => 0) (fun p _ => (pathLR μ p - 1 - pathLin μ p) ^ 2) :=
    freshE_eq_expect (fun _ => (0 : ℝ)) T hT (fun p _ => (pathLR μ p - 1 - pathLin μ p) ^ 2)
  have hE : T.freshE (fun _ => 0) (fun p _ => (pathLR μ p - 1 - pathLin μ p) ^ 2) = T.eM μ 1 1 := by
    simp only [eM_eq, one_mul]
  rw [hX, hE]
  exact resid_le μ hμ T hq hqβ

/-- Reverse KL of one tree's output as `E₀ φ(Z)`, `φ(z) = z - 1 - log z`. -/
theorem kl_tree_eq_phi [Fintype α] [DecidableEq α] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2)
    (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup) :
    klFin (T.law (fun _ => 0)) (T.law μ) =
      ∑ t, tLaw nullLaw T.eval t *
        (condE0 T.eval (fun x => pathLR μ (T.path x)) t - 1 -
          Real.log (condE0 T.eval (fun x => pathLR μ (T.path x)) t)) := by
  have hp : ∀ t, T.law (fun _ => 0) t = tLaw nullLaw T.eval t := fun t => law_eq_tLaw _ T hT t
  have key : ∀ t, T.law (fun _ => 0) t * Real.log (T.law (fun _ => 0) t / T.law μ t) =
      tLaw nullLaw T.eval t * (condE0 T.eval (fun x => pathLR μ (T.path x)) t - 1 -
        Real.log (condE0 T.eval (fun x => pathLR μ (T.path x)) t)) -
        (T.law μ t - T.law (fun _ => 0) t) := by
    intro t
    rw [hp t, law_eq_mul_condE0_LR μ T hT t]
    by_cases hP : 0 < tLaw nullLaw T.eval t
    · have hZ := condE0_pos_LR μ hμ T t hP
      have hdiv : tLaw nullLaw T.eval t /
          (tLaw nullLaw T.eval t * condE0 T.eval (fun x => pathLR μ (T.path x)) t) =
          (condE0 T.eval (fun x => pathLR μ (T.path x)) t)⁻¹ := by
        field_simp
      rw [hdiv, Real.log_inv]
      ring
    · have h0 : tLaw nullLaw T.eval t = 0 :=
        le_antisymm (not_lt.mp hP) (Finset.sum_nonneg fun x _ => (nullLaw_pos_LR x).le)
      rw [h0]
      simp
  have hs0 : ∑ t, T.law (fun _ => 0) t = 1 := sum_law _ T
  have hsμ : ∑ t, T.law μ t = 1 := sum_law μ T
  unfold klFin
  rw [Finset.sum_congr rfl (fun t _ => key t), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hs0, hsμ]
  ring

end QTree

end GwExponent.Algebra

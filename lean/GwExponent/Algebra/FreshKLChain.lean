-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# Reverse-KL chain rule for a Markov step (package `FreshKLChain`)

Source: FRESH.md, proof: "Sum by the reverse KL chain rule for the sequence of boundary states. This step uses
the **null** distribution of starting states, which is independent of the label."

Statement (`kl_comp_le`, finite, generic): for probability vectors `p, q` on `A`, kernels `K, L : A → B → ℝ` with
rows `K a` summing to `1`, nonnegative entries, and absolute continuity `q a = 0 → p a = 0`,
`L a b = 0 → K a b = 0`:

  `KL(p K ‖ q L) ≤ KL(p ‖ q) + ∑_a p a · KL(K a ‖ L a)`,

where `(p K) b = ∑_a p a K a b` (data processing of the joint law `(a, b)` onto `b`, plus the exact chain rule
for the joint law). Only `K`'s rows need to be normalised.

Proof plan. For each `b` apply the log-sum inequality to the families `a ↦ p a K a b`, `a ↦ q a L a b`
(copy `kl_logsum_ge` from `PipeKLData.lean`, private there; if `∑_a q a L a b = 0` then every `p a K a b = 0` by
absolute continuity and both sides of the `b`-term vanish). Then expand
`p K log(pK/(qL)) = p K log(p/q) + p K log(K/L)` where `p a K a b > 0` (`Real.log_mul`, `Real.log_div`, positivity
of `q a`, `L a b` from absolute continuity); terms with `p a K a b = 0` vanish. Sum over `b` and use
`∑_b K a b = 1` (`Finset.sum_comm`, `Finset.mul_sum`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Tangent-line bound for one term (copy of the private `kl_term_ge` of `PipeKLData.lean`):
`p log r + p - r q ≤ p log (p/q)` for `r > 0`. -/
private lemma fkl_term_ge (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0)
    (hr : 0 < r) : p * Real.log r + p - r * q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    have : 0 ≤ r * q := by positivity
    simp only [zero_mul, zero_add]
    linarith
  · have hq' : 0 < q := by
      rcases hq.eq_or_lt with h0 | h0
      · exact absurd (hpq h0.symm) h.ne'
      · exact h0
    have hy : 0 < r * q / p := by positivity
    have hlog : Real.log (p / q) = Real.log r - Real.log (r * q / p) := by
      rw [← Real.log_div hr.ne' hy.ne']
      congr 1
      field_simp
    have hy1 : Real.log (r * q / p) ≤ r * q / p - 1 := Real.log_le_sub_one_of_pos hy
    have hpy : p * (r * q / p) = r * q := by field_simp
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_left hy1 h.le]

/-- Log-sum inequality on a finite set `S` of positive `q`-mass (copy of the private `kl_logsum_ge`
of `PipeKLData.lean`). -/
private lemma fkl_logsum_ge {α : Type*} [Fintype α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0) (S : Finset α)
    (hQ : 0 < ∑ a ∈ S, q a) :
    (∑ a ∈ S, p a) * Real.log ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) ≤
      ∑ a ∈ S, p a * Real.log (p a / q a) := by
  have hP0 : 0 ≤ ∑ a ∈ S, p a := Finset.sum_nonneg fun a _ => hp a
  rcases hP0.eq_or_lt with hP | hP
  · have hz : ∀ a ∈ S, p a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 hP.symm
    rw [← hP, zero_mul]
    exact Finset.sum_nonneg fun a ha => by rw [hz a ha, zero_mul]
  · have hr : 0 < (∑ a ∈ S, p a) / (∑ a ∈ S, q a) := div_pos hP hQ
    have key := Finset.sum_le_sum fun a (_ : a ∈ S) =>
      fkl_term_ge (p a) (q a) ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) (hp a) (hq a) (hpq a) hr
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at key
    have hrQ : (∑ a ∈ S, p a) / (∑ a ∈ S, q a) * (∑ a ∈ S, q a) = ∑ a ∈ S, p a :=
      div_mul_cancel₀ _ hQ.ne'
    linarith

/-- Pointwise chain rule for one `(a, b)` term: `p K log(pK/(qL)) = pK log(p/q) + pK log(K/L)`.
When `pK = 0` both sides vanish; otherwise `p, K > 0`, `q > 0` and `L > 0` by absolute continuity. -/
private lemma fkl_term_eq {p q K L : ℝ} (hpq : q = 0 → p = 0) (hKL : L = 0 → K = 0) :
    p * K * Real.log (p * K / (q * L)) = p * K * Real.log (p / q) + p * K * Real.log (K / L) := by
  by_cases hpK : p * K = 0
  · rw [hpK]
    ring
  · have hp' : p ≠ 0 := fun h => hpK (by rw [h, zero_mul])
    have hK' : K ≠ 0 := fun h => hpK (by rw [h, mul_zero])
    have hq' : q ≠ 0 := fun h => hp' (hpq h)
    have hL' : L ≠ 0 := fun h => hK' (hKL h)
    rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hp' hq') (div_ne_zero hK' hL')]
    ring

/-- Reverse-KL chain rule for a Markov step (finite, generic). -/
theorem kl_comp_le {A B : Type*} [Fintype A] [Fintype B] (p q : A → ℝ) (K L : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hK : ∀ a b, 0 ≤ K a b) (hL : ∀ a b, 0 ≤ L a b)
    (hpq : ∀ a, q a = 0 → p a = 0) (hKL : ∀ a b, L a b = 0 → K a b = 0)
    (hK1 : ∀ a, ∑ b, K a b = 1) :
    klFin (fun b => ∑ a, p a * K a b) (fun b => ∑ a, q a * L a b) ≤
      klFin p q + ∑ a, p a * klFin (K a) (L a) := by
  -- Step 1: the log-sum inequality for each output symbol `b`.
  have hb : ∀ b, (∑ a, p a * K a b) * Real.log ((∑ a, p a * K a b) / (∑ a, q a * L a b))
      ≤ ∑ a, p a * K a b * Real.log (p a * K a b / (q a * L a b)) := by
    intro b
    have hy : ∀ a, 0 ≤ q a * L a b := fun a => mul_nonneg (hq a) (hL a b)
    have hx : ∀ a, 0 ≤ p a * K a b := fun a => mul_nonneg (hp a) (hK a b)
    have habs : ∀ a, q a * L a b = 0 → p a * K a b = 0 := by
      intro a h
      rcases mul_eq_zero.1 h with h1 | h1
      · rw [hpq a h1, zero_mul]
      · rw [hKL a b h1, mul_zero]
    rcases (Finset.sum_nonneg fun a _ => hy a).eq_or_lt with h0 | h0
    · -- all `q a L a b = 0`, hence all `p a K a b = 0`: both sides vanish
      have hz : ∀ a ∈ univ, q a * L a b = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hy a).1 h0.symm
      have hx0 : ∀ a, p a * K a b = 0 := fun a => habs a (hz a (mem_univ a))
      have e1 : ∑ a, p a * K a b = 0 := Finset.sum_eq_zero fun a _ => hx0 a
      have e2 : ∑ a, p a * K a b * Real.log (p a * K a b / (q a * L a b)) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hx0 a, zero_mul]
      simp only [e1, e2, zero_mul, le_refl]
    · exact fkl_logsum_ge (fun a => p a * K a b) (fun a => q a * L a b) hx hy habs univ h0
  -- Step 2: the pointwise chain rule, summed over `b`.
  have hA : ∑ b, ∑ a, p a * K a b * Real.log (p a / q a) = klFin p q := by
    rw [Finset.sum_comm]
    unfold klFin
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK1 a, mul_one]
  have hB : ∑ b, ∑ a, p a * K a b * Real.log (K a b / L a b) = ∑ a, p a * klFin (K a) (L a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold klFin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hfin : ∑ b, ∑ a, p a * K a b * Real.log (p a * K a b / (q a * L a b)) =
      klFin p q + ∑ a, p a * klFin (K a) (L a) := by
    have hsplit : ∀ b, ∑ a, p a * K a b * Real.log (p a * K a b / (q a * L a b)) =
        ∑ a, p a * K a b * Real.log (p a / q a) + ∑ a, p a * K a b * Real.log (K a b / L a b) := by
      intro b
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => fkl_term_eq (hpq a) (hKL a b)
    rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib, hA, hB]
  -- Step 3: assemble.
  have hLHS : klFin (fun b => ∑ a, p a * K a b) (fun b => ∑ a, q a * L a b) ≤
      ∑ b, ∑ a, p a * K a b * Real.log (p a * K a b / (q a * L a b)) := by
    unfold klFin
    exact Finset.sum_le_sum fun b _ => hb b
  exact hLHS.trans hfin.le

end GwExponent.Algebra

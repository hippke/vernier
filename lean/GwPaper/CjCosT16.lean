-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# CjCosT16: `cos u ≤ T₁₆(u)` (package)

the U6 overlap-integral notes, Lemma C1: for `u ≥ 0` integrate the chain `cos ≤ 1 ⇒ sin u ≤ u ⇒ cos u ≥ 1 - u²/2 ⇒ … ⇒ cos u ≤ T₁₆(u)`
from `0` to `u` (sixteen steps; each: the difference has a derivative of fixed sign on `[0, ∞)` and vanishes at 0:
`monotoneOn_of_deriv_nonneg` on `Ici 0` / `Convex.monotoneOn_of_deriv_nonneg`); `cos` and `T₁₆` are even.
Write the chain generically: `S_n(u) = Σ_{j<n} (-1)^j u^{2j+1}/(2j+1)!`, `C_n(u) = Σ_{j<n} (-1)^j u^{2j}/(2j)!`, and
prove by induction on `n` the four inequalities `(-1)^n (cos u - C_n u) ≥ 0`, `(-1)^n (sin u - S_n u) ≥ 0` for `u ≥ 0`
(derivatives: `C_{n+1}' = -S_n`, `S_n' = C_n`; `Finset.sum_range_succ`, `HasDerivAt.sum`), then `n = 9` and
`cjT16 = C_9` (`Finset.sum_congr`, `ring`). (Mathlib's `Real.cos_bound` is only `|x| ≤ 1`, not enough.)
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Sine partial sums. -/
private def cjS (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

/-- Cosine partial sums. -/
private def cjC (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)

private lemma cj_hasDerivAt_S (n : ℕ) (u : ℝ) : HasDerivAt (cjS n) (cjC n u) u := by
  unfold cjS cjC
  have := HasDerivAt.fun_sum (u := Finset.range n) (x := u)
    (A := fun j (x : ℝ) => (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
    (A' := fun j => (-1) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)) (by
      intro j _
      have h1 := ((hasDerivAt_pow (2 * j + 1) u).const_mul ((-1 : ℝ) ^ j)).div_const
        ((2 * j + 1).factorial : ℝ)
      convert h1 using 1
      have hf : ((2 * j + 1).factorial : ℝ) = (2 * j + 1) * ((2 * j).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
      rw [hf]
      push_cast
      field_simp)
  convert this using 1

private lemma cj_hasDerivAt_C (n : ℕ) (u : ℝ) : HasDerivAt (cjC (n + 1)) (-cjS n u) u := by
  have e : ∀ x, cjC (n + 1) x = 1 + ∑ j ∈ Finset.range n,
      (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    intro x
    unfold cjC
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hfun : cjC (n + 1) = fun x => 1 + ∑ j ∈ Finset.range n,
      (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := funext e
  rw [hfun]
  have := HasDerivAt.fun_sum (u := Finset.range n) (x := u)
    (A := fun j (x : ℝ) => (-1) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
    (A' := fun j => - ((-1) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) (by
      intro j _
      have h1 := ((hasDerivAt_pow (2 * (j + 1)) u).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
        ((2 * (j + 1)).factorial : ℝ)
      convert h1 using 1
      have hf : ((2 * (j + 1)).factorial : ℝ) = (2 * j + 2) * ((2 * j + 1).factorial : ℝ) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
      have hne : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hf]
      have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [this]
      push_cast
      rw [pow_succ]
      field_simp
      ring)
  have h2 := (this.const_add 1)
  convert h2 using 1
  unfold cjS
  rw [Finset.sum_neg_distrib]

private lemma cj_C_zero (n : ℕ) : cjC (n + 1) 0 = 1 := by
  unfold cjC
  rw [Finset.sum_range_succ']
  simp

private lemma cj_nonneg_of_deriv (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ u, 0 ≤ u → 0 ≤ f u := by
  intro u hu
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact h x (le_of_lt hx)
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  rwa [h0] at this

private lemma cj_chain (n : ℕ) : ∀ u : ℝ, 0 ≤ u →
    0 ≤ (-1) ^ (n + 1) * (Real.cos u - cjC (n + 1) u) := by
  induction n with
  | zero =>
    intro u _
    simp [cjC]
    exact Real.cos_le_one u
  | succ n ih =>
    have hE : ∀ u : ℝ, 0 ≤ u → 0 ≤ (-1) ^ (n + 1) * (Real.sin u - cjS (n + 1) u) := by
      apply cj_nonneg_of_deriv _ (fun x => (-1) ^ (n + 1) * (Real.cos x - cjC (n + 1) x))
      · intro x
        exact ((Real.hasDerivAt_sin x).sub (cj_hasDerivAt_S (n + 1) x)).const_mul _
      · simp [cjS]
      · intro x hx; exact ih x hx
    apply cj_nonneg_of_deriv _ (fun x => (-1) ^ (n + 1) * (Real.sin x - cjS (n + 1) x))
    · intro x
      have h := ((Real.hasDerivAt_cos x).sub (cj_hasDerivAt_C (n + 1) x)).const_mul
        ((-1 : ℝ) ^ (n + 1 + 1))
      convert h using 1
      rw [pow_succ _ (n + 1)]
      ring
    · simp [cj_C_zero]
    · intro x hx; exact hE x hx

theorem cj_cos_le_T16 (u : ℝ) : Real.cos u ≤ cjT16 u := by
  have hT : ∀ v : ℝ, cjT16 (-v) = cjT16 v := by
    intro v
    unfold cjT16
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(even_two_mul j).neg_pow]
  have key : ∀ v : ℝ, 0 ≤ v → Real.cos v ≤ cjT16 v := by
    intro v hv
    have h := cj_chain 8 v hv
    have h9 : cjC (8 + 1) v = cjT16 v := rfl
    have h1 : (-1 : ℝ) ^ (8 + 1) = -1 := by norm_num
    rw [h1, h9] at h
    linarith
  rcases le_total 0 u with hu | hu
  · exact key u hu
  · have := key (-u) (by linarith)
    rwa [Real.cos_neg, hT] at this

end GwPaper.Cr

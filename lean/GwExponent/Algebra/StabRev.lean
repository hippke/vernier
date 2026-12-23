-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabInterp

/-!
# Forward mode equals reverse mode (package `StabRev`)

Source: STABLE.md sect. 1 ("Q_g sums over all root paths of g") and Lemma 4.1 (contexts are path sums). The forward-mode derivative of the
output with respect to the uses of gate `g` equals the reverse-accumulated context `ctx C g`.

Proof plan. Write `D'(g, u) := fwdD C g u + [u = g]` (derivative of gate `u` w.r.t. gate `g`, identity included). From the definition
(`fwdPre`): for `g < u < size`, `D'(g,u) = ∑_{k < u} loc C u k · D'(g,k)` restricted to `k ≥ g` (last-step decomposition: `loc` collects
the operand uses, `dOp` reads `1` at `k = g`), and `D'(g,u) = 0` for `u < g`. First-step decomposition (strong induction on `u - g`):
`D'(g,u) = [u = g] + ∑_{g < t ≤ u} loc C t g · D'(t,u)` (both are sums over the paths from `g` to `u`; prove by induction on `u` using the
last-step formula for `D'(g,u)` and for `D'(t,u)`, then `Finset.sum_comm` and the identity for `u' < u`). Output:
`outD C g = [out = gate g ∧ g < size] + ∑_{k < size} [out = gate k] fwdD C g k`, so with the first-step formula
`outD C g = [out = gate g] + ∑_{g < t < size} loc C t g · outD C t`. This is the recursion `stab_ctx_eq` of `ctx`; conclude by strong
downward induction on `g` (`Nat.decreasing_induction` or induction on `size - g`); for `g ≥ size` both sides are `0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Length of the forward-mode list `fwdPre C g u`. -/
private theorem fwdPre_length (C : Circuit ι) (g u : ℕ) : (fwdPre C g u).length = u := by
  induction u with
  | zero => simp [fwdPre]
  | succ u ih => simp [fwdPre, ih]

/-- Unfolding of the forward-mode derivative `fwdD C g u` (the list entry at index `u`). -/
private theorem fwdD_unfold (C : Circuit ι) (g u : ℕ) :
    fwdD C g u = (if g < u then (match C.gates[u]? with
        | some (.add a b) => dOp g (fwdPre C g u) a + dOp g (fwdPre C g u) b
        | some (.mul a b) => dOp g (fwdPre C g u) a * opdP C u b + opdP C u a * dOp g (fwdPre C g u) b
        | none => 0) else 0) := by
  unfold fwdD
  rw [fwdPre, List.getD_append_right _ _ _ _ (by simp [fwdPre_length])]
  simp only [fwdPre_length, Nat.sub_self, List.getD_cons_zero]
  rfl

/-- The forward-mode derivative vanishes at or below its source gate. -/
private theorem fwdD_of_le (C : Circuit ι) {g u : ℕ} (h : u ≤ g) : fwdD C g u = 0 := by
  rw [fwdD_unfold, if_neg (not_lt.2 h)]

/-- Forward-mode list entries: entry `k` of `fwdPre C g u` is `fwdD C g k` for `k < u` and `0` otherwise. -/
private theorem fwdPre_getD (C : Circuit ι) (g u k : ℕ) :
    (fwdPre C g u).getD k 0 = if k < u then fwdD C g k else 0 := by
  induction u with
  | zero => simp [fwdPre]
  | succ u ih =>
    rcases lt_trichotomy k u with hk | hk | hk
    · rw [fwdPre, List.getD_append _ _ _ _ (by rw [fwdPre_length]; exact hk), ih, if_pos hk,
        if_pos (Nat.lt_succ_of_lt hk)]
    · subst hk
      rw [fwdPre, List.getD_append_right _ _ _ _ (by simp [fwdPre_length]), if_pos (Nat.lt_succ_self _)]
      simp only [fwdPre_length, Nat.sub_self]
      rw [fwdD_unfold]
      rfl
    · rw [fwdPre, List.getD_eq_default _ _ (by simp [fwdPre_length]; omega),
        if_neg (show ¬ (k < u + 1) by omega)]

/-- The derivative of the identity-including form `D'(g, k) = fwdD C g k + [k = g]`. -/
private noncomputable def fwdDI (C : Circuit ι) (g k : ℕ) : MvPolynomial ι ℝ :=
  fwdD C g k + if k = g then 1 else 0

/-- `D'(g, k) = 0` for `k < g`. -/
private theorem fwdDI_of_lt (C : Circuit ι) {g k : ℕ} (h : k < g) : fwdDI C g k = 0 := by
  unfold fwdDI
  rw [fwdD_of_le C h.le, if_neg (ne_of_lt h), add_zero]

/-- `D'(g, g) = 1`. -/
private theorem fwdDI_self (C : Circuit ι) (g : ℕ) : fwdDI C g g = 1 := by
  simp [fwdDI, fwdD_of_le C (le_refl g)]

/-- Derivative of an operand read in gate `u`, for a source gate `g < u`: a sum over the gates `k < u`. -/
private theorem dOp_fwdPre (C : Circuit ι) {g u : ℕ} (hg : g < u) (o : Opd ι) :
    dOp g (fwdPre C g u) o = ∑ k ∈ range u, ((isRef k o : ℕ) : MvPolynomial ι ℝ) * fwdDI C g k := by
  cases o with
  | var i => simp [dOp, isRef]
  | const c => simp [dOp, isRef]
  | gate k0 =>
    by_cases hk : k0 = g
    · subst hk
      simp [dOp, isRef, fwdDI_self, Finset.mem_range, hg]
    · simp only [dOp, isRef, if_neg hk, fwdPre_getD]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with h1
      · simp [fwdDI, if_neg hk]
      · rfl

/-- Last-step decomposition: `fwdD C g u = ∑_{k < u} loc C u k · D'(g, k)`. -/
private theorem fwdD_eq_sum (C : Circuit ι) (g u : ℕ) :
    fwdD C g u = ∑ k ∈ range u, loc C u k * fwdDI C g k := by
  by_cases hgu : g < u
  · rw [fwdD_unfold, if_pos hgu]
    rcases hG : C.gates[u]? with _ | G
    · simp [loc, hG]
    · cases G with
      | add a b =>
        simp only [hG, loc, add_mul, Finset.sum_add_distrib]
        rw [dOp_fwdPre C hgu a, dOp_fwdPre C hgu b]
      | mul a b =>
        have key : ∑ k ∈ range u, loc C u k * fwdDI C g k
            = (∑ k ∈ range u, ((isRef k a : ℕ) : MvPolynomial ι ℝ) * fwdDI C g k) * opdP C u b
              + (∑ k ∈ range u, ((isRef k b : ℕ) : MvPolynomial ι ℝ) * fwdDI C g k) * opdP C u a := by
          simp only [loc, hG, Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        dsimp only
        rw [key, dOp_fwdPre C hgu a, dOp_fwdPre C hgu b]
        ring
  · rw [fwdD_of_le C (not_lt.1 hgu)]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [fwdDI_of_lt C (by omega : k < g), mul_zero]

/-- Sum exchange over the interval `(g, k]` for `k < n`, restricted to `(g, n)`. -/
private theorem sum_Ioc_swap {M : Type*} [AddCommMonoid M] (n g : ℕ) (F : ℕ → ℕ → M)
    (hF : ∀ k t, k < t → F k t = 0) :
    ∑ k ∈ range n, ∑ t ∈ Ioc g k, F k t = ∑ t ∈ Ioo g n, ∑ k ∈ range n, F k t := by
  have h1 : ∀ k ∈ range n, ∑ t ∈ Ioc g k, F k t = ∑ t ∈ Ioo g n, if t ≤ k then F k t else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [mem_Ioc, mem_filter, mem_Ioo]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with h
  · rfl
  · exact (hF k t (not_le.1 h)).symm

/-- First-step decomposition: `D'(g, u) = [u = g] + ∑_{g < t ≤ u} loc C t g · D'(t, u)`, in the form
`fwdD C g u = ∑_{g < t ≤ u} loc C t g · D'(t, u)`, proved by strong induction on `u`. -/
private theorem fwdD_first (C : Circuit ι) (g u : ℕ) :
    fwdD C g u = ∑ t ∈ Ioc g u, loc C t g * fwdDI C t u := by
  induction u using Nat.strong_induction_on generalizing g with
  | _ u ih =>
    by_cases hgu : g < u
    · have hIoc : Ioc g u = insert u (Ioo g u) := by
        ext t
        simp only [mem_Ioc, mem_insert, mem_Ioo]
        omega
      have hnot : u ∉ Ioo g u := by simp
      have hstep : ∀ k ∈ range u, fwdDI C g k
          = (if k = g then 1 else 0) + ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k := by
        intro k hk
        rw [Finset.mem_range] at hk
        show fwdD C g k + (if k = g then 1 else 0) = _
        rw [ih k hk g]
        ring
      have hL : ∑ k ∈ range u, loc C u k * fwdDI C g k
          = (∑ k ∈ range u, loc C u k * (if k = g then 1 else 0))
            + ∑ k ∈ range u, loc C u k * ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hstep k hk, mul_add]
      have hfirst : ∑ k ∈ range u, loc C u k * (if k = g then 1 else 0) = loc C u g := by
        simp [mul_ite, Finset.sum_ite_eq', Finset.mem_range, hgu]
      have hsec : ∑ k ∈ range u, loc C u k * ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k
          = ∑ t ∈ Ioo g u, loc C t g * fwdD C t u := by
        simp only [Finset.mul_sum]
        refine (sum_Ioc_swap u g _ ?_).trans ?_
        · intro k t hkt
          simp [fwdDI_of_lt C hkt]
        · apply Finset.sum_congr rfl
          intro t _
          rw [fwdD_eq_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      have hIoo : ∑ t ∈ Ioo g u, loc C t g * fwdDI C t u = ∑ t ∈ Ioo g u, loc C t g * fwdD C t u := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_Ioo] at ht
        have hne : t ≠ u := ne_of_lt ht.2
        simp only [fwdDI, if_neg (Ne.symm hne), add_zero]
      rw [fwdD_eq_sum, hIoc, Finset.sum_insert hnot, hL, hfirst, hsec, hIoo, fwdDI_self, mul_one]
    · rw [fwdD_of_le C (not_lt.1 hgu), Finset.Ioc_eq_empty hgu, Finset.sum_empty]

/-- Expansion of `D'(g, k)` by its first step. -/
private theorem fwdDI_first (C : Circuit ι) (g k : ℕ) :
    fwdDI C g k = (if k = g then 1 else 0) + ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k := by
  show fwdD C g k + (if k = g then 1 else 0) = _
  rw [fwdD_first]
  ring

/-- Output derivative as a sum over the output operand: `outD C g = ∑_{k < n} [out = gate k] D'(g, k)`. -/
private theorem outD_eq_sum (C : Circuit ι) (g : ℕ) :
    outD C g = ∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) * fwdDI C g k := by
  unfold outD
  split_ifs with hg
  · exact dOp_fwdPre C hg C.out
  · symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [fwdDI_of_lt C (by omega : k < g), mul_zero]

/-- Recursion of the output derivative, the same shape as the unfolding of `ctx`. -/
private theorem outD_rec (C : Circuit ι) (g : ℕ) :
    outD C g = (if g < C.size then ((isRef g C.out : ℕ) : MvPolynomial ι ℝ) else 0) +
      ∑ t ∈ Ioo g C.size, loc C t g * outD C t := by
  rw [outD_eq_sum]
  have hsum : ∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) * fwdDI C g k
      = (∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) * (if k = g then 1 else 0))
        + ∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ)
            * ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [fwdDI_first, mul_add]
  have hswap : ∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ)
        * ∑ t ∈ Ioc g k, loc C t g * fwdDI C t k
      = ∑ t ∈ Ioo g C.size, loc C t g * outD C t := by
    simp only [Finset.mul_sum]
    refine (sum_Ioc_swap C.size g _ ?_).trans ?_
    · intro k t hkt
      simp [fwdDI_of_lt C hkt]
    · apply Finset.sum_congr rfl
      intro t _
      rw [outD_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
  have hfirst : ∑ k ∈ range C.size, ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) * (if k = g then 1 else 0)
      = if g < C.size then ((isRef g C.out : ℕ) : MvPolynomial ι ℝ) else 0 := by
    simp [mul_ite, Finset.sum_ite_eq', Finset.mem_range]
  rw [hsum, hfirst, hswap]

theorem stab_outD_eq_ctx (C : Circuit ι) (g : ℕ) : outD C g = ctx C g := by
  suffices h : ∀ m g, C.size - g = m → outD C g = ctx C g from h _ g rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    have hctx : ctx C g = (if g < C.size then ((isRef g C.out : ℕ) : MvPolynomial ι ℝ) else 0) +
        ∑ t ∈ Ioo g C.size, loc C t g * ctx C t := by
      rw [ctx]
      congr 1
      exact Finset.sum_attach _ (fun t => loc C t g * ctx C t)
    rw [outD_rec, hctx]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Ioo] at ht
    rw [ih (C.size - t) (by omega) t rfl]

end GwExponent.Algebra

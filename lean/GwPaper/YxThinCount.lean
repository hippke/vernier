-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxDefs

/-!
# Yx: the thinning of one coordinate, exact count (package)

One coordinate: input sign `u` with `P(u) = (1 + a sgn u)/2`, uniform index `c < 2^q`, fair bits `f : Fin K → Bool`
(`K ≤ 2^q`); copy `k` gets `u` if `c = k`, else `f k`. For every output pattern `s : Fin K → Bool`:
`∑_u ∑_{(c,f)} P(u) [pattern = s] = 2^q + a ∑_k sgn (s k)`, i.e. the output law is `2^{-K}(1 + (a/2^q) ∑_k sgn s_k)`.

Proof plan. Split `∑_{(c,f)}` by `c` (`Fintype.sum_prod_type`). For `c ≥ K` (as a number): the pattern is `f`, so exactly
one `f` (namely `s`) matches, for both `u`: contribution `∑_u P(u) = 1` (`Fintype.sum_bool`, `sgn`); there are
`2^q - K` such `c`. For `c = k < K`: the pattern is `Function.update f k u`-like (`fun k' => if c = k' then u else f k'`);
it equals `s` iff `u = s k` and `f k' = s k'` for `k' ≠ k`: exactly `2` functions `f` (free value at `k`;
`Finset.card` of `{f | ∀ k' ≠ k, f k' = s k'}` via the equivalence with `Bool` (`Equiv.funSplitAt`/`Function.update`)),
and `u` is forced: contribution `2 · (1 + a sgn (s k))/2 = 1 + a sgn (s k)`. Sum over `k < K` plus `(2^q - K)`
(`Finset.sum_fin_eq_sum_range`/split of `Fin (2^q)` into `c < K` and `c ≥ K`: `Finset.sum_filter_add_sum_filter_not`,
`Finset.card_filter` with `Fin.val`, `Nat.cast_sub hK`) gives `K + a ∑ sgn s_k + 2^q - K`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_tc_ind (K : ℕ) (c : ℕ) (u : Bool) (s : Fin K → Bool) (f : Fin K → Bool) :
    (if (fun k : Fin K => if c = (k : ℕ) then u else f k) = s then (1 : ℝ) else 0) =
      ∏ k : Fin K, (if c = (k : ℕ) then (if u = s k then (1 : ℝ) else 0) else (if f k = s k then (1 : ℝ) else 0)) := by
  have : ((fun k : Fin K => if c = (k : ℕ) then u else f k) = s) ↔ ∀ k : Fin K, (if c = (k : ℕ) then u else f k) = s k := by
    constructor
    · intro h k; exact congrFun h k
    · intro h; funext k; exact h k
  by_cases hh : (fun k : Fin K => if c = (k : ℕ) then u else f k) = s
  · rw [if_pos hh, Finset.prod_eq_one]
    intro k _
    have this : (if c = (k : ℕ) then u else f k) = s k := congrFun hh k
    by_cases hc : c = (k : ℕ) <;> simp [hc] at this ⊢ <;> simp [this]
  · rw [if_neg hh]
    symm
    apply Finset.prod_eq_zero_iff.2
    by_contra hcon
    push_neg at hcon
    apply hh
    funext k
    have := hcon k (Finset.mem_univ _)
    by_cases hc : c = (k : ℕ) <;> simp [hc] at this ⊢ <;> assumption

private lemma yx_tc_cnt (K : ℕ) (c : ℕ) (u : Bool) (s : Fin K → Bool) :
    ∑ f : Fin K → Bool, (if (fun k : Fin K => if c = (k : ℕ) then u else f k) = s then (1 : ℝ) else 0) =
      ∏ k : Fin K, (if c = (k : ℕ) then (if u = s k then (2 : ℝ) else 0) else 1) := by
  simp_rw [yx_tc_ind]
  have h := Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset Bool))
    (fun k b => if c = (k : ℕ) then (if u = s k then (1 : ℝ) else 0) else (if b = s k then (1 : ℝ) else 0))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hc : c = (k : ℕ)
  · simp [hc]
  · simp [hc]

theorem yx_thin_count (q K : ℕ) (hK : K ≤ 2 ^ q) (a : ℝ) (s : Fin K → Bool) :
    ∑ u : Bool, ∑ w : Fin (2 ^ q) × (Fin K → Bool),
        (1 + a * sgn u) / 2 * (if (fun k : Fin K => if (w.1 : ℕ) = (k : ℕ) then u else w.2 k) = s then (1 : ℝ) else 0) =
      (2 : ℝ) ^ q + a * ∑ k, sgn (s k) := by
  have key : ∀ c : Fin (2 ^ q), ∑ u : Bool, ∑ f : Fin K → Bool,
      (1 + a * sgn u) / 2 * (if (fun k : Fin K => if (c : ℕ) = (k : ℕ) then u else f k) = s then (1 : ℝ) else 0) =
      1 + (if h : (c : ℕ) < K then a * sgn (s ⟨c, h⟩) else 0) := by
    intro c
    simp_rw [← Finset.mul_sum, yx_tc_cnt]
    by_cases h : (c : ℕ) < K
    · rw [dif_pos h]
      have hp : ∀ u : Bool, ∏ k : Fin K, (if (c : ℕ) = (k : ℕ) then (if u = s k then (2 : ℝ) else 0) else 1) =
          if u = s ⟨c, h⟩ then 2 else 0 := by
        intro u
        rw [Finset.prod_eq_single (⟨c, h⟩ : Fin K)]
        · simp
        · intro k _ hk
          have : (c : ℕ) ≠ (k : ℕ) := fun e => hk (Fin.ext e.symm)
          simp [this]
        · simp
      simp_rw [hp]
      rw [Fintype.sum_bool]
      cases hs : s ⟨c, h⟩ <;> simp [sgn] <;> ring
    · rw [dif_neg h]
      have hp : ∀ u : Bool, ∏ k : Fin K, (if (c : ℕ) = (k : ℕ) then (if u = s k then (2 : ℝ) else 0) else 1) = 1 := by
        intro u
        apply Finset.prod_eq_one
        intro k _
        have : (c : ℕ) ≠ (k : ℕ) := by have := k.2; omega
        simp [this]
      simp_rw [hp]
      rw [Fintype.sum_bool]
      simp [sgn]; ring
  calc _ = ∑ u : Bool, ∑ c : Fin (2 ^ q), ∑ f : Fin K → Bool,
        (1 + a * sgn u) / 2 * (if (fun k : Fin K => if (c : ℕ) = (k : ℕ) then u else f k) = s then (1 : ℝ) else 0) := by
          simp_rw [Fintype.sum_prod_type]
    _ = ∑ c : Fin (2 ^ q), ∑ u : Bool, ∑ f : Fin K → Bool,
        (1 + a * sgn u) / 2 * (if (fun k : Fin K => if (c : ℕ) = (k : ℕ) then u else f k) = s then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ c : Fin (2 ^ q), (1 + (if h : (c : ℕ) < K then a * sgn (s ⟨c, h⟩) else 0)) :=
          Finset.sum_congr rfl (fun c _ => key c)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [Finset.mul_sum]
      set H : ℕ → ℝ := fun n => if h : n < K then a * sgn (s ⟨n, h⟩) else 0 with hH
      have h1 : ∑ c : Fin (2 ^ q), (if h : (c : ℕ) < K then a * sgn (s ⟨c, h⟩) else 0) = ∑ n ∈ Finset.range (2 ^ q), H n :=
        Fin.sum_univ_eq_sum_range H (2 ^ q)
      have h2 : ∑ n ∈ Finset.range K, H n = ∑ n ∈ Finset.range (2 ^ q), H n := by
        apply Finset.sum_subset (Finset.range_subset_range.2 hK)
        intro n _ hn
        simp only [Finset.mem_range] at hn
        simp [hH, hn]
      have h3 : ∑ k : Fin K, a * sgn (s k) = ∑ n ∈ Finset.range K, H n := by
        rw [← Fin.sum_univ_eq_sum_range H K]
        apply Finset.sum_congr rfl
        intro k _
        simp [hH, k.2]
      rw [h1, ← h2, ← h3]

end GwPaper.Yw

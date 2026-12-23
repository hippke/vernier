-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellEntMarg

/-!
# Submodularity of the marginal entropy (package `CellEntSubmod`)

Source: CELL.md Fact 3.2 proof (Han's inequality, Cover-Thomas Thm 17.6.1). Han's inequality is derived here from
submodularity (package `CellHanComb`), which is `I(X_{S∖T}; X_{T∖S} | X_{S∩T}) ≥ 0`.

`cell_margEnt_submod`: for a probability vector `p` and cell sets `S, T`,
  `H(X_{S∪T}) + H(X_{S∩T}) ≤ H(X_S) + H(X_T)`.

Proof plan. Write `p_R(y) = tLaw p (restrictTo col R) y`. Consistency: `p_S(y) = Σ_{y'} 1[restrictTo col S y' = y] p_{S∪T}(y')`
(`restrictTo col S ∘ restrictTo col (S ∪ T) = restrictTo col S`; regroup the filtered sums with `Finset.sum_fiberwise`),
likewise for `T`, `S ∩ T`. Then `H_S + H_T - H_{S∪T} - H_{S∩T} = Σ_{y'} p_{S∪T}(y') log(p_{S∪T}(y') p_{S∩T}(y'') /
(p_S(y'_S) p_T(y'_T)))` (`y'' = restrictTo col (S∩T) y'`) and Gibbs' inequality `Σ a log(a/b) ≥ 0` for `Σ b ≤ Σ a = 1`
with `b(y') = p_S(y'_S) p_T(y'_T) / p_{S∩T}(y'')` (0 if the denominator vanishes): `Σ_{y'} b = Σ_{y''} p_{S∩T}(y'')
· (Σ p_S/p_{S∩T})(Σ p_T/p_{S∩T}) ≤ 1` by the conditional factorisation over `y'' `. Gibbs: copy `gibbs_nonneg`
(Streaming/InfoBound.lean lines 65-83) or `Real.add_pow_le_pow_mul_pow_of_add_eq_one`-free route via
`Real.log_le_sub_one_of_pos`. Terms with `p_{S∪T}(y') = 0` vanish (`Real.negMulLog_zero`); positivity of the
denominators on the support follows from consistency.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Restricting to `B` and then to `A` is restricting to `A ∩ B`. -/
private lemma cesub_res_res (col : ι → κ) (A B : Finset κ) (x : ι → Bool) :
    restrictTo col A (restrictTo col B x) = restrictTo col (A ∩ B) x := by
  funext j
  by_cases ha : col j ∈ A <;> by_cases hb : col j ∈ B <;> simp [restrictTo, ha, hb]

/-- Restricting to `B` and then to a subset `A ⊆ B` is restricting to `A`. -/
private lemma cesub_res_sub (col : ι → κ) (A B : Finset κ) (hAB : A ⊆ B) (x : ι → Bool) :
    restrictTo col A (restrictTo col B x) = restrictTo col A x := by
  rw [cesub_res_res, Finset.inter_eq_left.mpr hAB]

/-- Fibre sum: `∑ x, p x * g (H x)` equals the transcript law of `H` tested against `g`. -/
private lemma cesub_sum_mul_tLaw {T : Type*} [Fintype T] [DecidableEq T] (p : (ι → Bool) → ℝ)
    (H : (ι → Bool) → T) (g : T → ℝ) :
    ∑ x, p x * g (H x) = ∑ t, tLaw p H t * g t := by
  unfold tLaw
  simp only [Finset.sum_mul]
  rw [← Finset.sum_fiberwise univ H (fun x => p x * g (H x))]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

/-- The transcript law is nonnegative for a nonnegative input law. -/
private lemma cesub_tLaw_nonneg {T : Type*} [DecidableEq T] (p : (ι → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (H : (ι → Bool) → T) (t : T) : 0 ≤ tLaw p H t :=
  Finset.sum_nonneg fun x _ => hp x

/-- Each input mass is at most the mass of its transcript. -/
private lemma cesub_le_tLaw {T : Type*} [DecidableEq T] (p : (ι → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (H : (ι → Bool) → T) (x : ι → Bool) : p x ≤ tLaw p H (H x) := by
  unfold tLaw
  exact Finset.single_le_sum (f := p) (fun y _ => hp y) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

/-- The transcript laws sum to the total mass. -/
private lemma cesub_sum_tLaw {T : Type*} [Fintype T] [DecidableEq T] (p : (ι → Bool) → ℝ)
    (H : (ι → Bool) → T) : ∑ t, tLaw p H t = ∑ x, p x := by
  have h := cesub_sum_mul_tLaw p H (fun _ => (1 : ℝ))
  simpa using h.symm

/-- Summing the law of `H₂` over the transcripts `v` with `H₁ v = H₁ w`: when `H₁ ∘ H₂ = H₁`
this is the law of `H₁` at that value. -/
private lemma cesub_sum_comp {T₁ : Type*} [DecidableEq T₁] (p : (ι → Bool) → ℝ)
    (H₁ : (ι → Bool) → T₁) (H₂ : (ι → Bool) → (ι → Bool)) (hc : ∀ x, H₁ (H₂ x) = H₁ x) (z : T₁) :
    ∑ v, (if H₁ v = z then tLaw p H₂ v else 0) = tLaw p H₁ z := by
  simp only [tLaw, Finset.sum_filter]
  calc ∑ v, (if H₁ v = z then ∑ x, (if H₂ x = v then p x else 0) else 0)
      = ∑ v, ∑ x, (if H₂ x = v then (if H₁ v = z then p x else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : H₁ v = z <;> simp [h]
    _ = ∑ x, ∑ v, (if H₂ x = v then (if H₁ v = z then p x else 0) else 0) := Finset.sum_comm
    _ = ∑ x, (if H₁ x = z then p x else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_ite_eq]
        simp [hc x]

/-- Gibbs-type bound `log a + log b - log c - log d ≥ 1 - cd/(ab)` for positive reals. -/
private lemma cesub_log_ge (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 - c * d / (a * b) ≤ Real.log a + Real.log b - Real.log c - Real.log d := by
  have h := Real.log_le_sub_one_of_pos (show 0 < c * d / (a * b) by positivity)
  have e : Real.log (c * d / (a * b)) = Real.log c + Real.log d - Real.log a - Real.log b := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc.ne' hd.ne',
      Real.log_mul ha.ne' hb.ne']
    ring
  linarith

/-- `u · (N / (u C)) ≤ N / C` for `u, N, C ≥ 0`. -/
private lemma cesub_mul_div_mul_le (u N C : ℝ) (hu : 0 ≤ u) (hN : 0 ≤ N) (hC : 0 ≤ C) :
    u * (N / (u * C)) ≤ N / C := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact div_nonneg hN hC
  · rw [← mul_div_assoc, mul_div_mul_left _ _ h.ne']

/-- `(a / c) · c ≤ a` for `a ≥ 0`. -/
private lemma cesub_div_mul_le (a c : ℝ) (ha : 0 ≤ a) : a / c * c ≤ a := by
  by_cases hc : c = 0
  · simp [hc, ha]
  · rw [div_mul_cancel₀ a hc]

/-- Pair weight on pairs `(w, v)` of inputs: `q_S(w) q_T(v) / q_{S∩T}(w_{S∩T})` when `w` and `v` agree on
`S ∩ T`, and `0` otherwise. -/
private noncomputable def cesub_pairW (p : (ι → Bool) → ℝ) (col : ι → κ) (S T : Finset κ)
    (wv : (ι → Bool) × (ι → Bool)) : ℝ :=
  if restrictTo col (S ∩ T) wv.2 = restrictTo col (S ∩ T) wv.1 then
    tLaw p (restrictTo col S) wv.1 * tLaw p (restrictTo col T) wv.2 /
      tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) wv.1)
  else 0

/-- The ratio `q_S(y_S) q_T(y_T) / (q_{S∪T}(y) q_{S∩T}(y_{S∩T}))` on transcripts `y`. -/
private noncomputable def cesub_ratio (p : (ι → Bool) → ℝ) (col : ι → κ) (S T : Finset κ)
    (y : ι → Bool) : ℝ :=
  tLaw p (restrictTo col S) (restrictTo col S y) * tLaw p (restrictTo col T) (restrictTo col T y) /
    (tLaw p (restrictTo col (S ∪ T)) y * tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) y))

private lemma cesub_pairW_nonneg (p : (ι → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (col : ι → κ) (S T : Finset κ)
    (wv : (ι → Bool) × (ι → Bool)) : 0 ≤ cesub_pairW p col S T wv := by
  unfold cesub_pairW
  split_ifs
  · exact div_nonneg (mul_nonneg (cesub_tLaw_nonneg p hp _ _) (cesub_tLaw_nonneg p hp _ _))
      (cesub_tLaw_nonneg p hp _ _)
  · exact le_refl 0

/-- The pair weights sum to at most one. -/
private lemma cesub_sum_pairW_le (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) (S T : Finset κ) :
    ∑ wv, cesub_pairW p col S T wv ≤ 1 := by
  rw [Fintype.sum_prod_type]
  have hc : ∀ x, restrictTo col (S ∩ T) (restrictTo col T x) = restrictTo col (S ∩ T) x :=
    fun x => cesub_res_sub col _ _ Finset.inter_subset_right x
  have h1 : ∀ w, ∑ v, cesub_pairW p col S T (w, v) ≤ tLaw p (restrictTo col S) w := by
    intro w
    have e : ∀ v, cesub_pairW p col S T (w, v) =
        tLaw p (restrictTo col S) w / tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) w) *
          (if restrictTo col (S ∩ T) v = restrictTo col (S ∩ T) w then tLaw p (restrictTo col T) v else 0) := by
      intro v
      unfold cesub_pairW
      dsimp only
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun v _ => e v), ← Finset.mul_sum,
      cesub_sum_comp p (restrictTo col (S ∩ T)) (restrictTo col T) hc]
    exact cesub_div_mul_le _ _ (cesub_tLaw_nonneg p hp.1 _ _)
  calc ∑ w, ∑ v, cesub_pairW p col S T (w, v)
      ≤ ∑ w, tLaw p (restrictTo col S) w := Finset.sum_le_sum fun w _ => h1 w
    _ = 1 := by rw [cesub_sum_tLaw, hp.2]

/-- On transcripts of `S ∪ T`, a coordinate is the OR of its `S`-part and its `T`-part. -/
private lemma cesub_supp_or (col : ι → κ) (S T : Finset κ) (y : ι → Bool)
    (hy : restrictTo col (S ∪ T) y = y) (j : ι) :
    y j = (restrictTo col S y j || restrictTo col T y j) := by
  have hj := congrFun hy j
  by_cases hS : col j ∈ S <;> by_cases hT : col j ∈ T <;>
    simp [restrictTo, hS, hT, Finset.mem_union] at hj ⊢ <;> simp [hj]

/-- Bound of the weighted transcript sum by the pair weights. -/
private lemma cesub_pointwise (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) (S T : Finset κ)
    (y : ι → Bool) :
    tLaw p (restrictTo col (S ∪ T)) y * cesub_ratio p col S T y ≤
      if restrictTo col (S ∪ T) y = y then cesub_pairW p col S T (restrictTo col S y, restrictTo col T y)
      else 0 := by
  by_cases hU : restrictTo col (S ∪ T) y = y
  · rw [if_pos hU]
    have hI1 : restrictTo col (S ∩ T) (restrictTo col S y) = restrictTo col (S ∩ T) y :=
      cesub_res_sub col _ _ Finset.inter_subset_left y
    have hI2 : restrictTo col (S ∩ T) (restrictTo col T y) = restrictTo col (S ∩ T) y :=
      cesub_res_sub col _ _ Finset.inter_subset_right y
    have hpw : cesub_pairW p col S T (restrictTo col S y, restrictTo col T y) =
        tLaw p (restrictTo col S) (restrictTo col S y) * tLaw p (restrictTo col T) (restrictTo col T y) /
          tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) y) := by
      unfold cesub_pairW
      dsimp only
      rw [if_pos (by rw [hI1, hI2]), hI1]
    rw [hpw]
    unfold cesub_ratio
    exact cesub_mul_div_mul_le _ _ _ (cesub_tLaw_nonneg p hp.1 _ _)
      (mul_nonneg (cesub_tLaw_nonneg p hp.1 _ _) (cesub_tLaw_nonneg p hp.1 _ _))
      (cesub_tLaw_nonneg p hp.1 _ _)
  · rw [if_neg hU]
    have hempty : Finset.univ.filter (fun x => restrictTo col (S ∪ T) x = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hU
      rw [← hx]
      exact cesub_res_sub col _ _ subset_rfl x
    have hz : tLaw p (restrictTo col (S ∪ T)) y = 0 := by
      unfold tLaw
      rw [hempty, Finset.sum_empty]
    rw [hz, zero_mul]

/-- The Gibbs-type sum over the union: `∑ p x · ratio(x_{S∪T}) ≤ 1`. -/
private lemma cesub_M_le_one (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) (S T : Finset κ) :
    ∑ x, p x * cesub_ratio p col S T (restrictTo col (S ∪ T) x) ≤ 1 := by
  rw [cesub_sum_mul_tLaw p (restrictTo col (S ∪ T)) (cesub_ratio p col S T)]
  let ψ : (ι → Bool) → (ι → Bool) × (ι → Bool) := fun y => (restrictTo col S y, restrictTo col T y)
  have hinj : Set.InjOn ψ ↑(Finset.univ.filter (fun y => restrictTo col (S ∪ T) y = y)) := by
    intro y hy y' hy' heq
    have hy1 : restrictTo col (S ∪ T) y = y := (Finset.mem_filter.mp hy).2
    have hy2 : restrictTo col (S ∪ T) y' = y' := (Finset.mem_filter.mp hy').2
    simp only [ψ, Prod.mk.injEq] at heq
    funext j
    rw [cesub_supp_or col S T y hy1 j, cesub_supp_or col S T y' hy2 j, congrFun heq.1 j,
      congrFun heq.2 j]
  calc ∑ y, tLaw p (restrictTo col (S ∪ T)) y * cesub_ratio p col S T y
      ≤ ∑ y, (if restrictTo col (S ∪ T) y = y then cesub_pairW p col S T (ψ y) else 0) :=
        Finset.sum_le_sum fun y _ => cesub_pointwise p hp col S T y
    _ = ∑ y ∈ Finset.univ.filter (fun y => restrictTo col (S ∪ T) y = y), cesub_pairW p col S T (ψ y) := by
        rw [Finset.sum_filter]
    _ = ∑ q ∈ (Finset.univ.filter (fun y => restrictTo col (S ∪ T) y = y)).image ψ, cesub_pairW p col S T q :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ q, cesub_pairW p col S T q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => cesub_pairW_nonneg p hp.1 col S T q)
    _ ≤ 1 := cesub_sum_pairW_le p hp col S T

/-- Entropy of a marginal as an input average. -/
private lemma cesub_margEnt_eq (p : (ι → Bool) → ℝ) (col : ι → κ) (R : Finset κ) :
    margEnt p col R = -∑ x, p x * Real.log (tLaw p (restrictTo col R) (restrictTo col R x)) := by
  have h : ∑ x, p x * Real.log (tLaw p (restrictTo col R) (restrictTo col R x)) =
      ∑ t, tLaw p (restrictTo col R) t * Real.log (tLaw p (restrictTo col R) t) :=
    cesub_sum_mul_tLaw p (restrictTo col R) (fun t => Real.log (tLaw p (restrictTo col R) t))
  rw [h]
  simp only [margEnt, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- Submodularity of the marginal entropy, from the Gibbs-type bound `cesub_M_le_one`. -/
theorem cell_margEnt_submod (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) (S T : Finset κ) :
    margEnt p col (S ∪ T) + margEnt p col (S ∩ T) ≤ margEnt p col S + margEnt p col T := by
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT : T ⊆ S ∪ T := Finset.subset_union_right
  have hI : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  -- pointwise Gibbs inequality on inputs
  have hpt : ∀ x, p x - p x * cesub_ratio p col S T (restrictTo col (S ∪ T) x) ≤
      p x * (Real.log (tLaw p (restrictTo col (S ∪ T)) (restrictTo col (S ∪ T) x)) +
        Real.log (tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) x)) -
        Real.log (tLaw p (restrictTo col S) (restrictTo col S x)) -
        Real.log (tLaw p (restrictTo col T) (restrictTo col T x))) := by
    intro x
    rcases (hp.1 x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hQU : 0 < tLaw p (restrictTo col (S ∪ T)) (restrictTo col (S ∪ T) x) :=
        lt_of_lt_of_le h0 (cesub_le_tLaw p hp.1 _ x)
      have hQI : 0 < tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) x) :=
        lt_of_lt_of_le h0 (cesub_le_tLaw p hp.1 _ x)
      have hQS : 0 < tLaw p (restrictTo col S) (restrictTo col S x) :=
        lt_of_lt_of_le h0 (cesub_le_tLaw p hp.1 _ x)
      have hQT : 0 < tLaw p (restrictTo col T) (restrictTo col T x) :=
        lt_of_lt_of_le h0 (cesub_le_tLaw p hp.1 _ x)
      have hG : cesub_ratio p col S T (restrictTo col (S ∪ T) x) =
          tLaw p (restrictTo col S) (restrictTo col S x) * tLaw p (restrictTo col T) (restrictTo col T x) /
            (tLaw p (restrictTo col (S ∪ T)) (restrictTo col (S ∪ T) x) *
              tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) x)) := by
        unfold cesub_ratio
        rw [cesub_res_sub col _ _ hS x, cesub_res_sub col _ _ hT x, cesub_res_sub col _ _ hI x]
      have hgib := cesub_log_ge _ _ _ _ hQU hQI hQS hQT
      rw [hG]
      have := mul_le_mul_of_nonneg_left hgib h0.le
      linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (ι → Bool))) => hpt x)
  rw [Finset.sum_sub_distrib, hp.2] at hsum
  have hM := cesub_M_le_one p hp col S T
  have hsplit : ∑ x, p x * (Real.log (tLaw p (restrictTo col (S ∪ T)) (restrictTo col (S ∪ T) x)) +
        Real.log (tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) x)) -
        Real.log (tLaw p (restrictTo col S) (restrictTo col S x)) -
        Real.log (tLaw p (restrictTo col T) (restrictTo col T x))) =
      ∑ x, p x * Real.log (tLaw p (restrictTo col (S ∪ T)) (restrictTo col (S ∪ T) x)) +
        ∑ x, p x * Real.log (tLaw p (restrictTo col (S ∩ T)) (restrictTo col (S ∩ T) x)) -
        ∑ x, p x * Real.log (tLaw p (restrictTo col S) (restrictTo col S x)) -
        ∑ x, p x * Real.log (tLaw p (restrictTo col T) (restrictTo col T x)) := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit] at hsum
  rw [cesub_margEnt_eq, cesub_margEnt_eq, cesub_margEnt_eq, cesub_margEnt_eq]
  linarith

end GwExponent.Algebra

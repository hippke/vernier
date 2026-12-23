-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevLinear
import GwExponent.Algebra.ValWalshOrth

/-!
# Gram-Schmidt for the null inner product: every finite span has an orthonormal basis

Source: LEVELSET.md Thm A ("Let v_1, ..., v_R be an orthonormal basis of V"); needed to state Thm A for the
span of arbitrary A-side factors.

Statement (`lev_exists_orthonormal`). For `a : Fin M → (ι → Bool) → ℝ` there are `R ≤ M` and a
null-orthonormal `v : Fin R → _` with `span (range v) = span (range a)`.

Plan (induction on `M`, `Fin.consInduction` or `induction M` with `Fin.cons`/`Fin.snoc`).
* `M = 0`: `R = 0`, both spans are `⊥` (`Set.range_eq_empty`, `Submodule.span_empty`).
* Step: write `a = Fin.cons a₀ a'` (`Fin.cons_self_tail`); by induction `v'` (length `R'`) orthonormal with
  `span v' = span a'`. Put `r := a₀ - ∑_i nullIp a₀ (v'_i) • v'_i` (so `nullIp r (v'_i) = 0`).
  - If `nullIp r r = 0` then `r = 0`: `nullIp r r = ∑ₓ nullLaw x · r x²` and `nullLaw x = (1/2)^{card ι} > 0`
    (`nullLaw_eq` in `ValWalshOrth`, or unfold `prodLaw`), `Finset.sum_eq_zero_iff_of_nonneg`. Then
    `a₀ ∈ span v'`, keep `v := v'` (`R = R' ≤ M`).
  - Else `v := Fin.cons (r / √(nullIp r r)) v'` (`R = R' + 1`); orthonormality by `Fin.cases` on both indices.
  Spans: `Fin.range_cons` (`Set.range (Fin.cons x f) = insert x (Set.range f)`), `Submodule.span_insert`,
  and `a₀ ∈ span (r̂ :: v')`, `r̂ ∈ span (a₀ :: a')` (`Submodule.mem_sup`, `Submodule.mem_span_singleton`).
  Bilinearity of `nullIp`: unfold `nullIp`, `mlExt`, `expect`; `Finset.sum_add_distrib`, `Finset.mul_sum`.
Difficulty: the hardest generic package of this part (estimate 150-250 lines).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The null inner product of `f` with itself is the weighted sum of squares with the constant
weight `(1/2)^|ι|` of the null law. -/
private lemma lev_gs_nullIp_self (f : (ι → Bool) → ℝ) :
    nullIp f f = ∑ x, (1 / 2 : ℝ) ^ Fintype.card ι * (f x * f x) := by
  simp only [nullIp, mlExt, Streaming.expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (· * (f x * f x)) (nullLaw_eq x)

/-- The null norm of a function is nonnegative. -/
private lemma lev_gs_nullIp_self_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ nullIp f f := by
  rw [lev_gs_nullIp_self]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (mul_self_nonneg _)

/-- A function with zero null norm vanishes: the null weights are positive. -/
private lemma lev_gs_eq_zero_of_nullIp_self (f : (ι → Bool) → ℝ) (h : nullIp f f = 0) : f = 0 := by
  rw [lev_gs_nullIp_self] at h
  have hw : ∀ x ∈ (univ : Finset (ι → Bool)),
      0 ≤ (1 / 2 : ℝ) ^ Fintype.card ι * (f x * f x) := fun _ _ =>
    mul_nonneg (by positivity) (mul_self_nonneg _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h
  funext x
  rcases mul_eq_zero.1 (h2 x (Finset.mem_univ x)) with h3 | h3
  · exact absurd h3 (pow_ne_zero _ (by norm_num))
  · exact mul_self_eq_zero.1 h3

/-- Scalar factor on the first argument moves out of the null inner product. -/
private lemma lev_gs_nullIp_cmul_left (c : ℝ) (f g : (ι → Bool) → ℝ) :
    nullIp (fun x => c * f x) g = c * nullIp f g := by
  simp only [nullIp, mlExt, Streaming.expect]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Scalar factors on both arguments of the null inner product. -/
private lemma lev_gs_nullIp_mul (c d : ℝ) (f g : (ι → Bool) → ℝ) :
    nullIp (fun x => c * f x) (fun x => d * g x) = c * d * nullIp f g := by
  simp only [nullIp, mlExt, Streaming.expect]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The null inner product is symmetric. -/
private lemma lev_gs_nullIp_comm (f g : (ι → Bool) → ℝ) : nullIp f g = nullIp g f :=
  congrArg (fun h => mlExt h 0) (funext fun x => mul_comm _ _)

/-- The null inner product is linear in the first argument over a finite sum. -/
private lemma lev_gs_nullIp_sum_left {R : ℕ} (c : Fin R → ℝ) (f : Fin R → (ι → Bool) → ℝ)
    (g : (ι → Bool) → ℝ) :
    nullIp (fun x => ∑ i, c i * f i x) g = ∑ i, c i * nullIp (f i) g := by
  have h : ∀ x, (∑ i, c i * f i x) * g x = ∑ i, c i * (f i x * g x) := fun x => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold nullIp
  simp only [h]
  exact lev_mlExt_lin c (fun i x => f i x * g x) 0

/-- The null inner product is additive in the first argument (difference form). -/
private lemma lev_gs_nullIp_sub_left (f g k : (ι → Bool) → ℝ) :
    nullIp (fun x => f x - g x) k = nullIp f k - nullIp g k := by
  simp only [nullIp, mlExt, Streaming.expect]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Two families spanning each other's members have the same span. -/
private lemma lev_gs_span_eq {n m : ℕ} (u : Fin n → (ι → Bool) → ℝ) (w : Fin m → (ι → Bool) → ℝ)
    (h1 : ∀ i, u i ∈ Submodule.span ℝ (Set.range w)) (h2 : ∀ j, w j ∈ Submodule.span ℝ (Set.range u)) :
    Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range w) :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1))
    (Submodule.span_le.2 (Set.range_subset_iff.2 h2))

theorem lev_exists_orthonormal {M : ℕ} (a : Fin M → (ι → Bool) → ℝ) :
    ∃ (R : ℕ) (v : Fin R → (ι → Bool) → ℝ), R ≤ M ∧ NullOrthonormal v ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range a) := by
  revert a
  induction M with
  | zero =>
    intro a
    refine ⟨0, fun i => Fin.elim0 i, le_refl _, fun i => Fin.elim0 i, ?_⟩
    simp
  | succ M ih =>
    intro a
    obtain ⟨R', v', hR', hv', hspan'⟩ := ih (fun i => a i.succ)
    have hsub : Submodule.span ℝ (Set.range (fun i : Fin M => a i.succ))
        ≤ Submodule.span ℝ (Set.range a) :=
      Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨i.succ, rfl⟩)
    have hsub' : ∀ j : Fin M, a j.succ ∈ Submodule.span ℝ (Set.range v') := by
      intro j
      rw [hspan']
      exact Submodule.subset_span (Set.mem_range_self j)
    have hv'span : ∀ i, v' i ∈ Submodule.span ℝ (Set.range a) := by
      intro i
      refine hsub ?_
      rw [← hspan']
      exact Submodule.subset_span (Set.mem_range_self i)
    have hv2 : ∀ i k, nullIp (v' i) (v' k) = if i = k then 1 else 0 := hv'
    obtain ⟨c, hc⟩ : ∃ c : Fin R' → ℝ, ∀ i, c i = nullIp (a 0) (v' i) :=
      ⟨fun i => nullIp (a 0) (v' i), fun i => rfl⟩
    obtain ⟨r, hr_def⟩ : ∃ r : (ι → Bool) → ℝ, r = a 0 - ∑ i, c i • v' i := ⟨_, rfl⟩
    have hr_pt : r = fun x => a 0 x - ∑ i, c i * v' i x := by
      rw [hr_def]
      funext x
      simp [Finset.sum_apply]
    have hr_mem : r ∈ Submodule.span ℝ (Set.range a) := by
      rw [hr_def]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self 0))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv'span i))
    have hrv : ∀ k, nullIp r (v' k) = 0 := by
      intro k
      rw [hr_pt, lev_gs_nullIp_sub_left, lev_gs_nullIp_sum_left]
      simp [hv2, hc]
    by_cases hz : nullIp r r = 0
    · -- `r = 0`: the new vector is in the span of the previous ones, keep `v'`.
      have hr0 : r = 0 := lev_gs_eq_zero_of_nullIp_self r hz
      have ha0 : a 0 = ∑ i, c i • v' i := by
        rw [hr_def] at hr0
        exact sub_eq_zero.1 hr0
      have ha0span : a 0 ∈ Submodule.span ℝ (Set.range v') := by
        rw [ha0]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      refine ⟨R', v', Nat.le_succ_of_le hR', hv', ?_⟩
      exact lev_gs_span_eq v' a hv'span (fun j => Fin.cases ha0span (fun i => hsub' i) j)
    · -- `r ≠ 0`: normalise `r` and prepend it to `v'`.
      have hpos : 0 < nullIp r r := lt_of_le_of_ne (lev_gs_nullIp_self_nonneg r) (Ne.symm hz)
      obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Real.sqrt (nullIp r r) := ⟨_, rfl⟩
      have hn_pos : 0 < n := by
        rw [hn]
        exact Real.sqrt_pos.2 hpos
      have hn0 : n ≠ 0 := hn_pos.ne'
      have hnn : n * n = nullIp r r := by
        rw [hn]
        exact Real.mul_self_sqrt hpos.le
      obtain ⟨u, hu⟩ : ∃ u : (ι → Bool) → ℝ, u = n⁻¹ • r := ⟨_, rfl⟩
      have hu_fun : u = fun x => n⁻¹ * r x := by
        rw [hu]
        funext x
        simp
      have hu_span : u ∈ Submodule.span ℝ (Set.range a) := by
        rw [hu]
        exact Submodule.smul_mem _ _ hr_mem
      obtain ⟨w, hw⟩ : ∃ w : Fin (R' + 1) → (ι → Bool) → ℝ, w = Fin.cons u v' := ⟨_, rfl⟩
      have hw0 : w 0 = u := by
        rw [hw]
        simp
      have hwS : ∀ i, w i.succ = v' i := fun i => by
        rw [hw]
        simp
      have hw_on : NullOrthonormal w := by
        intro p q
        refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
        · rw [hw0, if_pos rfl, hu_fun, lev_gs_nullIp_mul, ← hnn]
          field_simp
        · rw [hw0, hwS, if_neg (Fin.succ_ne_zero j).symm, hu_fun, lev_gs_nullIp_cmul_left, hrv j, mul_zero]
        · rw [hwS, hw0, if_neg (Fin.succ_ne_zero i), lev_gs_nullIp_comm, hu_fun, lev_gs_nullIp_cmul_left,
            hrv i, mul_zero]
        · rw [hwS, hwS]
          simp only [Fin.succ_inj]
          exact hv2 i j
      have hsubw : Submodule.span ℝ (Set.range v') ≤ Submodule.span ℝ (Set.range w) :=
        Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨i.succ, hwS i⟩)
      have hw_mem : ∀ p, w p ∈ Submodule.span ℝ (Set.range a) := by
        intro p
        refine Fin.cases ?_ (fun i => ?_) p
        · rw [hw0]
          exact hu_span
        · rw [hwS]
          exact hv'span i
      have hu_w : u ∈ Submodule.span ℝ (Set.range w) := by
        rw [← hw0]
        exact Submodule.subset_span (Set.mem_range_self 0)
      have hv'w : ∀ i, v' i ∈ Submodule.span ℝ (Set.range w) := fun i => by
        rw [← hwS i]
        exact Submodule.subset_span (Set.mem_range_self _)
      have ha0mem : a 0 ∈ Submodule.span ℝ (Set.range w) := by
        have hr_eq : r = n • u := by
          rw [hu, smul_inv_smul₀ hn0]
        have ha0eq : a 0 = r + ∑ i, c i • v' i := by
          rw [hr_def, sub_add_cancel]
        rw [ha0eq, hr_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu_w)
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv'w i))
      refine ⟨R' + 1, w, Nat.succ_le_succ hR', hw_on, ?_⟩
      exact lev_gs_span_eq w a hw_mem (fun j => Fin.cases ha0mem (fun i => hsubw (hsub' i)) j)

end GwExponent.Algebra

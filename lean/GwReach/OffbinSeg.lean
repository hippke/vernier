-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Elementary facts of the per-segment true-MGF off-bin law `offbin_seg/3`

The law bounds the detection power of per-detector power stages from below through the TRUE per-segment moment
generating function of the (random-offset) per-segment power, instead of the per-segment worst case. The law
`offbin_seg/3` combines three steps; this file proves the elementary facts each step rests on. Probabilities are
modelled as finite distributions: weights `p i ≥ 0` with `∑ i, p i = 1` on a finite type `ι`, and real random
variables are functions `ι → ℝ`.

* `holder_mgf`: generalised Hölder inequality for moment generating functions: for convex weights `λ k`,
  `E exp (∑ k, λ k X_k) ≤ ∏ k, (E exp X_k) ^ λ k` (the cumulant generating function is convex in the random
  variable). Applied over the vertices of a tetrahedron of orientation (Stokes) vectors enclosing the source's
  orientation, it bounds the true per-segment MGF at any interior orientation by the vertex MGFs.
* `affine_combo`: the per-segment power is affine in the Stokes vector, `t + a ⬝ u`, so for `u = ∑ k, λ k • e k`
  with `∑ λ = 1` it decomposes exactly as `∑ k, λ k (t + a ⬝ e k)` over the vertices — this is what makes
  `holder_mgf` applicable.
* `prod_indep_mgf`: for independent segments (a product of finite distributions), the MGF of the summed power
  factorises into the product of the per-segment MGFs.
* `chernoff_lower_tail`: Chernoff bound on the lower tail, `P (T < x) ≤ exp (θ x) E exp (-θ T)` for `θ ≥ 0`.
* `stair_pointwise`, `stair_lower`: layer-cake staircase: for a nondecreasing `f ≥ 0` (the detection
  probability as a function of the summed power) and a grid `x 0 < … < x m`,
  `E f (T) ≥ f (x 0) S 0 + ∑ j, (f (x (j+1)) - f (x j)) S (j+1)` with `S j = P (x j ≤ T)`.
* `stair_mono`, `stair_lower_of_le`: the staircase is monotone in each `S j` (its coefficients are `≥ 0`), so the
  Chernoff lower bounds `L j ≤ S j` may be substituted and still give a lower bound on the detection power.
-/

open Finset

namespace GwReach.OffbinSeg

/-- Generalised Hölder inequality for moment generating functions of a finite distribution. -/
theorem holder_mgf {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (lam : Fin n → ℝ) (hl : ∀ k, 0 ≤ lam k) (hl1 : ∑ k, lam k = 1)
    (X : Fin n → ι → ℝ) :
    ∑ i, p i * Real.exp (∑ k, lam k * X k i) ≤ ∏ k, (∑ i, p i * Real.exp (X k i)) ^ (lam k) := by
  obtain ⟨M, hM⟩ : ∃ M : Fin n → ℝ, M = fun k => ∑ i, p i * Real.exp (X k i) := ⟨_, rfl⟩
  have hMk : ∀ k, ∑ i, p i * Real.exp (X k i) = M k := fun k => by rw [hM]
  simp only [hMk]
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < p i := by
    by_contra h
    push Not at h
    have : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  have hMpos : ∀ k, 0 < M k := by
    intro k
    rw [← hMk]
    calc 0 < p i0 * Real.exp (X k i0) := mul_pos hi0 (Real.exp_pos _)
      _ ≤ ∑ i, p i * Real.exp (X k i) :=
        Finset.single_le_sum (f := fun i => p i * Real.exp (X k i))
          (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le) (Finset.mem_univ i0)
  have key : ∀ i, Real.exp (∑ k, lam k * X k i)
      = (∏ k, M k ^ lam k) * ∏ k, (Real.exp (X k i) / M k) ^ lam k := by
    intro i
    rw [← Finset.prod_mul_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Real.div_rpow (Real.exp_pos _).le (hMpos k).le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hMpos k) _).ne', ← Real.exp_mul, mul_comm]
  have amgm : ∀ i, ∏ k, (Real.exp (X k i) / M k) ^ lam k
      ≤ ∑ k, lam k * (Real.exp (X k i) / M k) := fun i =>
    Real.geom_mean_le_arith_mean_weighted univ lam _ (fun k _ => hl k) hl1
      (fun k _ => div_nonneg (Real.exp_pos _).le (hMpos k).le)
  have hP : 0 ≤ ∏ k, M k ^ lam k :=
    Finset.prod_nonneg (fun k _ => (Real.rpow_pos_of_pos (hMpos k) _).le)
  calc ∑ i, p i * Real.exp (∑ k, lam k * X k i)
      = (∏ k, M k ^ lam k) * ∑ i, p i * ∏ k, (Real.exp (X k i) / M k) ^ lam k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [key]; ring
    _ ≤ (∏ k, M k ^ lam k) * ∑ i, p i * ∑ k, lam k * (Real.exp (X k i) / M k) := by
        apply mul_le_mul_of_nonneg_left _ hP
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (amgm i) (hp i))
    _ = (∏ k, M k ^ lam k) * ∑ k, lam k * ((∑ i, p i * Real.exp (X k i)) / M k) := by
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
        ring
    _ = ∏ k, M k ^ lam k := by
        have h1 : ∀ k, lam k * ((∑ i, p i * Real.exp (X k i)) / M k) = lam k := fun k => by
          rw [hMk, div_self (hMpos k).ne', mul_one]
        simp_rw [h1, hl1, mul_one]

/-- Chernoff bound on the lower tail of a finite distribution. -/
theorem chernoff_lower_tail {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (T : ι → ℝ) (x θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ i ∈ univ.filter (fun i => T i < x), p i
      ≤ Real.exp (θ * x) * ∑ i, p i * Real.exp (-θ * T i) := by
  rw [Finset.mul_sum]
  calc ∑ i ∈ univ.filter (fun i => T i < x), p i
      ≤ ∑ i ∈ univ.filter (fun i => T i < x), Real.exp (θ * x) * (p i * Real.exp (-θ * T i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hTi : T i < x := (Finset.mem_filter.mp hi).2
        have h1 : 1 ≤ Real.exp (θ * x) * Real.exp (-θ * T i) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith
        nlinarith [hp i]
    _ ≤ ∑ i, Real.exp (θ * x) * (p i * Real.exp (-θ * T i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp i) (Real.exp_pos _).le))

/-- Pointwise staircase: for nondecreasing `f ≥ 0` and a monotone grid, the staircase function lies below `f`,
and equals `f (x (last m))` once the last grid point is reached. -/
theorem stair_pointwise (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ y, 0 ≤ f y) :
    ∀ (m : ℕ) (x : Fin (m + 1) → ℝ), Monotone x → ∀ t : ℝ,
      (f (x 0) * (if x 0 ≤ t then 1 else 0)
          + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * (if x j.succ ≤ t then 1 else 0) ≤ f t)
      ∧ (x (Fin.last m) ≤ t →
          f (x 0) * (if x 0 ≤ t then 1 else 0)
            + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * (if x j.succ ≤ t then 1 else 0)
            = f (x (Fin.last m))) := by
  intro m
  induction m with
  | zero =>
    intro x _ t
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    refine ⟨?_, fun h => ?_⟩
    · split_ifs with h
      · simpa using hf h
      · simpa using hf0 t
    · have h0 : (Fin.last 0) = 0 := rfl
      rw [h0] at h ⊢
      simp [h]
  | succ m ih =>
    intro x hx t
    have hx' : Monotone (fun j : Fin (m + 1) => x j.castSucc) :=
      fun a b hab => hx (Fin.castSucc_le_castSucc_iff.mpr hab)
    obtain ⟨ih1, ih2⟩ := ih (fun j => x j.castSucc) hx' t
    simp only [Fin.castSucc_zero] at ih1 ih2
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    by_cases hlast : x (Fin.last (m + 1)) ≤ t
    · have hprev : x (Fin.last m).castSucc ≤ t :=
        le_trans (hx (Fin.le_last _)) hlast
      simp only [hlast, ↓reduceIte, mul_one]
      have hE := ih2 hprev
      have hfl := hf hlast
      rw [← add_assoc]
      -- `erw`: the `0 : Fin (m + 2)` produced by `Fin.castSucc_zero` in `hE` differs from the goal's up to instances
      constructor
      · erw [hE]; simpa using hfl
      · intro _; erw [hE]; ring_nf
    · simp only [hlast, ↓reduceIte, mul_zero, add_zero]
      exact ⟨ih1, fun h => h.elim⟩

/-- Layer-cake staircase lower bound on the expectation of a nondecreasing nonnegative function. -/
theorem stair_lower {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (T : ι → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ y, 0 ≤ f y) {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hx : StrictMono x) (S : Fin (m + 1) → ℝ)
    (hS : ∀ j, S j = ∑ i ∈ univ.filter (fun i => x j ≤ T i), p i) :
    f (x 0) * S 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * S j.succ
      ≤ ∑ i, p i * f (T i) := by
  have hpt := fun i => (stair_pointwise f hf hf0 m x hx.monotone (T i)).1
  calc f (x 0) * S 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * S j.succ
      = ∑ i, p i * (f (x 0) * (if x 0 ≤ T i then 1 else 0)
          + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * (if x j.succ ≤ T i then 1 else 0)) := by
        simp only [hS, Finset.sum_filter, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          split_ifs <;> ring
    _ ≤ ∑ i, p i * f (T i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp i))

/-- The staircase is monotone in the tail probabilities: lower bounds may be substituted. -/
theorem stair_mono (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ y, 0 ≤ f y) {m : ℕ}
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x) (L S : Fin (m + 1) → ℝ) (hLS : ∀ j, L j ≤ S j) :
    f (x 0) * L 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * L j.succ
      ≤ f (x 0) * S 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * S j.succ := by
  apply add_le_add (mul_le_mul_of_nonneg_left (hLS 0) (hf0 _))
  refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLS _) ?_)
  exact sub_nonneg.mpr (hf (hx.monotone (Fin.castSucc_le_succ j)))

/-- Staircase with substituted lower bounds of the tail probabilities. -/
theorem stair_lower_of_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (T : ι → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ y, 0 ≤ f y) {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hx : StrictMono x) (L : Fin (m + 1) → ℝ)
    (hL : ∀ j, L j ≤ ∑ i ∈ univ.filter (fun i => x j ≤ T i), p i) :
    f (x 0) * L 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * L j.succ
      ≤ ∑ i, p i * f (T i) :=
  le_trans (stair_mono f hf hf0 x hx L _ hL) (stair_lower p hp T f hf hf0 x hx _ (fun _ => rfl))

/-- An affine function of the Stokes vector decomposes exactly over convex (affine) vertex weights. -/
theorem affine_combo {d N : ℕ} (t : ℝ) (a u : Fin d → ℝ) (e : Fin N → Fin d → ℝ)
    (lam : Fin N → ℝ) (hl1 : ∑ k, lam k = 1) (hu : u = ∑ k, lam k • e k) :
    t + ∑ c, a c * u c = ∑ k, lam k * (t + ∑ c, a c * e k c) := by
  subst hu
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [← Finset.sum_mul, hl1, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

/-- Independent segments: the MGF of the summed power factorises over segments. -/
theorem prod_indep_mgf {σ : Type*} [Fintype σ] [DecidableEq σ] {Ω : σ → Type*}
    [∀ s, Fintype (Ω s)] (p : ∀ s, Ω s → ℝ) (Y : ∀ s, Ω s → ℝ) (θ : ℝ) :
    ∑ ω : (∀ s, Ω s), (∏ s, p s (ω s)) * Real.exp (-θ * ∑ s, Y s (ω s))
      = ∏ s, ∑ w : Ω s, p s w * Real.exp (-θ * Y s w) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]

end GwReach.OffbinSeg

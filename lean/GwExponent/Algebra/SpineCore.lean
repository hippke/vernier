-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineWords

/-!
# Isometric cores: projection and Bessel along a block split (package `SpineCore`)

Let `ψ : Fin s → (Fin a → ι) → ℝ` be orthonormal-or-zero (ONZ). If `F` on words of length `a + b` lies in
`span(ψ) ⊗ (words of length b)`, then `F(u ++ v) = ∑_k ψ_k(u) φ_k(v)` with `φ_k(v) = ∑_u ψ_k(u) F(u ++ v)`, and in any
case (Bessel) `∑_k ‖φ_k‖² ≤ ‖F‖²`. With `F = ψ'_{k'}` (the next level's ONZ family) the `φ_k` are the core entries
`coreT ψ ψ' k k'`, and the total core budget is `∑_{k,k'} ‖φ_{kk'}‖² ≤ s` (MLS Lemma 4.1: "sum_{k,k'} ||phi||² = r_t";
we only need `≤`, which needs no nesting).

Proof plan.
* `onz_proj`: write `x = ∑_k c_k ψ_k`; then `wInner (ψ k) x = c_k ‖ψ_k‖²` by orthogonality; for `‖ψ_k‖² = 1` this is
  `c_k`, for `‖ψ_k‖² = 0` the vector `ψ_k` is zero (`Finset.sum_eq_zero_iff_of_nonneg` on squares), so both
  sides' `k`-terms vanish.
* `onz_bessel`: expand `0 ≤ wInner r r` with `r = x - ∑_k ⟨ψ_k, x⟩ ψ_k`; use orthogonality and `‖ψ_k‖² ≤ 1`.
  (Or: `⟨ψ_k,x⟩² ≤ …` via the Gram matrix being a 0/1 diagonal.)
* `onz_proj_append`, `onz_bessel_append`: apply the two lemmas for each fixed `v` to `x = fun u => F (Fin.append u v)`
  and sum over `v` (`tNormSq_append`).
* `core_budget`: `onz_bessel_append` for `F = ψ' k'`, then `tNormSq (ψ' k') ≤ 1` (ONZ, `wInner_self`), sum over `k'`
  (`Finset.sum_comm`, `Finset.card_fin`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `wInner` is symmetric. -/
private theorem sc_wInner_comm {n : ℕ} (F G : (Fin n → ι) → ℝ) : wInner F G = wInner G F := by
  unfold wInner
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

omit [DecidableEq ι] in
/-- Inner product of a linear combination with a fixed tensor: `⟨∑_k c_k ψ_k, x⟩ = ∑_k c_k ⟨ψ_k, x⟩`. -/
private theorem sc_wInner_sum_left {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (c : Fin s → ℝ)
    (x : (Fin n → ι) → ℝ) :
    wInner (fun u => ∑ k, c k * ψ k u) x = ∑ k, c k * wInner (ψ k) x := by
  unfold wInner
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

omit [DecidableEq ι] in
/-- For an orthogonal family, `⟨ψ_k, ∑_{k'} c_{k'} ψ_{k'}⟩ = c_k ‖ψ_k‖²`. -/
private theorem sc_wInner_self_comb {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ)
    (c : Fin s → ℝ) (k : Fin s) :
    wInner (ψ k) (fun u => ∑ k', c k' * ψ k' u) = c k * wInner (ψ k) (ψ k) := by
  rw [sc_wInner_comm, sc_wInner_sum_left]
  rw [Finset.sum_eq_single k]
  · intro b _ hb
    rw [hψ.1 b k hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Gram identity: `‖∑_k c_k ψ_k‖² = ∑_k c_k² ‖ψ_k‖²` for an orthogonal family. -/
private theorem sc_wInner_comb_self {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ)
    (c : Fin s → ℝ) :
    wInner (fun u => ∑ k, c k * ψ k u) (fun u => ∑ k, c k * ψ k u)
      = ∑ k, c k * (c k * wInner (ψ k) (ψ k)) := by
  rw [sc_wInner_sum_left]
  exact Finset.sum_congr rfl fun k _ => by rw [sc_wInner_self_comb hψ c k]

omit [DecidableEq ι] in
/-- A vector with `‖ψ_k‖² = 0` vanishes pointwise. -/
private theorem sc_apply_zero_of_wInner_zero {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (k : Fin s)
    (h : wInner (ψ k) (ψ k) = 0) (u : Fin n → ι) : ψ k u = 0 := by
  have h2 : ∑ w, ψ k w * ψ k w = 0 := h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_self_nonneg (ψ k w))).1 h2 u
    (Finset.mem_univ u)
  exact mul_self_eq_zero.1 this

omit [DecidableEq ι] in
/-- Expansion of the squared norm of a difference. -/
private theorem sc_wInner_sub_sq {n : ℕ} (F G : (Fin n → ι) → ℝ) :
    wInner (fun u => F u - G u) (fun u => F u - G u)
      = wInner F F - 2 * wInner F G + wInner G G := by
  unfold wInner
  calc ∑ w, (F w - G w) * (F w - G w)
      = ∑ w, (F w * F w - 2 * (F w * G w) + G w * G w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w, F w * F w - 2 * ∑ w, F w * G w + ∑ w, G w * G w := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem onz_proj {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (c : Fin s → ℝ) (u : Fin n → ι) :
    ∑ k, c k * ψ k u = ∑ k, wInner (ψ k) (fun u' => ∑ k', c k' * ψ k' u') * ψ k u := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sc_wInner_self_comb hψ c k]
  rcases hψ.2 k with h | h
  · simp [h, sc_apply_zero_of_wInner_zero k h u]
  · rw [h, mul_one]

theorem onz_bessel {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (x : (Fin n → ι) → ℝ) :
    ∑ k, wInner (ψ k) x ^ 2 ≤ wInner x x := by
  set a : Fin s → ℝ := fun k => wInner (ψ k) x with ha
  set g : (Fin n → ι) → ℝ := fun u => ∑ k, a k * ψ k u with hg
  have hnonneg : 0 ≤ wInner (fun u => x u - g u) (fun u => x u - g u) := by
    unfold wInner
    exact Finset.sum_nonneg fun u _ => mul_self_nonneg _
  rw [sc_wInner_sub_sq] at hnonneg
  have hxg : wInner x g = ∑ k, a k * a k := by
    rw [sc_wInner_comm, hg, sc_wInner_sum_left]
  have hgg : wInner g g = ∑ k, a k * (a k * wInner (ψ k) (ψ k)) :=
    sc_wInner_comb_self hψ a
  have hterm : ∑ k, a k * (a k * wInner (ψ k) (ψ k)) ≤ ∑ k, a k ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    rcases hψ.2 k with h | h
    · rw [h]; nlinarith [sq_nonneg (a k)]
    · rw [h]; exact le_of_eq (by ring)
  show ∑ k, a k ^ 2 ≤ wInner x x
  rw [hxg, hgg] at hnonneg
  have hS : ∑ k, a k * a k = ∑ k, a k ^ 2 :=
    Finset.sum_congr rfl fun k _ => (sq (a k)).symm
  rw [hS] at hnonneg
  linarith

theorem onz_proj_append {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ)
    (F : (Fin (a + b) → ι) → ℝ)
    (hrep : ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, F (Fin.append u v) = ∑ k, ψ k u * R k v)
    (u : Fin a → ι) (v : Fin b → ι) :
    F (Fin.append u v) = ∑ k, ψ k u * ∑ u' : Fin a → ι, ψ k u' * F (Fin.append u' v) := by
  obtain ⟨R, hR⟩ := hrep
  have hfun : (fun u' => ∑ k', R k' v * ψ k' u') = fun u' => F (Fin.append u' v) := by
    funext u'
    rw [hR u' v]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have key := onz_proj hψ (fun k => R k v) u
  rw [hR u v]
  calc ∑ k, ψ k u * R k v
      = ∑ k, R k v * ψ k u := Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = ∑ k, wInner (ψ k) (fun u' => ∑ k', R k' v * ψ k' u') * ψ k u := key
    _ = ∑ k, ψ k u * ∑ u' : Fin a → ι, ψ k u' * F (Fin.append u' v) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hfun]
        unfold wInner
        ring

theorem onz_bessel_append {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ)
    (F : (Fin (a + b) → ι) → ℝ) :
    ∑ k, ∑ v : Fin b → ι, (∑ u : Fin a → ι, ψ k u * F (Fin.append u v)) ^ 2 ≤ tNormSq F := by
  calc ∑ k, ∑ v : Fin b → ι, (∑ u : Fin a → ι, ψ k u * F (Fin.append u v)) ^ 2
      = ∑ v : Fin b → ι, ∑ k, (∑ u : Fin a → ι, ψ k u * F (Fin.append u v)) ^ 2 := Finset.sum_comm
    _ ≤ ∑ v : Fin b → ι, ∑ u : Fin a → ι, F (Fin.append u v) ^ 2 :=
        Finset.sum_le_sum fun v _ => by
          have h := onz_bessel hψ (fun u => F (Fin.append u v))
          have e : wInner (fun u => F (Fin.append u v)) (fun u => F (Fin.append u v))
              = ∑ u, F (Fin.append u v) ^ 2 :=
            Finset.sum_congr rfl fun u _ => (sq _).symm
          rw [e] at h
          exact h
    _ = tNormSq F := by
        rw [tNormSq_append]
        exact Finset.sum_comm

theorem tNormSq_le_one_of_onz {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (k : Fin s) :
    tNormSq (ψ k) ≤ 1 := by
  rw [← wInner_self]
  rcases hψ.2 k with h | h
  · rw [h]; exact zero_le_one
  · rw [h]

theorem core_budget {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ)
    {ψ' : Fin s → (Fin (a + b) → ι) → ℝ} (hψ' : IsONZ ψ') :
    ∑ k, ∑ k', tNormSq (coreT ψ ψ' k k') ≤ s := by
  calc ∑ k, ∑ k', tNormSq (coreT ψ ψ' k k')
      = ∑ k', ∑ k, tNormSq (coreT ψ ψ' k k') := Finset.sum_comm
    _ ≤ ∑ k', tNormSq (ψ' k') := Finset.sum_le_sum fun k' _ =>
        onz_bessel_append hψ (ψ' k') 
    _ ≤ ∑ _k' : Fin s, (1 : ℝ) := Finset.sum_le_sum fun k' _ => tNormSq_le_one_of_onz hψ' k'
    _ = s := by simp

end GwExponent.Algebra

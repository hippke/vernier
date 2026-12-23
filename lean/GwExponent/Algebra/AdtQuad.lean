-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtLinFoot

/-!
# Quadrature alarms via a net of directions (package `AdtQuad`, ADT Cor 4.3, quadrature case)

Source: `ADT.md` Cor 4.3 ("max_k (a cos φ_k + b sin φ_k) ≥ (a² + b²)^{1/2} cos(π/K)").

Statements (`K ≥ 3`, `φ_k = 2πk/K`).
* `quad_net`: for all real `a, b` there is `k : Fin K` with `√(a² + b²) cos(π/K) ≤ a cos φ_k + b sin φ_k`.
* `quad_event_sub`: `t > 0`, `t² ≤ ⟨u,x⟩² + ⟨v,x⟩²` implies `t cos(π/K) ≤ ⟨quadW u v K k, x⟩` for some `k`.
* `quad_footprint`: for means `μ0` with `|μ0| ≤ 1` and `|⟨w_k, μ0⟩| ≤ η ‖w_k‖` for all `k`:
  `P_{μ0}(t² ≤ ⟨u, sgn x⟩² + ⟨v, sgn x⟩²) ≤ ∑_k linRate (quadW u v K k) 0 (t cos(π/K)) η`; the exceptional set is
  `⋃_k linBad μ (quadW u v K k) η` (`K` linear alarms, `linBad_card` each).

Proof plan.
* `quad_net`: if `a = b = 0` any `k` (`0 ≤ 0`). Else write `(a, b) = r (cos α, sin α)` with `r = √(a²+b²)`, `α = arg (a + b i)`
  (`Complex.abs_mul_cos_arg`, `Complex.abs_mul_sin_arg`, `Complex.abs_apply`, `Complex.normSq`). Take
  `k = ⌊α K/(2π) + 1/2⌋ mod K` (`Int.emod_emod_of_dvd`, `Int.toNat`); then `|α - φ_k - 2π m| ≤ π/K` for some integer `m`
  (`Int.floor_le`, `Int.lt_floor_add_one`). `a cos φ + b sin φ = r cos(α - φ)` (`Real.cos_sub`), periodicity
  (`Real.cos_sub_int_mul_two_pi`), and `cos` is decreasing on `[0, π]` and even (`Real.cos_le_cos_of_nonneg_of_le_pi`,
  `Real.cos_abs`), `π/K ≤ π`.
* `quad_event_sub`: `quad_net` with `a = ⟨u,x⟩`, `b = ⟨v,x⟩`; `t ≤ √(a²+b²)` (`Real.le_sqrt`), `cos(π/K) ≥ 0`
  (`Real.cos_nonneg_of_mem_Icc`, `K ≥ 3`); `⟨quadW u v K k, x⟩ = a cos φ_k + b sin φ_k` (`Finset.sum_add_distrib`,
  `Finset.sum_mul`).
* `quad_footprint`: union bound over `k : Fin K` (event inclusion from `quad_event_sub`, `evProb` monotone and
  subadditive for `prodLaw ≥ 0`), then `linRate_bound` with `b = 0` for each `k`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the product law for `|μ| ≤ 1` (private copy, for this file). -/
private lemma quad_prodLaw_nonneg (μ : ι → ℝ) (hμ : ∀ i, |μ i| ≤ 1) (x : ι → Bool) :
    0 ≤ prodLaw μ x := by
  unfold prodLaw
  apply Finset.prod_nonneg
  intro j _
  have hs : |sgn (x j)| = 1 := by unfold sgn; split_ifs <;> norm_num
  have h1 : |μ j * sgn (x j)| ≤ 1 := by rw [abs_mul, hs, mul_one]; exact hμ j
  have h2 := (abs_le.mp h1).1
  exact div_nonneg (by linarith) (by norm_num)

/-- Union bound for `evProb` over a finite family of events, for nonnegative weights. -/
private lemma quad_evProb_union {α : Type*} [Fintype α] {K : ℕ} (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (A : α → Bool) (B : Fin K → α → Bool) (hAB : ∀ a, A a = true → ∃ k, B k a = true) :
    evProb p A ≤ ∑ k : Fin K, evProb p (B k) := by
  unfold evProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : A a = true
  · obtain ⟨k, hk⟩ := hAB a ha
    rw [if_pos ha]
    calc p a = (if B k a = true then p a else 0) := by rw [if_pos hk]
      _ ≤ ∑ k' : Fin K, (if B k' a = true then p a else 0) :=
          Finset.single_le_sum (f := fun k' : Fin K => if B k' a = true then p a else 0)
            (fun k' _ => by split_ifs <;> simp [hp a]) (Finset.mem_univ k)
  · rw [if_neg ha]
    exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hp a])

/-- Polar angle of a real pair: `(a, b) = ‖(a, b)‖ (cos α, sin α)`. -/
private lemma quad_polar (a b : ℝ) :
    ∃ α : ℝ, ‖(⟨a, b⟩ : ℂ)‖ * Real.cos α = a ∧ ‖(⟨a, b⟩ : ℂ)‖ * Real.sin α = b :=
  ⟨Complex.arg ⟨a, b⟩, Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

/-- The modulus of `(a, b)` is `√(a² + b²)`. -/
private lemma quad_norm (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  dsimp only
  ring

/-- Every angle is within `π/K` of a net direction `2πk/K`, so `cos(π/K) ≤ cos(α - 2πk/K)`. -/
private lemma quad_angle_net {K : ℕ} (hK : 3 ≤ K) (α : ℝ) :
    ∃ k : Fin K, Real.cos (Real.pi / K) ≤ Real.cos (α - 2 * Real.pi * k / K) := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKne : (K : ℝ) ≠ 0 := hK0.ne'
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  -- nearest integer `n` to `αK/(2π)`, and its residue `m` modulo `K`
  set n : ℤ := ⌊α * K / (2 * Real.pi) + 1 / 2⌋ with hn
  have hy1 : (n : ℝ) ≤ α * K / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hy2 : α * K / (2 * Real.pi) + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  set m : ℤ := n % K with hm
  set q : ℤ := n / K with hq
  have hnmq : n = m + K * q := by
    rw [hm, hq, Int.emod_def]
    ring
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hKz.ne'
  have hmK : m < K := Int.emod_lt_of_pos _ hKz
  have hnR : (n : ℝ) = (m : ℝ) + K * (q : ℝ) := by exact_mod_cast hnmq
  -- `|α - 2πn/K| ≤ π/K`
  have hθ : |α - 2 * Real.pi * n / K| ≤ Real.pi / K := by
    have key : α - 2 * Real.pi * n / K = (2 * Real.pi / K) * (α * K / (2 * Real.pi) - n) := by
      field_simp
    have hc : 0 < 2 * Real.pi / K := by positivity
    have hxn : |α * K / (2 * Real.pi) - n| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [key, abs_mul, abs_of_pos hc]
    calc 2 * Real.pi / K * |α * K / (2 * Real.pi) - n| ≤ 2 * Real.pi / K * (1 / 2) :=
          mul_le_mul_of_nonneg_left hxn hc.le
      _ = Real.pi / K := by ring
  have hπK : Real.pi / K ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  show Real.cos (Real.pi / K) ≤ Real.cos (α - 2 * Real.pi * ((m.toNat : ℕ) : ℝ) / K)
  have hmR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  rw [hmR]
  -- the net angle differs from `α - 2πn/K` by a multiple of `2π`
  have hφ : α - 2 * Real.pi * (m : ℝ) / K = (α - 2 * Real.pi * n / K) + (q : ℝ) * (2 * Real.pi) := by
    rw [hnR]
    field_simp
    ring
  rw [hφ, Real.cos_add_int_mul_two_pi]
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (α - 2 * Real.pi * n / K)) hπK hθ
  rw [Real.cos_abs] at hle
  exact hle

theorem quad_net {K : ℕ} (hK : 3 ≤ K) (a b : ℝ) :
    ∃ k : Fin K, Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (Real.pi / K) ≤
      a * Real.cos (2 * Real.pi * k / K) + b * Real.sin (2 * Real.pi * k / K) := by
  obtain ⟨α, hα1, hα2⟩ := quad_polar a b
  obtain ⟨k, hk⟩ := quad_angle_net hK α
  refine ⟨k, ?_⟩
  rw [quad_norm] at hα1 hα2
  have key : a * Real.cos (2 * Real.pi * k / K) + b * Real.sin (2 * Real.pi * k / K) =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (α - 2 * Real.pi * k / K) := by
    rw [Real.cos_sub]
    linear_combination (-Real.cos (2 * Real.pi * k / K)) * hα1 + (-Real.sin (2 * Real.pi * k / K)) * hα2
  rw [key]
  exact mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)

theorem quad_event_sub {K : ℕ} (hK : 3 ≤ K) (u v : ι → ℝ) {t : ℝ} (ht : 0 < t) (x : ι → Bool)
    (hx : t ^ 2 ≤ (∑ i, u i * sgn (x i)) ^ 2 + (∑ i, v i * sgn (x i)) ^ 2) :
    ∃ k : Fin K, t * Real.cos (Real.pi / K) ≤ ∑ i, quadW u v K k i * sgn (x i) := by
  obtain ⟨k, hk⟩ := quad_net hK (∑ i, u i * sgn (x i)) (∑ i, v i * sgn (x i))
  refine ⟨k, ?_⟩
  have hsum : ∑ i, quadW u v K k i * sgn (x i) =
      (∑ i, u i * sgn (x i)) * Real.cos (2 * Real.pi * k / K) +
        (∑ i, v i * sgn (x i)) * Real.sin (2 * Real.pi * k / K) := by
    simp only [quadW, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hsum]
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos (Real.pi / K) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : 0 ≤ Real.pi / K := by positivity
      linarith
    · have : Real.pi / K ≤ Real.pi / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact this
  have ht' : t ≤ Real.sqrt ((∑ i, u i * sgn (x i)) ^ 2 + (∑ i, v i * sgn (x i)) ^ 2) :=
    le_trans (le_abs_self t) (Real.abs_le_sqrt hx)
  calc t * Real.cos (Real.pi / K)
      ≤ Real.sqrt ((∑ i, u i * sgn (x i)) ^ 2 + (∑ i, v i * sgn (x i)) ^ 2) *
          Real.cos (Real.pi / K) := mul_le_mul_of_nonneg_right ht' hc
    _ ≤ _ := hk

theorem quad_footprint (μ0 : ι → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) {K : ℕ} (hK : 3 ≤ K) (u v : ι → ℝ) {t η : ℝ}
    (ht : 0 < t) (hη : 0 ≤ η)
    (hθ : ∀ k : Fin K, |∑ i, quadW u v K k i * μ0 i| ≤ η * Real.sqrt (∑ i, quadW u v K k i ^ 2)) :
    evProb (prodLaw μ0)
        (fun x => decide (t ^ 2 ≤ (∑ i, u i * sgn (x i)) ^ 2 + (∑ i, v i * sgn (x i)) ^ 2)) ≤
      ∑ k : Fin K, linRate (quadW u v K k) 0 (t * Real.cos (Real.pi / K)) η := by
  have hU := quad_evProb_union (prodLaw μ0) (fun x => quad_prodLaw_nonneg μ0 hμ x)
    (fun x => decide (t ^ 2 ≤ (∑ i, u i * sgn (x i)) ^ 2 + (∑ i, v i * sgn (x i)) ^ 2))
    (fun k x => decide (t * Real.cos (Real.pi / K) ≤ ∑ i, quadW u v K k i * sgn (x i) + 0))
    (by
      intro x hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨k, hk⟩ := quad_event_sub hK u v ht x hx
      exact ⟨k, by simp only [decide_eq_true_eq, add_zero]; exact hk⟩)
  refine hU.trans (Finset.sum_le_sum fun k _ => ?_)
  exact linRate_bound μ0 hμ (quadW u v K k) 0 (t * Real.cos (Real.pi / K)) hη (hθ k)

end GwExponent.Algebra

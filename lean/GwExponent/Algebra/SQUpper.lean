-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQVstat
import GwExponent.Algebra.SQUnaryVar

/-!
# Matched-filter upper bound in model (a) (package `SQUpper`)

Source: SQ.md sect. 3, Theorem 3 (U1): `φ_θ(l, s) = 1/2 + (s₁ cos φ_θ(l) + s₂ sin φ_θ(l))/4`, `E_{D₀} φ_θ = 1/2`,
`E_{D_θ} φ_θ = 1/2 + h/(4√n)`; ask all `n²` queries, output 1 iff some answer exceeds `1/2 + h/(8√n)`;
valid VSTAT(t) answers deviate by `≤ max(1/t, 1/(2√t))`, which is `< h/(8√n)` for `t > 16n/h²`, `h ≤ 2√n`.
Generic form: means with `μ_θ(l,0)² + μ_θ(l,1)² = β²` at every time, `β > 0`;
`mfQuery μ β θ l s = 1/2 + (μ_θ(l,0) sgn s₀ + μ_θ(l,1) sgn s₁)/(4β)` (defined in `SQDefs`).

Statements.
* `mfQuery_mem`: `mfQuery ∈ [0,1]` (`|μ₀| + |μ₁| ≤ √2 β ≤ 2β`).
* `uMean_zero_mf`: `uMean 0 (mfQuery μ β θ) = 1/2`.
* `uMean_mf`: `uMean (μ θ) (mfQuery μ β θ) = 1/2 + β/4` (`L` non-empty).
* `upper_null`: every valid null answer to every `mfQuery μ β θ'` is `≤ 1/2 + β/8` (output 0: `α₀ = 0`).
* `upper_planted`: every valid `D_θ` answer to `mfQuery μ β θ` is `> 1/2 + β/8` (output 1: `α₁ = 0`).
  Both for every valid oracle, under `max(1/t, 1/(2√t)) < β/8`, `t > 0`. The algorithm is non-adaptive with
  `card Θ` queries.

Proof plan.
* `mfQuery_mem`: `|a| + |b| ≤ 2β` from `(|a|+|b|)² ≤ 2(a²+b²) = 2β² ≤ 4β²` (`abs_le_of_sq_le`... use `nlinarith`
  with `sq_nonneg (|a| - |b|)`, `sq_abs`), `|sgn| = 1`; then `0 ≤ 1/2 + x/(4β) ≤ 1` for `|x| ≤ 2β` (`abs_le`, `div_le_iff₀`).
* `uMean_zero_mf`: `uMean_zero_eq`: the average over `s` of `sgn s_b` is `0` (four sign patterns), so each time
  contributes `1/2`; `card Z = 4n`. Empty `L` would give `0`: needs `Nonempty L` (included).
* `uMean_mf`: `mlExt ψ y - mlExt ψ 0 = ψ̂{0} y₀ + ψ̂{1} y₁ + ψ̂{0,1} y₀y₁` can be avoided: compute directly
  `∑_s prodLaw y s · sgn s_b = y_b` (four patterns), so the time-`l` mean is `1/2 + (μ₀² + μ₁²)/(4β) = 1/2 + β/4`;
  average over `l` (`Finset.sum_const`, `card L > 0`).
* `upper_null`: `|a - 1/2| ≤ vstatTol t (1/2) ≤ max(1/t, 1/(2√t)) < β/8` (`vstatTol_le`, `abs_le`).
* `upper_planted`: `|a - (1/2 + β/4)| ≤ vstatTol t (1/2 + β/4) < β/8`, so `a > 1/2 + β/8`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] {Θ : Type*}

/-- Sum over the four sign patterns of `Fin 2 → Bool`, written out. -/
private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ s, f s = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have h : ∑ s : Fin 2 → Bool, f s = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ (fun s => ?_)
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

/-- `|sgn b| = 1`. -/
private lemma abs_sgn_bool (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

/-- Two-coordinate product law with means `y` sums to one. -/
private lemma prodLaw_fin2_sum_one (y : Fin 2 → ℝ) :
    ∑ s : Fin 2 → Bool, prodLaw y s = 1 := by
  rw [sum_fin2_bool]
  simp only [prodLaw, Fin.prod_univ_two]
  simp [sgn]
  ring

/-- Mean of the signed sum over the two-bit law: `E[sgn s_b] = y_b`. -/
private lemma prodLaw_fin2_sgn0 (y : Fin 2 → ℝ) :
    ∑ s : Fin 2 → Bool, prodLaw y s * sgn (s 0) = y 0 := by
  rw [sum_fin2_bool]
  simp only [prodLaw, Fin.prod_univ_two]
  simp [sgn]
  ring

/-- Mean of the signed sum over the two-bit law: `E[sgn s_1] = y_1`. -/
private lemma prodLaw_fin2_sgn1 (y : Fin 2 → ℝ) :
    ∑ s : Fin 2 → Bool, prodLaw y s * sgn (s 1) = y 1 := by
  rw [sum_fin2_bool]
  simp only [prodLaw, Fin.prod_univ_two]
  simp [sgn]
  ring

/-- The multilinear extension of the matched-filter query at its own means: `1/2 + (μ₀² + μ₁²)/(4β)`. -/
private lemma mlExt_mf (y : Fin 2 → ℝ) :
    mlExt (fun s : Fin 2 → Bool => 1 / 2 + (y 0 * sgn (s 0) + y 1 * sgn (s 1)) / (4 * β)) y
      = 1 / 2 + (y 0 ^ 2 + y 1 ^ 2) / (4 * β) := by
  unfold mlExt GwExponent.Streaming.expect
  have h1 := prodLaw_fin2_sum_one y
  have h2 := prodLaw_fin2_sgn0 y
  have h3 := prodLaw_fin2_sgn1 y
  have e : ∀ s : Fin 2 → Bool, prodLaw y s * (1 / 2 + (y 0 * sgn (s 0) + y 1 * sgn (s 1)) / (4 * β))
      = prodLaw y s * (1 / 2) + (y 0 * (prodLaw y s * sgn (s 0)) + y 1 * (prodLaw y s * sgn (s 1))) / (4 * β) := by
    intro s; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, h1, h2, h3]
  ring

/-- Under the fair law the matched-filter query has mean `1/2` (the signs average to zero). -/
private lemma mlExt_zero_mf (μ0 μ1 β : ℝ) :
    mlExt (fun s : Fin 2 → Bool => 1 / 2 + (μ0 * sgn (s 0) + μ1 * sgn (s 1)) / (4 * β))
      (fun _ : Fin 2 => (0 : ℝ)) = 1 / 2 := by
  unfold mlExt GwExponent.Streaming.expect
  rw [sum_fin2_bool]
  simp [prodLaw, sgn]
  ring

theorem mfQuery_mem (μ : Θ → L × Fin 2 → ℝ) {β : ℝ} (hβ : 0 < β)
    (hμ : ∀ θ l, μ θ (l, 0) ^ 2 + μ θ (l, 1) ^ 2 = β ^ 2) (θ : Θ) (l : L) (s : Fin 2 → Bool) :
    0 ≤ mfQuery μ β θ l s ∧ mfQuery μ β θ l s ≤ 1 := by
  have ha := hμ θ l
  -- |a| + |b| ≤ 2β, from (|a|+|b|)² ≤ 2(a²+b²) = 2β² ≤ 4β²
  have hab : |μ θ (l, 0)| + |μ θ (l, 1)| ≤ 2 * β := by
    have h2 : (|μ θ (l, 0)| + |μ θ (l, 1)|) ^ 2 ≤ (2 * β) ^ 2 := by
      nlinarith [sq_abs (μ θ (l, 0)), sq_abs (μ θ (l, 1)), sq_nonneg (|μ θ (l, 0)| - |μ θ (l, 1)|),
        sq_nonneg β]
    nlinarith [abs_nonneg (μ θ (l, 0)), abs_nonneg (μ θ (l, 1))]
  -- the signed sum is bounded by |a| + |b|
  have hx : |μ θ (l, 0) * sgn (s 0) + μ θ (l, 1) * sgn (s 1)| ≤ 2 * β := by
    calc |μ θ (l, 0) * sgn (s 0) + μ θ (l, 1) * sgn (s 1)|
        ≤ |μ θ (l, 0) * sgn (s 0)| + |μ θ (l, 1) * sgn (s 1)| := abs_add_le _ _
      _ = |μ θ (l, 0)| + |μ θ (l, 1)| := by
          rw [abs_mul, abs_mul, abs_sgn_bool, abs_sgn_bool, mul_one, mul_one]
      _ ≤ 2 * β := hab
  have hq : |(μ θ (l, 0) * sgn (s 0) + μ θ (l, 1) * sgn (s 1)) / (4 * β)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * β), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hq
  unfold mfQuery
  constructor <;> linarith

theorem uMean_zero_mf [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) (β : ℝ) (θ : Θ) :
    uMean 0 (mfQuery μ β θ) = 1 / 2 := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ l : L, mlExt (mfQuery μ β θ l) (fun b => (0 : L × Fin 2 → ℝ) (l, b)) = 1 / 2 := by
    intro l
    unfold mfQuery
    exact mlExt_zero_mf (μ θ (l, 0)) (μ θ (l, 1)) β
  unfold uMean
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem uMean_mf [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {β : ℝ} (hβ : 0 < β)
    (hμ : ∀ θ l, μ θ (l, 0) ^ 2 + μ θ (l, 1) ^ 2 = β ^ 2) (θ : Θ) :
    uMean (μ θ) (mfQuery μ β θ) = 1 / 2 + β / 4 := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ0 : β ≠ 0 := hβ.ne'
  have hterm : ∀ l : L, mlExt (mfQuery μ β θ l) (fun b => μ θ (l, b)) = 1 / 2 + β / 4 := by
    intro l
    refine (mlExt_mf (fun b : Fin 2 => μ θ (l, b))).trans ?_
    show 1 / 2 + (μ θ (l, 0) ^ 2 + μ θ (l, 1) ^ 2) / (4 * β) = 1 / 2 + β / 4
    rw [hμ θ l]
    field_simp
  unfold uMean
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem upper_null [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {β t : ℝ} (ht : 0 < t)
    (htol : max (1 / t) (1 / (2 * Real.sqrt t)) < β / 8) (θ' : Θ) (v : ℝ)
    (hv : |v - uMean 0 (mfQuery μ β θ')| ≤ vstatTol t (uMean 0 (mfQuery μ β θ'))) :
    v ≤ 1 / 2 + β / 8 := by
  have hm := uMean_zero_mf μ β θ'
  rw [hm] at hv
  have hT : vstatTol t (1 / 2) < β / 8 := lt_of_le_of_lt (vstatTol_le ht _) htol
  have h := (abs_le.mp hv).2
  linarith

theorem upper_planted [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {β t : ℝ} (hβ : 0 < β)
    (hμ : ∀ θ l, μ θ (l, 0) ^ 2 + μ θ (l, 1) ^ 2 = β ^ 2) (ht : 0 < t)
    (htol : max (1 / t) (1 / (2 * Real.sqrt t)) < β / 8) (θ : Θ) (v : ℝ)
    (hv : |v - uMean (μ θ) (mfQuery μ β θ)| ≤ vstatTol t (uMean (μ θ) (mfQuery μ β θ))) :
    1 / 2 + β / 8 < v := by
  have hm := uMean_mf μ hβ hμ θ
  rw [hm] at hv
  have hT : vstatTol t (1 / 2 + β / 4) < β / 8 := lt_of_le_of_lt (vstatTol_le ht _) htol
  have h := (abs_le.mp hv).1
  linarith

end GwExponent.Algebra

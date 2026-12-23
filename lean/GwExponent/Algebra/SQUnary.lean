-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQGeneric
import GwExponent.Algebra.SQVstat
import GwExponent.Algebra.SQLocal
import GwExponent.Algebra.SQUnaryVar

/-!
# Unary SQ at VSTAT(t), generic mean family (package `SQUnary`)

Source: SQ.md sect. 2.2, Corollary 2.2. Model (a), unary `[0,1]`-valued queries, VSTAT(t). The oracle family `a`
answers the null value `p₀ = uMean 0 φ` whenever `p₀` is a valid VSTAT(t) answer for `D_θ`
(`|p₀ - p_θ| ≤ vstatTol t p_θ`), anything otherwise (SQ.md: "lazy: answer p₀ whenever valid").
Generic inputs: frame bound at length 8 with constant `K`, cross-term bound `B`, `|μ| ≤ 1` (so that `p_θ ∈ [0,1]`),
`t > 0`, and `2B ≤ √(n/t)/2` (chirp: `t ≤ n²/(4h⁴)`).

Statements.
* `unary_bad_count`: `#{θ : vstatTol t p₀ / 2 < |p_θ - p₀|} ≤ |Θ| · 2^32 K t^8 / n^8`.
* `unary_lower`: `1 - α0 - α1 ≤ q · 2^32 K t^8 / n^8` (chirp: `K = C₀ h^16 / n²`, i.e. `q ≥ (1-α0-α1) n^10 / (2^32 C₀ h^16 t^8)`).

Proof plan.
* `unary_bad_count`: let `τ' = √(n/t)/2 > 0`. `p₀ ∈ [0,1]` (`uMean_mem` with `μ₀ = 0`).
  `uSdSum φ ≤ n p₀(1-p₀)` (`uSdSum_le_varU`, `varU_le_of_unit`, `uMean_zero_eq`), so
  `τ' √(uSdSum) ≤ (√(n/t)/2) √(n p₀(1-p₀)) = n √(p₀(1-p₀)/t)/2 ≤ n vstatTol t p₀ / 2` (`sqrt_le_vstatTol`,
  `Real.sqrt_mul`, `Real.sqrt_div`, `Real.sq_sqrt`). `uShiftSum (μ θ) φ = n (p_θ - p₀)` (unfold `uMean`, `uShiftSum`,
  `Finset.sum_sub_distrib`, `field_simp`). Hence the filter is inside the filter of `local_count` with `τ = τ'`
  (multiply the strict inequality by `n > 0`). `2^16 K / τ'^16 = 2^32 K t^8 / n^8` (`τ'^16 = (n/t)^8 / 2^16`:
  `div_pow`, `Real.sq_sqrt`, `pow_mul`; `field_simp; ring`).
* `unary_lower`: `sq_generic_alpha` with `e0 φ = uMean 0 φ.1`,
  `bad φ = filter (vstatTol t p₀/2 < |p_θ - p₀|)`, `ε = 2^32 K t^8/n^8`; `hbad` from `unary_bad_count`;
  `hlazy`: off the bad set `|p₀ - p_θ| ≤ vstatTol t p₀ / 2` (`not_lt`, `abs_sub_comm`), so `vstat_half` (with
  `p_θ ∈ [0,1]` from `uMean_mem` and `hμ1`) gives validity and `hlazy` applies.
-/

open Finset

namespace GwExponent.Algebra

variable {L : Type*} [Fintype L] {Θ R : Type*} [Fintype Θ] [Fintype R]

/-- The shift sum is `n` times the difference of the two means. -/
private lemma uShiftSum_eq_card_mul (μ1 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ)
    (hn : (Fintype.card L : ℝ) ≠ 0) :
    uShiftSum μ1 φ = Fintype.card L * (uMean μ1 φ - uMean 0 φ) := by
  have h0 : ∀ l, (fun b => (0 : L × Fin 2 → ℝ) (l, b)) = (0 : Fin 2 → ℝ) := fun l => rfl
  unfold uShiftSum uMean
  simp only [h0]
  rw [mul_sub, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn, Finset.sum_sub_distrib]

/-- Square-root bound: `√(n/t)/2 · √(uSdSum) ≤ (n/2) · vstatTol t p` when `uSdSum ≤ n p(1-p)`. -/
private lemma sqrt_shift_le (n t S p : ℝ) (hn : 0 < n) (ht : 0 < t) (hS : S ≤ n * (p * (1 - p))) :
    Real.sqrt (n / t) / 2 * Real.sqrt S ≤ n / 2 * vstatTol t p := by
  have h1 : Real.sqrt S ≤ Real.sqrt (n * (p * (1 - p))) := Real.sqrt_le_sqrt hS
  have h2 : Real.sqrt (n / t) * Real.sqrt (n * (p * (1 - p))) = n * Real.sqrt (p * (1 - p) / t) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ n / t by positivity)]
    have e : n / t * (n * (p * (1 - p))) = n ^ 2 * (p * (1 - p) / t) := by
      field_simp
    rw [e, Real.sqrt_mul (show (0 : ℝ) ≤ n ^ 2 by positivity), Real.sqrt_sq hn.le]
  have h3 : Real.sqrt (p * (1 - p) / t) ≤ vstatTol t p := sqrt_le_vstatTol t p
  have h4 := mul_le_mul_of_nonneg_left h3 hn.le
  calc Real.sqrt (n / t) / 2 * Real.sqrt S ≤ Real.sqrt (n / t) / 2 * Real.sqrt (n * (p * (1 - p))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = n * Real.sqrt (p * (1 - p) / t) / 2 := by linear_combination (1 / 2 : ℝ) * h2
    _ ≤ n / 2 * vstatTol t p := by linarith

/-- Power identity: `(√(n/t)/2)^16 = (n/t)^8 / 2^16`. -/
private lemma sqrt_div_two_pow16 (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x / 2) ^ 16 = x ^ 8 / 2 ^ 16 := by
  have h : Real.sqrt x ^ 16 = x ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 from rfl, pow_mul, Real.sq_sqrt hx]
  rw [div_pow, h]

theorem unary_bad_count [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {K B t : ℝ} (hK : FrameBound μ 8 K)
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hB : ∀ θ, ∑ l, (μ θ (l, 0) * μ θ (l, 1)) ^ 2 ≤ B ^ 2) (ht : 0 < t)
    (htB : 2 * B ≤ Real.sqrt ((Fintype.card L : ℝ) / t) / 2) (φ : UQuery L) :
    ((univ.filter (fun θ => vstatTol t (uMean 0 φ.1) / 2 < |uMean (μ θ) φ.1 - uMean 0 φ.1|)).card : ℝ) ≤
      Fintype.card Θ * (2 ^ 32 * K * t ^ 8 / (Fintype.card L : ℝ) ^ 8) := by
  have hnpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card L : ℝ) ≠ 0 := hnpos.ne'
  have hp0 : 0 ≤ uMean 0 φ.1 ∧ uMean 0 φ.1 ≤ 1 := uMean_mem 0 (fun i => by simp) φ.1 φ.2
  -- uSdSum ≤ n p₀ (1 - p₀)
  have hS : uSdSum φ.1 ≤ Fintype.card L * (uMean 0 φ.1 * (1 - uMean 0 φ.1)) := by
    have h1 := uSdSum_le_varU φ.1
    have h2 : varU (fun z : L × (Fin 2 → Bool) => φ.1 z.1 z.2) ≤
        eθ (fun z : L × (Fin 2 → Bool) => φ.1 z.1 z.2) * (1 - eθ (fun z : L × (Fin 2 → Bool) => φ.1 z.1 z.2)) :=
      varU_le_of_unit _ (fun z => φ.2 z.1 z.2)
    rw [← uMean_zero_eq φ.1] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  -- the bad set lies inside the local-count set with τ = √(n/t)/2
  have hfilt : univ.filter (fun θ => vstatTol t (uMean 0 φ.1) / 2 < |uMean (μ θ) φ.1 - uMean 0 φ.1|) ⊆
      univ.filter (fun θ => Real.sqrt ((Fintype.card L : ℝ) / t) / 2 * Real.sqrt (uSdSum φ.1) <
        |uShiftSum (μ θ) φ.1|) := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
    rw [uShiftSum_eq_card_mul (μ θ) φ.1 hn, abs_mul, abs_of_pos hnpos]
    have h5 := mul_lt_mul_of_pos_left hθ hnpos
    have h6 := sqrt_shift_le (Fintype.card L : ℝ) t (uSdSum φ.1) (uMean 0 φ.1) hnpos ht hS
    linarith
  have hτ : 0 < Real.sqrt ((Fintype.card L : ℝ) / t) / 2 := by
    have := Real.sqrt_pos.2 (div_pos hnpos ht)
    linarith
  have hloc := local_count μ hK hK0 hB0 hB hτ htB φ.1
  have hpow : (2 : ℝ) ^ 16 * K / (Real.sqrt ((Fintype.card L : ℝ) / t) / 2) ^ 16 =
      2 ^ 32 * K * t ^ 8 / (Fintype.card L : ℝ) ^ 8 := by
    rw [sqrt_div_two_pow16 _ (by positivity)]
    field_simp
  calc ((univ.filter (fun θ => vstatTol t (uMean 0 φ.1) / 2 < |uMean (μ θ) φ.1 - uMean 0 φ.1|)).card : ℝ)
      ≤ ((univ.filter (fun θ => Real.sqrt ((Fintype.card L : ℝ) / t) / 2 * Real.sqrt (uSdSum φ.1) <
          |uShiftSum (μ θ) φ.1|)).card : ℝ) := by exact_mod_cast Finset.card_le_card hfilt
    _ ≤ Fintype.card Θ * (2 ^ 16 * K / (Real.sqrt ((Fintype.card L : ℝ) / t) / 2) ^ 16) := hloc
    _ = Fintype.card Θ * (2 ^ 32 * K * t ^ 8 / (Fintype.card L : ℝ) ^ 8) := by rw [hpow]

/-- SQ.md Corollary 2.2, generic mean family. -/
theorem unary_lower [Nonempty Θ] [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {K B t : ℝ}
    (hK : FrameBound μ 8 K) (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hB : ∀ θ, ∑ l, (μ θ (l, 0) * μ θ (l, 1)) ^ 2 ≤ B ^ 2) (hμ1 : ∀ θ i, |μ θ i| ≤ 1) (ht : 0 < t)
    (htB : 2 * B ≤ Real.sqrt ((Fintype.card L : ℝ) / t) / 2)
    (a : Θ → UQuery L → ℝ)
    (hlazy : ∀ θ φ, |uMean 0 φ.1 - uMean (μ θ) φ.1| ≤ vstatTol t (uMean (μ θ) φ.1) → a θ φ = uMean 0 φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (UQuery L)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => uMean 0 φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ q * (2 ^ 32 * K * t ^ 8 / (Fintype.card L : ℝ) ^ 8) := by
  refine sq_generic_alpha (fun φ : UQuery L => uMean 0 φ.1)
    (fun θ (φ : UQuery L) => a θ φ)
    (fun φ : UQuery L => univ.filter (fun θ => vstatTol t (uMean 0 φ.1) / 2 < |uMean (μ θ) φ.1 - uMean 0 φ.1|))
    (ε := 2 ^ 32 * K * t ^ 8 / (Fintype.card L : ℝ) ^ 8)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg ht.le _)) (by positivity)) ?_ ?_ ρ hρ0 hρ1 A hA hα0 hα1
  · -- counting bound on the bad set
    intro φ
    have h := unary_bad_count μ hK hK0 hB0 hB ht htB φ
    linarith
  · -- off the bad set the lazy oracle answers the null value
    intro θ φ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hθ
    obtain ⟨hp0, hp1⟩ := uMean_mem 0 (fun i => by simp) φ.1 φ.2
    obtain ⟨hq0, hq1⟩ := uMean_mem (μ θ) (hμ1 θ) φ.1 φ.2
    have hd : |uMean 0 φ.1 - uMean (μ θ) φ.1| ≤ vstatTol t (uMean 0 φ.1) / 2 := by
      rw [abs_sub_comm]
      exact hθ
    exact hlazy θ φ (vstat_half ht hp0 hp1 hq0 hq1 hd)

end GwExponent.Algebra

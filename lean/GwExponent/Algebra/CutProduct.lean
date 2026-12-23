-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutProdFactor

/-!
# DEGREE.md Lemma 2.1: centred products of detectors on disjoint halves (package `CutProduct`)

`T = (q_A - E₀ q_A)(q_B - E₀ q_B)` with `q_A`, `q_B` depending on disjoint coordinate sets:
(i) `u_T(θ) = u_A(θ) u_B(θ)` for every label (any mean family) and `σ_T² = σ_A² σ_B²`;
(ii) if `q_A`, `q_B` are `(c1, c2)`-uniform responders with the same sign pattern `ξ` and scales
`G_A, G_B ≥ 0` (`c1 G ≤ ξ(θ) u(θ) ≤ c2 G`), then `T` is a
`(c1² G_A G_B / (σ_A σ_B), (c2/c1)⁴)`-spread detector (`IsSpread`), i.e. LOWER Def. 1.2 with
`c = c1² γ'_A γ'_B`, `γ' = G/σ`.
(iv) "rank 1 across the cut" is the product form itself; `T` is set-multilinear/homogeneous when the factors are.
Part (iii) (robust form) is not formalised.
Extra hypotheses (not in the notes): `Θ` nonempty, `0 < c1`, `σ_A, σ_B > 0` (the notes divide by `σ` in
`γ' = Γ/σ` and average over labels).

Proof plan.
1. `product_shift`: `shift μ T θ = mlExt T (μ θ) - mlExt T 0`; `mlExt_mul_of_depOn` with
   `depOn_centre`, then `mlExt_centre` (the factor at `0` is `0`).
2. `product_nullVar`: `nullVar T = mlExt (T²) 0 - (mlExt T 0)²` (unfold `nullVar`, `mlExt`, `nullLaw`);
   `T² = centre(q_A)² · centre(q_B)²` factorises (`mlExt_mul_of_depOn`, `depOn_sq`), `mlExt T 0 = 0`, and
   `mlExt (centre q ²) 0 = nullVar q` (expand, `mlExt_centre`).
3. `product_spread`: from (i), `u_T = (ξ u_A)(ξ u_B)` (`ξ² = 1`), so `c1² G_A G_B ≤ u_T ≤ c2² G_A G_B`
   (`mul_le_mul`, both factors `≥ c1 G ≥ 0`). First clause: `gap = eθ u_T ≥ c1² G_A G_B` (nonempty `Θ`) and
   `√(nullVar T) = σ_A σ_B` (`product_nullVar`, `Real.sqrt_mul`), so `c σ_T = c1² G_A G_B`
   (`field_simp` with `σ_A σ_B > 0`). Second clause: `u_T² ≤ c2⁴ G_A² G_B² = (c2/c1)⁴ (c1² G_A G_B)²
   ≤ (c2/c1)⁴ gap²` (`pow_le_pow_left`, `gap ≥ c1² G_A G_B ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The weights `∏ᵢ (1 + yᵢ sgn xᵢ)/2` sum to one over the cube (copy of `prodLaw_sum_one_aux`). -/
private lemma cp_sum_prodLaw (y : ι → ℝ) : ∑ x, prodLaw y x = 1 := by
  have h1 : ∀ j : ι, ∑ b : Bool, (1 + y j * sgn b) / 2 = 1 := by
    intro j
    rw [Fintype.sum_bool]
    norm_num [sgn] <;> ring
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => (1 + y j * sgn b) / 2)
  simp only [h1, Finset.prod_const_one, Fintype.piFinset_univ] at h2
  unfold prodLaw
  exact h2.symm

/-- The null variance is the value at `0` of the extension of `f²`, minus the squared mean. -/
private lemma cp_nullVar_eq (f : (ι → Bool) → ℝ) :
    nullVar f = mlExt (fun x => f x ^ 2) 0 - mlExt f 0 ^ 2 := by
  unfold nullVar mlExt nullLaw
  rfl

/-- Expansion of `E₀(q - m)²` (linearity of the extension at `0`, with `∑ₓ P₀(x) = 1`). -/
private lemma cp_mlExt_sq_sub (q : (ι → Bool) → ℝ) (m : ℝ) :
    mlExt (fun x => (q x - m) ^ 2) 0 = mlExt (fun x => q x ^ 2) 0 - 2 * m * mlExt q 0 + m ^ 2 := by
  have h1 : ∑ x, prodLaw (0 : ι → ℝ) x = 1 := cp_sum_prodLaw 0
  unfold mlExt GwExponent.Streaming.expect
  have e : ∀ x, prodLaw (0 : ι → ℝ) x * (q x - m) ^ 2
      = prodLaw (0 : ι → ℝ) x * q x ^ 2 - 2 * m * (prodLaw (0 : ι → ℝ) x * q x)
        + m ^ 2 * prodLaw (0 : ι → ℝ) x := fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- Centring does not change the null variance. -/
private lemma cp_nullVar_centre (q : (ι → Bool) → ℝ) : nullVar (centre q) = nullVar q := by
  have h0 : mlExt (centre q) 0 = 0 := by
    rw [mlExt_centre]
    ring
  have h2 : mlExt (fun x => centre q x ^ 2) 0 = mlExt (fun x => q x ^ 2) 0 - mlExt q 0 ^ 2 := by
    unfold centre
    rw [cp_mlExt_sq_sub q (mlExt q 0)]
    ring
  rw [cp_nullVar_eq (centre q), h2, h0, cp_nullVar_eq q]
  ring

/-- A constant lower bound passes to the uniform average over labels. -/
private lemma cp_eθ_ge {Θ' : Type*} [Fintype Θ'] [Nonempty Θ'] {φ : Θ' → ℝ} {L : ℝ}
    (h : ∀ θ, L ≤ φ θ) : L ≤ eθ φ := by
  unfold eθ
  have hN : (0 : ℝ) < Fintype.card Θ' := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hN]
  have := Finset.sum_le_sum (fun θ (_ : θ ∈ (Finset.univ : Finset Θ')) => h θ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

/-- A constant upper bound passes to the uniform average over labels. -/
private lemma cp_eθ_le {Θ' : Type*} [Fintype Θ'] [Nonempty Θ'] {φ : Θ' → ℝ} {L : ℝ}
    (h : ∀ θ, φ θ ≤ L) : eθ φ ≤ L := by
  unfold eθ
  have hN : (0 : ℝ) < Fintype.card Θ' := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN]
  have := Finset.sum_le_sum (fun θ (_ : θ ∈ (Finset.univ : Finset Θ')) => h θ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem product_shift (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {qA qB : (ι → Bool) → ℝ}
    (hA : DepOn A qA) (hB : DepOn B qB) (θ : Θ) :
    shift μ (fun x => centre qA x * centre qB x) θ = shift μ qA θ * shift μ qB θ := by
  simp only [shift, mlExt_mul_of_depOn hAB (depOn_centre hA) (depOn_centre hB), mlExt_centre]
  ring

theorem product_nullVar {A B : Finset ι} (hAB : Disjoint A B) {qA qB : (ι → Bool) → ℝ}
    (hA : DepOn A qA) (hB : DepOn B qB) :
    nullVar (fun x => centre qA x * centre qB x) = nullVar qA * nullVar qB := by
  have hcA : mlExt (centre qA) 0 = 0 := by
    rw [mlExt_centre]
    ring
  have hcB : mlExt (centre qB) 0 = 0 := by
    rw [mlExt_centre]
    ring
  have hprod0 : mlExt (fun x => centre qA x * centre qB x) 0 = 0 := by
    rw [mlExt_mul_of_depOn hAB (depOn_centre hA) (depOn_centre hB), hcA, zero_mul]
  have hA2 : mlExt (fun x => centre qA x ^ 2) 0 = nullVar qA := by
    have h := cp_nullVar_eq (centre qA)
    rw [cp_nullVar_centre, hcA] at h
    linarith
  have hB2 : mlExt (fun x => centre qB x ^ 2) 0 = nullVar qB := by
    have h := cp_nullVar_eq (centre qB)
    rw [cp_nullVar_centre, hcB] at h
    linarith
  have hsq : mlExt (fun x => (centre qA x * centre qB x) ^ 2) 0 = nullVar qA * nullVar qB := by
    rw [show (fun x => (centre qA x * centre qB x) ^ 2)
        = fun x => centre qA x ^ 2 * centre qB x ^ 2 from funext fun x => mul_pow _ _ _,
      mlExt_mul_of_depOn hAB (depOn_sq (depOn_centre hA)) (depOn_sq (depOn_centre hB)), hA2, hB2]
  rw [cp_nullVar_eq (fun x => centre qA x * centre qB x), hprod0, hsq]
  ring

theorem product_spread [Nonempty Θ] (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B)
    {qA qB : (ι → Bool) → ℝ} (hA : DepOn A qA) (hB : DepOn B qB) {c1 c2 GA GB : ℝ} (hc1 : 0 < c1)
    (hGA : 0 ≤ GA) (hGB : 0 ≤ GB) (ξ : Θ → ℝ) (hξ : ∀ θ, ξ θ = 1 ∨ ξ θ = -1)
    (hrA : ∀ θ, c1 * GA ≤ ξ θ * shift μ qA θ ∧ ξ θ * shift μ qA θ ≤ c2 * GA)
    (hrB : ∀ θ, c1 * GB ≤ ξ θ * shift μ qB θ ∧ ξ θ * shift μ qB θ ≤ c2 * GB)
    (hσA : 0 < nullVar qA) (hσB : 0 < nullVar qB) :
    IsSpread μ (fun x => centre qA x * centre qB x)
      (c1 ^ 2 * GA * GB / (Real.sqrt (nullVar qA) * Real.sqrt (nullVar qB))) ((c2 / c1) ^ 4) := by
  have hnull : nullVar (fun x => centre qA x * centre qB x) = nullVar qA * nullVar qB :=
    product_nullVar hAB hA hB
  have hsAB : 0 < Real.sqrt (nullVar qA) * Real.sqrt (nullVar qB) :=
    mul_pos (Real.sqrt_pos.mpr hσA) (Real.sqrt_pos.mpr hσB)
  have hxi : ∀ θ, ξ θ * ξ θ = 1 := fun θ => by
    rcases hξ θ with h | h <;> rw [h] <;> norm_num
  -- the shift factorises as a product of two sign-corrected responses
  have hsh : ∀ θ, shift μ (fun x => centre qA x * centre qB x) θ
      = (ξ θ * shift μ qA θ) * (ξ θ * shift μ qB θ) := by
    intro θ
    rw [product_shift μ hAB hA hB θ]
    linear_combination (-(shift μ qA θ * shift μ qB θ)) * hxi θ
  have hlo : ∀ θ, c1 ^ 2 * GA * GB ≤ shift μ (fun x => centre qA x * centre qB x) θ := by
    intro θ
    rw [hsh θ]
    have h1 := hrA θ
    have h2 := hrB θ
    have hA0 : 0 ≤ c1 * GA := mul_nonneg hc1.le hGA
    have hB0 : 0 ≤ c1 * GB := mul_nonneg hc1.le hGB
    have hm := mul_le_mul h1.1 h2.1 hB0 (le_trans hA0 h1.1)
    have e : c1 ^ 2 * GA * GB = c1 * GA * (c1 * GB) := by ring
    rw [e]
    exact hm
  have hsq : ∀ θ, shift μ (fun x => centre qA x * centre qB x) θ ^ 2 ≤ c2 ^ 4 * GA ^ 2 * GB ^ 2 := by
    intro θ
    rw [hsh θ]
    have h1 := hrA θ
    have h2 := hrB θ
    have hA0 : 0 ≤ ξ θ * shift μ qA θ := le_trans (mul_nonneg hc1.le hGA) h1.1
    have hB0 : 0 ≤ ξ θ * shift μ qB θ := le_trans (mul_nonneg hc1.le hGB) h2.1
    have hm := mul_le_mul h1.2 h2.2 hB0 (le_trans hA0 h1.2)
    have hp : 0 ≤ (ξ θ * shift μ qA θ) * (ξ θ * shift μ qB θ) := mul_nonneg hA0 hB0
    calc ((ξ θ * shift μ qA θ) * (ξ θ * shift μ qB θ)) ^ 2
        ≤ ((c2 * GA) * (c2 * GB)) ^ 2 := pow_le_pow_left₀ hp hm 2
      _ = c2 ^ 4 * GA ^ 2 * GB ^ 2 := by ring
  have hgap : c1 ^ 2 * GA * GB ≤ eθ (shift μ (fun x => centre qA x * centre qB x)) :=
    cp_eθ_ge hlo
  unfold IsSpread gap
  rw [hnull, Real.sqrt_mul hσA.le]
  refine ⟨?_, ?_⟩
  · have hc : c1 ^ 2 * GA * GB / (Real.sqrt (nullVar qA) * Real.sqrt (nullVar qB))
        * (Real.sqrt (nullVar qA) * Real.sqrt (nullVar qB)) = c1 ^ 2 * GA * GB :=
      div_mul_cancel₀ _ hsAB.ne'
    rw [hc]
    exact hgap
  · have hG0 : 0 ≤ c1 ^ 2 * GA * GB := mul_nonneg (mul_nonneg (sq_nonneg c1) hGA) hGB
    have h1 := cp_eθ_le hsq
    have e : (c2 / c1) ^ 4 * (c1 ^ 2 * GA * GB) ^ 2 = c2 ^ 4 * GA ^ 2 * GB ^ 2 := by
      field_simp
    have h2 : c2 ^ 4 * GA ^ 2 * GB ^ 2
        ≤ (c2 / c1) ^ 4 * eθ (shift μ (fun x => centre qA x * centre qB x)) ^ 2 := by
      rw [← e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hgap 2) (by positivity)
    exact le_trans h1 h2

end GwExponent.Algebra

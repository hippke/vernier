-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# The reverse-KL contribution of one weak block

For a set `B` of coordinates with `∑_{j∈B} μⱼ² ≤ v ≤ 1`, `|μⱼ| ≤ 1/2`, let
`Z(t) = E₀[L_B | H = t]`, `L_B = ∏_{j∈B}(1 + μⱼ sgn xⱼ)`, `φ(z) = z - 1 - log z`. Then
`E₀ φ(Z(H)) ≤ 4 E₀ ⟨μ_B, a_B(H)⟩² + 116 v²` with `a_B(t) = E₀[x_B | H = t]`. No structure of `H` is
needed.

Proof.
* On `Z ≥ 1/2`: `φ(z) ≤ 2 (z-1)²` (`φ'' = 1/z² ≤ 4`). Write `L_B = 1 + ⟨μ_B, x_B⟩ + R` with `R`
  orthogonal to constants and linear terms under the null (Walsh expansion), `E₀R² =
  ∏(1+μⱼ²) - 1 - ∑μⱼ² ≤ e^v - 1 - v ≤ (e-2) v²`; then `(Z-1)² ≤ 2⟨μ_B, a_B⟩² + 2 E₀[R|H]²` and
  conditional Jensen.
* On `Z < 1/2`: `φ(Z) ≤ -log Z ≤ (log 2)^{-3} (-log Z)⁴ ≤ (log 2)^{-3} E₀[|log L_B|⁴ | H]` (Jensen
  twice; `L_B > 0`). With `log(1 + μ s) = atanh(μ) s + ½ log(1 - μ²)` for `s = ±1`,
  `log L_B = A - R'`, `A = ∑ atanh(μⱼ) sgn xⱼ`, `0 ≤ R' ≤ (2/3) v`, `atanh(μ)² ≤ 1.21 μ²`, and
  `E₀ A⁴ ≤ 3 (∑ atanh(μⱼ)²)²`, so `E₀ |log L_B|⁴ ≤ 37 v²`; `(log 2)^{-3} < 3.01`.
Terms with `P₀(H = t) = 0` vanish.
-/

open Finset

namespace GwExponent.Streaming.BKA

lemma one_sub_inv_le_log {z : ℝ} (hz : 0 < z) : 1 - 1 / z ≤ Real.log z := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hz)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

lemma phi_le_sq {z : ℝ} (hz : 1 / 2 ≤ z) : z - 1 - Real.log z ≤ 2 * (z - 1) ^ 2 := by
  have hz0 : 0 < z := by linarith
  have h1 := one_sub_inv_le_log hz0
  have e : (z - 1) ^ 2 / z = z - 1 - (1 - 1 / z) := by
    field_simp
  have h3 : (z - 1) ^ 2 / z ≤ 2 * (z - 1) ^ 2 := by
    rw [div_le_iff₀ hz0]
    nlinarith [mul_nonneg (sq_nonneg (z - 1)) (by linarith : (0:ℝ) ≤ 2 * z - 1)]
  linarith

lemma neg_log_le_four {z : ℝ} (hz : 0 < z) (hz' : z < 1 / 2) :
    -Real.log z ≤ 4 * (Real.log z) ^ 4 := by
  have h := Real.log_lt_log hz hz'
  rw [one_div, Real.log_inv] at h
  have hl := Real.log_two_gt_d9
  have hy1 : 0.69 < -Real.log z := by norm_num at hl ⊢; linarith
  have e : (Real.log z) ^ 4 = (-Real.log z) ^ 4 := by ring
  rw [e]
  set y := -Real.log z with hy
  have hy3 : 1 / 4 < y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hy1.le 3
    norm_num at this ⊢
    linarith
  nlinarith

lemma log_le_tangent {L z : ℝ} (hL : 0 < L) (hz : 0 < z) :
    Real.log L ≤ Real.log z + (L - z) / z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hL hz)
  rw [Real.log_div hL.ne' hz.ne'] at h
  have e : (L - z) / z = L / z - 1 := by
    field_simp
  linarith

lemma quartic_tangent (l M : ℝ) : 4 * M ^ 3 * (l - M) + M ^ 4 ≤ l ^ 4 := by
  have e : l ^ 4 - (4 * M ^ 3 * (l - M) + M ^ 4) = (l - M) ^ 2 * ((l + M) ^ 2 + 2 * M ^ 2) := by
    ring
  have : 0 ≤ (l - M) ^ 2 * ((l + M) ^ 2 + 2 * M ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Sum of a quadratic expansion over a weighted finset. -/
lemma sum_sq_expand {α : Type*} (S : Finset α) (w R : α → ℝ) (r : ℝ) :
    ∑ x ∈ S, w x * (R x - r) ^ 2 =
      ∑ x ∈ S, w x * R x ^ 2 - 2 * r * (∑ x ∈ S, w x * R x) + r ^ 2 * ∑ x ∈ S, w x := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Weighted second moment dominates the squared mean. -/
lemma mean_sq_le {α : Type*} (S : Finset α) (w R : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    {m : ℝ} (hm : 0 < m) (hmS : ∑ x ∈ S, w x = m) :
    m * ((∑ x ∈ S, w x * R x) / m) ^ 2 ≤ ∑ x ∈ S, w x * R x ^ 2 := by
  have key : 0 ≤ ∑ x ∈ S, w x * (R x - (∑ x ∈ S, w x * R x) / m) ^ 2 :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))
  rw [sum_sq_expand, hmS] at key
  set B := ∑ x ∈ S, w x * R x
  set Q := ∑ x ∈ S, w x * R x ^ 2
  have hr : B / m * m = B := div_mul_cancel₀ B hm.ne'
  have e : m * (B / m) ^ 2 = (B / m) * B := by
    rw [← hr]; field_simp
  nlinarith

/-- Weighted Jensen for the tangent line of the quartic. -/
lemma quartic_mean {α : Type*} (S : Finset α) (w ℓ : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    {m : ℝ} (hm : 0 < m) (hmS : ∑ x ∈ S, w x = m) :
    m * ((∑ x ∈ S, w x * ℓ x) / m) ^ 4 ≤ ∑ x ∈ S, w x * ℓ x ^ 4 := by
  set M := (∑ x ∈ S, w x * ℓ x) / m with hM
  have hsum : ∑ x ∈ S, w x * ℓ x = m * M := by
    rw [hM]; field_simp
  have key : ∀ x ∈ S, w x * (4 * M ^ 3 * (ℓ x - M) + M ^ 4) ≤ w x * ℓ x ^ 4 :=
    fun x hx => mul_le_mul_of_nonneg_left (quartic_tangent (ℓ x) M) (hw x hx)
  have hs := Finset.sum_le_sum key
  have lhs : ∑ x ∈ S, w x * (4 * M ^ 3 * (ℓ x - M) + M ^ 4) = m * M ^ 4 := by
    have : ∀ x, w x * (4 * M ^ 3 * (ℓ x - M) + M ^ 4) =
        4 * M ^ 3 * (w x * ℓ x) - 4 * M ^ 3 * M * w x + M ^ 4 * w x := fun x => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, hmS]
    ring
  linarith

lemma sq_div_eq (A m : ℝ) (hm : m ≠ 0) : A ^ 2 / m = m * (A / m) ^ 2 := by
  field_simp

/-- The Jensen-type estimate for `φ` on one fibre (weights `w > 0`, `L = 1 + u + R`). -/
lemma phi_fiber_bound {α : Type*} (S : Finset α) (w : α → ℝ) (hw : ∀ x ∈ S, 0 < w x)
    (L u R : α → ℝ) (hL : ∀ x ∈ S, 0 < L x) (hLuR : ∀ x ∈ S, L x = 1 + u x + R x)
    (hne : S.Nonempty) :
    (∑ x ∈ S, w x) * ((∑ x ∈ S, w x * L x) / (∑ x ∈ S, w x) - 1
        - Real.log ((∑ x ∈ S, w x * L x) / (∑ x ∈ S, w x))) ≤
      4 * ((∑ x ∈ S, w x * u x) ^ 2 / (∑ x ∈ S, w x)) + 4 * (∑ x ∈ S, w x * R x ^ 2) +
        4 * (∑ x ∈ S, w x * (Real.log (L x)) ^ 4) := by
  have hw' : ∀ x ∈ S, 0 ≤ w x := fun x hx => (hw x hx).le
  have hmpos : 0 < ∑ x ∈ S, w x := Finset.sum_pos hw hne
  have hLpos : 0 < ∑ x ∈ S, w x * L x :=
    Finset.sum_pos (fun x hx => mul_pos (hw x hx) (hL x hx)) hne
  have hLs : ∑ x ∈ S, w x * L x =
      (∑ x ∈ S, w x) + ∑ x ∈ S, w x * u x + ∑ x ∈ S, w x * R x := by
    have : ∀ x ∈ S, w x * L x = w x + w x * u x + w x * R x := fun x hx => by
      rw [hLuR x hx]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hnn4 : 0 ≤ ∑ x ∈ S, w x * (Real.log (L x)) ^ 4 :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (hw' x hx) (by positivity))
  have hnnQ : 0 ≤ ∑ x ∈ S, w x * R x ^ 2 :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (hw' x hx) (by positivity))
  have hnnA : 0 ≤ (∑ x ∈ S, w x * u x) ^ 2 / (∑ x ∈ S, w x) :=
    div_nonneg (sq_nonneg _) hmpos.le
  have hmR := mean_sq_le S w R hw' hmpos rfl
  have hq := quartic_mean S w (fun x => -Real.log (L x)) hw' hmpos rfl
  set m := ∑ x ∈ S, w x with hm
  set A := ∑ x ∈ S, w x * u x with hA
  set B := ∑ x ∈ S, w x * R x with hB
  set Q := ∑ x ∈ S, w x * R x ^ 2 with hQ
  set Λ := ∑ x ∈ S, w x * Real.log (L x) with hΛ
  set Λ4 := ∑ x ∈ S, w x * (Real.log (L x)) ^ 4 with hΛ4
  set Z := (∑ x ∈ S, w x * L x) / m with hZdef
  have hZpos : 0 < Z := div_pos hLpos hmpos
  have hZ1 : Z - 1 = A / m + B / m := by
    rw [hZdef, hLs]; field_simp; ring
  rcases le_or_gt (1 / 2) Z with hZ | hZ
  · -- region Z ≥ 1/2: quadratic bound
    have h2 := phi_le_sq hZ
    have hZsq : (Z - 1) ^ 2 = (A / m + B / m) ^ 2 := by rw [hZ1]
    have h2' : Z - 1 - Real.log Z ≤ 2 * (A / m + B / m) ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2' hmpos.le
    have hsq : A ^ 2 / m = m * (A / m) ^ 2 := sq_div_eq A m hmpos.ne'
    have hpar : m * (2 * (A / m + B / m) ^ 2) ≤ 4 * (m * (A / m) ^ 2) + 4 * (m * (B / m) ^ 2) := by
      nlinarith [mul_nonneg hmpos.le (sq_nonneg (A / m - B / m))]
    linarith
  · -- region Z < 1/2: logarithmic bound
    have htan : Λ ≤ m * Real.log Z := by
      have h1 : Λ ≤ ∑ x ∈ S, w x * (Real.log Z + (L x - Z) / Z) :=
        Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (log_le_tangent (hL x hx) hZpos) (hw' x hx))
      have h2 : ∑ x ∈ S, w x * (Real.log Z + (L x - Z) / Z) = m * Real.log Z := by
        have e : ∀ x ∈ S, w x * (Real.log Z + (L x - Z) / Z) =
            w x * Real.log Z + (w x * L x) / Z - w x := by
          intro x _
          field_simp
          ring
        have hLZ : (∑ x ∈ S, w x * L x) / Z = m := by
          rw [hZdef]; field_simp
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_div, ← Finset.sum_mul, hLZ]
        ring
      linarith
    have hy0 : 0 ≤ -Real.log Z := by
      have := Real.log_nonpos hZpos.le (by linarith)
      linarith
    have hφ' : Z - 1 - Real.log Z ≤ -Real.log Z := by
      have : Z ≤ 1 := by linarith
      linarith
    have h4 := neg_log_le_four hZpos hZ
    have hyM : -Real.log Z ≤ -Λ / m := by
      rw [le_div_iff₀ hmpos]
      nlinarith
    have hyM4 : (Real.log Z) ^ 4 ≤ (-Λ / m) ^ 4 := by
      rw [show (Real.log Z) ^ 4 = (-Real.log Z) ^ 4 by ring]
      exact pow_le_pow_left₀ hy0 hyM 4
    have e1 : ∑ x ∈ S, w x * (-Real.log (L x)) = -Λ := by
      rw [hΛ, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have e2 : ∑ x ∈ S, w x * (-Real.log (L x)) ^ 4 = Λ4 :=
      Finset.sum_congr rfl (fun x _ => by ring)
    rw [e1, e2] at hq
    have c1 := mul_le_mul_of_nonneg_left hφ' hmpos.le
    have c2 := mul_le_mul_of_nonneg_left h4 hmpos.le
    have c3 := mul_le_mul_of_nonneg_left (by linarith : 4 * (Real.log Z) ^ 4 ≤ 4 * (-Λ / m) ^ 4)
      hmpos.le
    have e3 : m * (4 * (-Λ / m) ^ 4) = 4 * (m * (-Λ / m) ^ 4) := by ring
    have e4 : m * (4 * (Real.log Z) ^ 4) = 4 * m * (Real.log Z) ^ 4 := by ring
    nlinarith


open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

lemma nullLaw_apply (x : ι → Bool) : nullLaw x = (1 / 2) ^ Fintype.card ι := by
  simp [nullLaw, prodLaw, Finset.prod_const]

lemma nullLaw_pos (x : ι → Bool) : 0 < nullLaw (ι := ι) x := by
  rw [nullLaw_apply]; positivity

lemma nullLaw_sum : ∑ x : ι → Bool, nullLaw (ι := ι) x = 1 := by
  simp only [nullLaw_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

lemma expect_one : expect (nullLaw (ι := ι)) (fun _ => (1 : ℝ)) = 1 := by
  simp [expect, nullLaw_sum]

lemma expect_add (f g : (ι → Bool) → ℝ) :
    expect nullLaw (fun x => f x + g x) = expect nullLaw f + expect nullLaw g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

lemma expect_mul_left (c : ℝ) (f : (ι → Bool) → ℝ) :
    expect nullLaw (fun x => c * f x) = c * expect nullLaw f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

lemma expect_const (c : ℝ) : expect (nullLaw (ι := ι)) (fun _ => c) = c := by
  have := expect_mul_left (ι := ι) c (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this, expect_one, mul_one]

lemma expect_sub (f g : (ι → Bool) → ℝ) :
    expect nullLaw (fun x => f x - g x) = expect nullLaw f - expect nullLaw g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- Under the null law, a function independent of coordinate `j` has zero correlation with
`sgn (x j)`. -/
lemma expect_mul_sgn_of_indep {j : ι} {G : (ι → Bool) → ℝ}
    (hG : ∀ x b, G (Function.update x j b) = G x) :
    expect nullLaw (fun x => G x * sgn (x j)) = 0 := by
  set e : (ι → Bool) → (ι → Bool) := fun x => Function.update x j (!x j) with he_def
  have he : Function.Involutive e := by
    intro x
    simp [he_def]
  have key : ∑ x, nullLaw x * (G x * sgn (x j)) =
      ∑ x, nullLaw (e x) * (G (e x) * sgn (e x j)) :=
    (Equiv.sum_comp (he.toPerm e) (fun x => nullLaw x * (G x * sgn (x j)))).symm
  have hterm : ∀ x, nullLaw (e x) * (G (e x) * sgn (e x j)) =
      -(nullLaw x * (G x * sgn (x j))) := by
    intro x
    have h1 : e x j = !x j := by simp [he_def]
    have h2 : G (e x) = G x := hG x (!x j)
    rw [nullLaw_apply, nullLaw_apply, h1, h2, sgn_not]
    ring
  unfold expect
  have hT : ∑ x, nullLaw x * (G x * sgn (x j)) = -∑ x, nullLaw x * (G x * sgn (x j)) := by
    conv_lhs => rw [key]
    simp only [hterm, Finset.sum_neg_distrib]
  linarith

lemma expect_sgn_eq_zero (j : ι) : expect (nullLaw (ι := ι)) (fun x => sgn (x j)) = 0 := by
  have := expect_mul_sgn_of_indep (j := j) (G := fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simpa using this

/-! ### Invariance under changing a coordinate outside `B` -/

lemma blockLR_update {μ : ι → ℝ} {B : Finset ι} {j : ι} (hj : j ∉ B) (x : ι → Bool) (b : Bool) :
    blockLR μ B (Function.update x j b) = blockLR μ B x := by
  unfold blockLR
  refine Finset.prod_congr rfl (fun k hk => ?_)
  have : k ≠ j := fun h => hj (h ▸ hk)
  rw [Function.update_of_ne this]

lemma usum_update {μ : ι → ℝ} {B : Finset ι} {j : ι} (hj : j ∉ B) (x : ι → Bool) (b : Bool) :
    ∑ k ∈ B, μ k * sgn (Function.update x j b k) = ∑ k ∈ B, μ k * sgn (x k) := by
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have : k ≠ j := fun h => hj (h ▸ hk)
  rw [Function.update_of_ne this]

lemma blockLR_insert {μ : ι → ℝ} {B : Finset ι} {j : ι} (hj : j ∉ B) (x : ι → Bool) :
    blockLR μ (insert j B) x = (1 + μ j * sgn (x j)) * blockLR μ B x := by
  unfold blockLR
  rw [Finset.prod_insert hj]

/-! ### Moments of the block likelihood ratio -/

/-- `E₀ L_B = 1`. -/
lemma expect_blockLR (μ : ι → ℝ) (B : Finset ι) : expect nullLaw (blockLR μ B) = 1 := by
  refine Finset.induction_on B ?_ ?_
  · have : blockLR μ ∅ = fun _ => (1 : ℝ) := by
      funext x; simp [blockLR]
    rw [this, expect_one]
  · intro j B hj ih
    have e : ∀ x, blockLR μ (insert j B) x =
        blockLR μ B x + μ j * (blockLR μ B x * sgn (x j)) := by
      intro x
      rw [blockLR_insert hj]
      ring
    have h0 := expect_mul_sgn_of_indep (j := j) (G := blockLR μ B)
      (fun x b => blockLR_update hj x b)
    have : expect nullLaw (blockLR μ (insert j B)) =
        expect nullLaw (fun x => blockLR μ B x + μ j * (blockLR μ B x * sgn (x j))) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_mul_left, h0, ih]
    ring

/-- `E₀ L_B² = ∏_{j∈B} (1 + μ_j²)`. -/
lemma expect_blockLR_sq (μ : ι → ℝ) (B : Finset ι) :
    expect nullLaw (fun x => blockLR μ B x ^ 2) = ∏ j ∈ B, (1 + μ j ^ 2) := by
  refine Finset.induction_on B ?_ ?_
  · have : (fun x => blockLR μ ∅ x ^ 2) = fun _ => (1 : ℝ) := by
      funext x; simp [blockLR]
    rw [this, expect_one]
    simp
  · intro j B hj ih
    have e : ∀ x, blockLR μ (insert j B) x ^ 2 =
        (1 + μ j ^ 2) * blockLR μ B x ^ 2 + 2 * μ j * (blockLR μ B x ^ 2 * sgn (x j)) := by
      intro x
      rw [blockLR_insert hj]
      linear_combination (μ j ^ 2 * blockLR μ B x ^ 2) * sgn_sq (x j)
    have h0 := expect_mul_sgn_of_indep (j := j) (G := fun x => blockLR μ B x ^ 2)
      (fun x b => by simp only [blockLR_update hj])
    have : expect nullLaw (fun x => blockLR μ (insert j B) x ^ 2) =
        expect nullLaw (fun x => (1 + μ j ^ 2) * blockLR μ B x ^ 2 +
          2 * μ j * (blockLR μ B x ^ 2 * sgn (x j))) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_mul_left, expect_mul_left, h0, ih, Finset.prod_insert hj]
    ring



open GwExponent.Streaming

/-- `E₀ (f - 1)² = E₀ f² - 2 E₀ f + 1`. -/
lemma expect_sq_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    expect nullLaw (fun x => (f x - 1) ^ 2) =
      expect nullLaw (fun x => f x ^ 2) - 2 * expect nullLaw f + 1 := by
  have e : (fun x => (f x - 1) ^ 2) = fun x => (f x ^ 2 - 2 * f x) + 1 := by
    funext x; ring
  rw [e, expect_add, expect_sub, expect_mul_left, expect_const]

/-- Second moment of the residual `R_B = L_B - 1 - ∑_{j∈B} μ_j sgn x_j`. -/
lemma expect_resid_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (B : Finset ι) :
    expect nullLaw (fun x => (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) =
      ∏ j ∈ B, (1 + μ j ^ 2) - 1 - ∑ j ∈ B, μ j ^ 2 := by
  refine Finset.induction_on B ?_ ?_
  · have : (fun x => (blockLR μ ∅ x - 1 - ∑ j ∈ (∅ : Finset ι), μ j * sgn (x j)) ^ 2) =
        fun _ => (0 : ℝ) := by
      funext x; simp [blockLR]
    rw [this]
    simp [expect]
  · intro j B hj ih
    set R : (ι → Bool) → ℝ := fun x => blockLR μ B x - 1 - ∑ k ∈ B, μ k * sgn (x k) with hR
    set G : (ι → Bool) → ℝ := fun x => R x * (blockLR μ B x - 1) with hG
    have hGi : ∀ x b, G (Function.update x j b) = G x := by
      intro x b
      simp only [hG, hR, blockLR_update hj, usum_update hj]
    have h0 : expect nullLaw (fun x => G x * sgn (x j)) = 0 :=
      expect_mul_sgn_of_indep hGi
    have e : ∀ x, (blockLR μ (insert j B) x - 1 - ∑ k ∈ insert j B, μ k * sgn (x k)) ^ 2 =
        R x ^ 2 + 2 * μ j * (G x * sgn (x j)) + μ j ^ 2 * (blockLR μ B x - 1) ^ 2 := by
      intro x
      rw [blockLR_insert hj, Finset.sum_insert hj, hG, hR]
      simp only
      linear_combination (μ j ^ 2 * (blockLR μ B x - 1) ^ 2) * sgn_sq (x j)
    have : expect nullLaw (fun x => (blockLR μ (insert j B) x - 1 -
        ∑ k ∈ insert j B, μ k * sgn (x k)) ^ 2) =
        expect nullLaw (fun x => R x ^ 2 + 2 * μ j * (G x * sgn (x j)) +
          μ j ^ 2 * (blockLR μ B x - 1) ^ 2) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_add, expect_mul_left, expect_mul_left, h0,
      expect_sq_sub_one, expect_blockLR, expect_blockLR_sq]
    rw [ih, Finset.prod_insert hj, Finset.sum_insert hj]
    ring


/-- One step of the moment recursion for a sum of independent signs. -/
lemma moment_step {ι : Type*} [Fintype ι] [DecidableEq ι] {X : (ι → Bool) → ℝ} {j : ι}
    {a S : ℝ} (hX : ∀ x b, X (Function.update x j b) = X x)
    (h1 : expect nullLaw X = 0) (h2 : expect nullLaw (fun x => X x ^ 2) = S)
    (h3 : expect nullLaw (fun x => X x ^ 3) = 0)
    (h4 : expect nullLaw (fun x => X x ^ 4) ≤ 3 * S ^ 2) :
    expect nullLaw (fun x => a * sgn (x j) + X x) = 0 ∧
    expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 2) = S + a ^ 2 ∧
    expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 3) = 0 ∧
    expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 4) ≤ 3 * (S + a ^ 2) ^ 2 := by
  have hXs : expect nullLaw (fun x => X x * sgn (x j)) = 0 :=
    expect_mul_sgn_of_indep hX
  have hX2s : expect nullLaw (fun x => X x ^ 2 * sgn (x j)) = 0 :=
    expect_mul_sgn_of_indep (fun x b => by simp only [hX])
  have hX3s : expect nullLaw (fun x => X x ^ 3 * sgn (x j)) = 0 :=
    expect_mul_sgn_of_indep (fun x b => by simp only [hX])
  have hs : expect nullLaw (fun x => sgn (x j)) = 0 := expect_sgn_eq_zero j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expect_add, expect_mul_left, hs, h1]
    ring
  · have e : ∀ x, (a * sgn (x j) + X x) ^ 2 =
        X x ^ 2 + 2 * a * (X x * sgn (x j)) + a ^ 2 := by
      intro x
      linear_combination a ^ 2 * sgn_sq (x j)
    have : expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 2) =
        expect nullLaw (fun x => X x ^ 2 + 2 * a * (X x * sgn (x j)) + a ^ 2) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_add, expect_mul_left, hXs, expect_const, h2]
    ring
  · have e : ∀ x, (a * sgn (x j) + X x) ^ 3 =
        X x ^ 3 + 3 * a * (X x ^ 2 * sgn (x j)) + 3 * a ^ 2 * X x + a ^ 3 * sgn (x j) := by
      intro x
      linear_combination (a ^ 3 * sgn (x j) + 3 * a ^ 2 * X x) * sgn_sq (x j)
    have : expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 3) =
        expect nullLaw (fun x => X x ^ 3 + 3 * a * (X x ^ 2 * sgn (x j)) +
          3 * a ^ 2 * X x + a ^ 3 * sgn (x j)) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_add, expect_add, expect_mul_left, expect_mul_left,
      expect_mul_left, hX2s, h3, h1, hs]
    ring
  · have e : ∀ x, (a * sgn (x j) + X x) ^ 4 =
        X x ^ 4 + 4 * a * (X x ^ 3 * sgn (x j)) + 6 * a ^ 2 * X x ^ 2 +
          4 * a ^ 3 * (X x * sgn (x j)) + a ^ 4 := by
      intro x
      linear_combination (6 * a ^ 2 * X x ^ 2 + 4 * a ^ 3 * X x * sgn (x j) +
        a ^ 4 * (sgn (x j) ^ 2 + 1)) * sgn_sq (x j)
    have : expect nullLaw (fun x => (a * sgn (x j) + X x) ^ 4) =
        expect nullLaw (fun x => X x ^ 4 + 4 * a * (X x ^ 3 * sgn (x j)) +
          6 * a ^ 2 * X x ^ 2 + 4 * a ^ 3 * (X x * sgn (x j)) + a ^ 4) := by
      congr 1
      funext x
      exact e x
    rw [this, expect_add, expect_add, expect_add, expect_add, expect_mul_left,
      expect_mul_left, expect_mul_left, hX3s, hXs, h2, expect_const]
    nlinarith [h4, sq_nonneg (a ^ 2), sq_nonneg S]

/-- Moments of `∑_{k∈B} a_k sgn x_k`: mean zero, variance `∑ a²`, third moment zero and a
bound on the fourth moment. -/
lemma expect_sum_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (B : Finset ι) :
    expect nullLaw (fun x => ∑ k ∈ B, a k * sgn (x k)) = 0 ∧
    expect nullLaw (fun x => (∑ k ∈ B, a k * sgn (x k)) ^ 2) = ∑ k ∈ B, a k ^ 2 ∧
    expect nullLaw (fun x => (∑ k ∈ B, a k * sgn (x k)) ^ 3) = 0 ∧
    expect nullLaw (fun x => (∑ k ∈ B, a k * sgn (x k)) ^ 4) ≤ 3 * (∑ k ∈ B, a k ^ 2) ^ 2 := by
  refine Finset.induction_on B ?_ ?_
  · have h0 : (fun x : ι → Bool => ∑ k ∈ (∅ : Finset ι), a k * sgn (x k)) = fun _ => (0 : ℝ) := by
      funext x; simp
    simp only [h0, Finset.sum_empty]
    simp [expect]
  · intro j B hj ih
    have e : ∀ x : ι → Bool, ∑ k ∈ insert j B, a k * sgn (x k) = a j * sgn (x j) + ∑ k ∈ B, a k * sgn (x k) := by
      intro x
      rw [Finset.sum_insert hj]
    have hX : ∀ (x : ι → Bool) (b : Bool), (fun x => ∑ k ∈ B, a k * sgn (x k)) (Function.update x j b) =
        (fun x => ∑ k ∈ B, a k * sgn (x k)) x := by
      intro x b
      simp only [usum_update hj]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨o1, o2, o3, o4⟩ := moment_step (a := a j) (j := j) hX i1 i2 i3 i4
    rw [Finset.sum_insert hj]
    have hfun2 : (fun x : ι → Bool => (∑ k ∈ insert j B, a k * sgn (x k)) ^ 2) =
        fun x => (a j * sgn (x j) + ∑ k ∈ B, a k * sgn (x k)) ^ 2 := by
      funext x; rw [e x]
    have hfun3 : (fun x : ι → Bool => (∑ k ∈ insert j B, a k * sgn (x k)) ^ 3) =
        fun x => (a j * sgn (x j) + ∑ k ∈ B, a k * sgn (x k)) ^ 3 := by
      funext x; rw [e x]
    have hfun4 : (fun x : ι → Bool => (∑ k ∈ insert j B, a k * sgn (x k)) ^ 4) =
        fun x => (a j * sgn (x j) + ∑ k ∈ B, a k * sgn (x k)) ^ 4 := by
      funext x; rw [e x]
    have hfun1 : (fun x : ι → Bool => ∑ k ∈ insert j B, a k * sgn (x k)) =
        fun x => a j * sgn (x j) + ∑ k ∈ B, a k * sgn (x k) := funext e
    rw [hfun1, hfun2, hfun3, hfun4]
    refine ⟨o1, ?_, o3, ?_⟩
    · rw [o2]; ring
    · exact le_of_le_of_eq o4 (by ring)


/-! ### Logarithmic bounds for the block likelihood ratio -/

lemma logdiff_pos_bound {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 2) :
    0 ≤ Real.log (1 + μ) - Real.log (1 - μ) ∧
      Real.log (1 + μ) - Real.log (1 - μ) ≤ 3 * μ := by
  have hp : 0 < 1 - μ := by linarith
  have hq : 0 < 1 + μ := by linarith
  have hlo : Real.log (1 - μ) ≤ Real.log (1 + μ) := Real.log_le_log hp (by linarith)
  refine ⟨by linarith, ?_⟩
  have h1' : Real.log (1 + μ) ≤ μ := by
    have := Real.log_le_sub_one_of_pos hq
    linarith
  have h2 : -Real.log (1 - μ) ≤ μ / (1 - μ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
    rw [Real.log_inv] at this
    have e : (1 - μ)⁻¹ - 1 = μ / (1 - μ) := by
      field_simp
      ring
    linarith
  have h3 : μ / (1 - μ) ≤ 2 * μ := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - 2 * μ)]
  linarith

lemma logdiff_abs_le {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    |Real.log (1 + μ) - Real.log (1 - μ)| ≤ 3 * |μ| := by
  rcases le_total 0 μ with h0 | h0
  · rw [abs_of_nonneg h0] at hμ ⊢
    have := logdiff_pos_bound h0 hμ
    rw [abs_of_nonneg this.1]
    exact this.2
  · have h0' : 0 ≤ -μ := by linarith
    have hb : -μ ≤ 1 / 2 := by linarith [(abs_le.mp hμ).1]
    have := logdiff_pos_bound h0' hb
    have e1 : (1 : ℝ) + -μ = 1 - μ := by ring
    have e2 : (1 : ℝ) - -μ = 1 + μ := by ring
    rw [e1, e2] at this
    rw [abs_of_nonpos h0]
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]

lemma a_sq_le {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    ((Real.log (1 + μ) - Real.log (1 - μ)) / 2) ^ 2 ≤ 9 / 4 * μ ^ 2 := by
  have h := logdiff_abs_le hμ
  have h2 : (Real.log (1 + μ) - Real.log (1 - μ)) ^ 2 ≤ (3 * |μ|) ^ 2 := by
    rw [← sq_abs (Real.log (1 + μ) - Real.log (1 - μ))]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs] at h2
  have e : ((Real.log (1 + μ) - Real.log (1 - μ)) / 2) ^ 2 =
      (Real.log (1 + μ) - Real.log (1 - μ)) ^ 2 / 4 := by ring
  rw [e]
  nlinarith [h2]

lemma r_bounds {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    -(2 / 3) * μ ^ 2 ≤ Real.log (1 - μ ^ 2) / 2 ∧ Real.log (1 - μ ^ 2) / 2 ≤ 0 := by
  have hμ2 : μ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg μ) hμ 2
    rw [sq_abs] at this
    linarith
  have hp : 0 < 1 - μ ^ 2 := by linarith
  have hle1 : 1 - μ ^ 2 ≤ 1 := by nlinarith [sq_nonneg μ]
  constructor
  · have h1 := one_sub_inv_le_log hp
    have h2 : 1 / (1 - μ ^ 2) ≤ 1 + 4 / 3 * μ ^ 2 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg μ) (by linarith : (0:ℝ) ≤ 1 / 4 - μ ^ 2)]
    linarith
  · have := Real.log_nonpos hp.le hle1
    linarith

lemma one_add_mul_sgn_pos {μ : ℝ} (hμ : |μ| ≤ 1 / 2) (b : Bool) : 0 < 1 + μ * sgn b := by
  have := abs_le.mp hμ
  cases b <;> simp [sgn] <;> linarith [this.1, this.2]

lemma log_one_add_mul_sgn {μ : ℝ} (hμ : |μ| ≤ 1 / 2) (b : Bool) :
    Real.log (1 + μ * sgn b) =
      (Real.log (1 + μ) - Real.log (1 - μ)) / 2 * sgn b + Real.log (1 - μ ^ 2) / 2 := by
  have hb := abs_le.mp hμ
  have h1 : 0 < 1 + μ := by linarith
  have h2 : 0 < 1 - μ := by linarith
  have hr : Real.log (1 - μ ^ 2) = Real.log (1 + μ) + Real.log (1 - μ) := by
    rw [show 1 - μ ^ 2 = (1 + μ) * (1 - μ) by ring, Real.log_mul h1.ne' h2.ne']
  cases b
  · have e : (1 : ℝ) + μ * sgn false = 1 - μ := by simp [sgn]; ring
    rw [e, hr]
    simp [sgn]
    ring
  · have e : (1 : ℝ) + μ * sgn true = 1 + μ := by simp [sgn]
    rw [e, hr]
    simp [sgn]
    ring

/-- The log of the block likelihood ratio: a sign sum plus a deterministic shift. -/
lemma log_blockLR {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (B : Finset ι)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) (x : ι → Bool) :
    Real.log (blockLR μ B x) =
      ∑ k ∈ B, (Real.log (1 + μ k) - Real.log (1 - μ k)) / 2 * sgn (x k) +
        ∑ k ∈ B, Real.log (1 - μ k ^ 2) / 2 := by
  unfold blockLR
  rw [Real.log_prod (fun k _ => (one_add_mul_sgn_pos (hμ k) (x k)).ne'), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => log_one_add_mul_sgn (hμ k) (x k))

/-- Shift by a constant: the fourth moment of `X + ρ`. -/
lemma expect_shift4 {ι : Type*} [Fintype ι] [DecidableEq ι] (X : (ι → Bool) → ℝ) (ρ S : ℝ)
    (h1 : expect nullLaw X = 0) (h2 : expect nullLaw (fun x => X x ^ 2) = S)
    (h3 : expect nullLaw (fun x => X x ^ 3) = 0) :
    expect nullLaw (fun x => (X x + ρ) ^ 4) =
      expect nullLaw (fun x => X x ^ 4) + 6 * ρ ^ 2 * S + ρ ^ 4 := by
  have e : ∀ x, (X x + ρ) ^ 4 = X x ^ 4 + 4 * ρ * X x ^ 3 + 6 * ρ ^ 2 * X x ^ 2 +
      4 * ρ ^ 3 * X x + ρ ^ 4 := fun x => by ring
  have : expect nullLaw (fun x => (X x + ρ) ^ 4) = expect nullLaw (fun x =>
      X x ^ 4 + 4 * ρ * X x ^ 3 + 6 * ρ ^ 2 * X x ^ 2 + 4 * ρ ^ 3 * X x + ρ ^ 4) := by
    congr 1
    funext x
    exact e x
  rw [this, expect_add, expect_add, expect_add, expect_add, expect_mul_left, expect_mul_left,
    expect_mul_left, h3, h2, h1, expect_const]
  ring

/-- The fourth moment of the log block likelihood ratio. -/
lemma log4_bound_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (B : Finset ι)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) {v : ℝ} (hv : ∑ k ∈ B, μ k ^ 2 ≤ v) (hv1 : v ≤ 1) :
    expect nullLaw (fun x => (∑ k ∈ B, (Real.log (1 + μ k) - Real.log (1 - μ k)) / 2 *
        sgn (x k) + ∑ k ∈ B, Real.log (1 - μ k ^ 2) / 2) ^ 4) ≤ 23 * v ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := expect_sum_moments
    (fun k => (Real.log (1 + μ k) - Real.log (1 - μ k)) / 2) B
  have hsh := expect_shift4 (fun x => ∑ k ∈ B, (Real.log (1 + μ k) - Real.log (1 - μ k)) / 2 *
      sgn (x k)) (∑ k ∈ B, Real.log (1 - μ k ^ 2) / 2) (∑ k ∈ B, ((Real.log (1 + μ k) -
      Real.log (1 - μ k)) / 2) ^ 2) m1 m2 m3
  rw [hsh]
  set Sμ := ∑ k ∈ B, μ k ^ 2 with hSμ
  set Sa := ∑ k ∈ B, ((Real.log (1 + μ k) - Real.log (1 - μ k)) / 2) ^ 2 with hSa
  set ρ := ∑ k ∈ B, Real.log (1 - μ k ^ 2) / 2 with hρ
  have hS0 : 0 ≤ Sμ := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hSa' : Sa ≤ 9 / 4 * Sμ := by
    rw [hSa, hSμ, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => a_sq_le (hμ k))
  have hρ1 : -(2 / 3) * Sμ ≤ ρ := by
    have e : -(2 / 3) * Sμ = ∑ k ∈ B, -(2 / 3) * μ k ^ 2 := by
      rw [hSμ, Finset.mul_sum]
    rw [e, hρ]
    exact Finset.sum_le_sum (fun k _ => (r_bounds (hμ k)).1)
  have hρ2 : ρ ≤ 0 := Finset.sum_nonpos (fun k _ => (r_bounds (hμ k)).2)
  have hρsq : ρ ^ 2 ≤ 4 / 9 * Sμ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ ρ + 2 / 3 * Sμ)
      (by linarith : (0:ℝ) ≤ 2 / 3 * Sμ - ρ)]
  have hSμ1 : Sμ ≤ 1 := le_trans hv hv1
  have hSv : Sμ ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hS0 hv 2
  have hSa2 : Sa ^ 2 ≤ 81 / 16 * Sμ ^ 2 := by nlinarith
  have h6 : ρ ^ 2 * Sa ≤ Sμ ^ 3 := by
    have := mul_le_mul hρsq hSa' hSa0 (by positivity)
    nlinarith [this]
  have hρ4 : ρ ^ 4 ≤ Sμ ^ 2 := by
    have h := mul_le_mul hρsq hρsq (sq_nonneg ρ) (by positivity)
    have h' : ρ ^ 4 ≤ (4 / 9 * Sμ ^ 2) * (4 / 9 * Sμ ^ 2) := by nlinarith [h]
    have hS2le : Sμ ^ 2 ≤ 1 := by nlinarith
    have hS4 : Sμ ^ 4 ≤ Sμ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hS2le (sq_nonneg Sμ)
      have e : Sμ ^ 4 = Sμ ^ 2 * Sμ ^ 2 := by ring
      rw [e]
      linarith
    nlinarith [h', hS4, sq_nonneg Sμ]
  have hS3 : Sμ ^ 3 ≤ Sμ ^ 2 := by
    nlinarith [sq_nonneg Sμ]
  nlinarith [m4, hSa2, h6, hρ4, hS3, hSv]


/-- Second moment of the residual: `E₀ R_B² ≤ v²`. -/
lemma expect_resid_le {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (B : Finset ι)
    {v : ℝ} (hv : ∑ j ∈ B, μ j ^ 2 ≤ v) (hv1 : v ≤ 1) :
    expect nullLaw (fun x => (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) ≤ v ^ 2 := by
  rw [expect_resid_sq]
  have hS0 : 0 ≤ ∑ j ∈ B, μ j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hP : ∏ j ∈ B, (1 + μ j ^ 2) ≤ Real.exp (∑ j ∈ B, μ j ^ 2) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity)
      (fun j _ => by linarith [Real.add_one_le_exp (μ j ^ 2)])
  have hE := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x := ∑ j ∈ B, μ j ^ 2) (by rw [abs_of_nonneg hS0]; linarith))).2
  have hSv : (∑ j ∈ B, μ j ^ 2) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hS0 hv 2
  linarith

/-- Linearity of the conditional expectation in the integrand. -/
lemma condE0_lin {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type*} [DecidableEq T]
    (H : (ι → Bool) → T) (μ : ι → ℝ) (B : Finset ι) (t : T) :
    condE0 H (fun x => ∑ j ∈ B, μ j * sgn (x j)) t =
      ∑ j ∈ B, μ j * condE0 H (fun x => sgn (x j)) t := by
  unfold condE0
  rw [show (∑ x ∈ univ.filter (fun x => H x = t), nullLaw x * ∑ j ∈ B, μ j * sgn (x j)) =
      ∑ j ∈ B, ∑ x ∈ univ.filter (fun x => H x = t), nullLaw x * (μ j * sgn (x j)) from by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => by ring)

end GwExponent.Streaming.BKA

open GwExponent.Streaming

namespace GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reverse-KL contribution of one weak block (see the module docstring). -/
theorem block_kl {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) (μ : ι → ℝ)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) (B : Finset ι) {v : ℝ} (hv : ∑ j ∈ B, μ j ^ 2 ≤ v) (hv1 : v ≤ 1) :
    ∑ t, tLaw nullLaw H t * (condE0 H (blockLR μ B) t - 1 - Real.log (condE0 H (blockLR μ B) t)) ≤
      4 * ∑ t, tLaw nullLaw H t * (∑ j ∈ B, μ j * condE0 H (fun x => sgn (x j)) t) ^ 2 +
        116 * v ^ 2 := by
  have hLpos : ∀ x : ι → Bool, 0 < blockLR μ B x := fun x =>
    Finset.prod_pos (fun k _ => BKA.one_add_mul_sgn_pos (hμ k) (x k))
  have hfib : ∀ t : T, tLaw nullLaw H t *
      (condE0 H (blockLR μ B) t - 1 - Real.log (condE0 H (blockLR μ B) t)) ≤
      4 * (tLaw nullLaw H t * (condE0 H (fun x => ∑ j ∈ B, μ j * sgn (x j)) t) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x => H x = t),
          nullLaw x * (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x => H x = t),
          nullLaw x * (Real.log (blockLR μ B x)) ^ 4) := by
    intro t
    rcases (univ.filter (fun x : ι → Bool => H x = t)).eq_empty_or_nonempty with hS | hS
    · have h0 : tLaw nullLaw H t = 0 := by
        unfold tLaw
        rw [hS]
        simp
      rw [h0]
      simp [hS]
    · have key := BKA.phi_fiber_bound (univ.filter (fun x : ι → Bool => H x = t)) nullLaw
        (fun x _ => BKA.nullLaw_pos x) (blockLR μ B) (fun x => ∑ j ∈ B, μ j * sgn (x j))
        (fun x => blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) (fun x _ => hLpos x)
        (fun x _ => by ring) hS
      have hm : tLaw nullLaw H t = ∑ x ∈ univ.filter (fun x : ι → Bool => H x = t), nullLaw x :=
        rfl
      have hne : tLaw nullLaw H t ≠ 0 := by
        rw [hm]
        exact (Finset.sum_pos (fun x _ => BKA.nullLaw_pos x) hS).ne'
      have hsq := BKA.sq_div_eq (∑ x ∈ univ.filter (fun x : ι → Bool => H x = t), nullLaw x *
        (∑ j ∈ B, μ j * sgn (x j))) (tLaw nullLaw H t) hne
      rw [← hm] at key
      simp only [condE0]
      rw [← hsq]
      linarith [key]
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ (univ : Finset T)) => hfib t)
  have hE1 : ∑ t : T, ∑ x ∈ univ.filter (fun x : ι → Bool => H x = t),
      nullLaw x * (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2 =
      expect nullLaw (fun x => (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) := by
    unfold expect
    exact Finset.sum_fiberwise _ _ _
  have hE4 : ∑ t : T, ∑ x ∈ univ.filter (fun x : ι → Bool => H x = t),
      nullLaw x * (Real.log (blockLR μ B x)) ^ 4 =
      expect nullLaw (fun x => (Real.log (blockLR μ B x)) ^ 4) := by
    unfold expect
    exact Finset.sum_fiberwise _ _ _
  have hfinal : ∑ t : T, (4 * (tLaw nullLaw H t * (condE0 H (fun x => ∑ j ∈ B, μ j * sgn (x j)) t) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => H x = t),
          nullLaw x * (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => H x = t),
          nullLaw x * (Real.log (blockLR μ B x)) ^ 4)) =
      4 * ∑ t, tLaw nullLaw H t * (∑ j ∈ B, μ j * condE0 H (fun x => sgn (x j)) t) ^ 2 +
        4 * expect nullLaw (fun x => (blockLR μ B x - 1 - ∑ j ∈ B, μ j * sgn (x j)) ^ 2) +
        4 * expect nullLaw (fun x => (Real.log (blockLR μ B x)) ^ 4) := by
    simp only [BKA.condE0_lin]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hE1, hE4]
  have hE2 := BKA.expect_resid_le μ B hv hv1
  have hE3 : expect nullLaw (fun x => (Real.log (blockLR μ B x)) ^ 4) ≤ 23 * v ^ 2 := by
    have e : (fun x => (Real.log (blockLR μ B x)) ^ 4) = fun x =>
        (∑ k ∈ B, (Real.log (1 + μ k) - Real.log (1 - μ k)) / 2 * sgn (x k) +
          ∑ k ∈ B, Real.log (1 - μ k ^ 2) / 2) ^ 4 :=
      funext (fun x => by rw [BKA.log_blockLR μ B hμ x])
    rw [e]
    exact BKA.log4_bound_gen μ B hμ hv hv1
  have hsum' := hsum.trans_eq hfinal
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  linarith [hsum', hE2, hE3, hv2]

end GwExponent.Streaming

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Unary queries: means and variances (package `SQUnaryVar`)

Source: SQ.md sect. 2.2, consequence of Lemma 2.4: "for a unary φ : Z → [0,1] with null mean p₀,
sd(P_φ)² = n^-2 ∑_l Var_s φ(l,·) ≤ Var_{D₀}(φ)/n ≤ p₀(1-p₀)/n"; sect. 1.1 "D_θ / D₀ - 1 = g_θ(l, s)".

Statements (`Z = L × (Fin 2 → Bool)`, uniform `eθ` on `Z`).
* `uMean_eq_eθ`: `uMean μ₀ φ = eθ_Z (φ · (1 + gDen μ₀))` (the random-time law has density `1 + g` w.r.t. `D₀`).
* `gDen_zero`: `gDen 0 z = 0`; `uMean_zero_eq`: `uMean 0 φ = eθ_Z φ`.
* `uMean_mem`: `|μ₀| ≤ 1` and `φ ∈ [0,1]` give `uMean μ₀ φ ∈ [0,1]`.
* `uSdSum_le_varU`: `uSdSum φ ≤ n · varU_Z φ` (law of total variance, one direction), any real `φ`.
* `varU_le_of_unit`: for `f ∈ [0,1]` on any finite type, `varU f ≤ eθ f (1 - eθ f)`.

Proof plan.
* `uMean_eq_eθ`: `mlExt (φ l) y = ∑_s prodLaw y s · φ l s` and `prodLaw y s = (1/4) ∏_b (1 + y_b sgn s_b)`
  (`Fin.prod_univ_two`, `ring`); `card Z = card L · 4` (`Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_bool`);
  `Fintype.sum_prod_type`; `field_simp`. Empty `L`: both sides are `0` (division by `0`), handle by cases on `card L`.
* `gDen_zero`: `simp [gDen]`. `uMean_zero_eq`: `uMean_eq_eθ` and `gDen_zero`.
* `uMean_mem`: `uMean_eq_eθ`; `1 + gDen = ∏_b (1 + μ₀ sgn) ≥ 0` (each factor `≥ 0` from `|μ₀| ≤ 1`, `sgn = ±1`), and
  `eθ_Z (1 + gDen) = 1` when `L` is non-empty (`∑_s ∏_b (1 + y_b sgn s_b) = 4`: `Fintype.prod_sum` over `Fin 2 → Bool`
  or the explicit four terms). Then `0 ≤ eθ(φ(1+g)) ≤ eθ(1+g) = 1`. Empty `L`: `uMean = 0`.
* `uSdSum_le_varU`: `nullVar (φ l) = E₀ (φ l)² - (E₀ φ l)²` with `E₀ ψ = (1/4) ∑_s ψ s` (`nullLaw`: `prodLaw 0 = 1/4`);
  `n varU φ = ∑_l E₀ (φ l)² - (∑_l E₀ φ l)²/n ≥ ∑_l E₀ (φ l)² - ∑_l (E₀ φ l)²` by `sq_sum_le_card_mul_sum_sq`.
  Empty `L`: both sides `0`.
* `varU_le_of_unit`: `f² ≤ f` pointwise (`mul_le_of_le_one_left`), so `eθ f² ≤ eθ f` (`Finset.sum_le_sum`,
  `div_le_div_of_nonneg_right`); `varU f ≤ eθ f - (eθ f)²`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L]

/-! ### Helper lemmas (private) -/

/-- A sum over `Fin 2 → Bool` written as its four terms. -/
private lemma uv_sum_fin2 (g : (Fin 2 → Bool) → ℝ) :
    ∑ s, g s = g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false] := by
  have h : ∑ s : Fin 2 → Bool, g s = ∑ p : Bool × Bool, g ![p.1, p.2] := by
    refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool) _ _ ?_
    intro s
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h, Fintype.sum_prod_type]
  simp
  ring

/-- `|sgn b| = 1`. -/
private lemma uv_abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

/-- Cardinality of `L × (Fin 2 → Bool)` as a real number. -/
private lemma uv_card_Z :
    (Fintype.card (L × (Fin 2 → Bool)) : ℝ) = (Fintype.card L : ℝ) * 4 := by
  simp [Fintype.card_prod, Fintype.card_bool]

/-- Uniform expectation over `L × (Fin 2 → Bool)` as a double sum. -/
private lemma uv_eθ_Z (g : L × (Fin 2 → Bool) → ℝ) :
    eθ g = (∑ l, ∑ s, g (l, s)) / ((Fintype.card L : ℝ) * 4) := by
  unfold eθ
  rw [Fintype.sum_prod_type, uv_card_Z]

/-- Monotonicity of the uniform expectation. -/
private lemma uv_eθ_mono {Θ : Type*} [Fintype Θ] {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) :
    eθ f ≤ eθ g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- Null expectation on `Fin 2 → Bool`: `E₀ f = (1/4) ∑_s f s`. -/
private lemma uv_expect_nullLaw (f : (Fin 2 → Bool) → ℝ) :
    GwExponent.Streaming.expect nullLaw f = (∑ s, f s) / 4 := by
  unfold GwExponent.Streaming.expect nullLaw prodLaw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  simp only [sgn]
  ring

/-- Multilinear extension on `Fin 2`: `mlExt f y = (1/4) ∑_s ∏_b (1 + y_b sgn s_b) f s`. -/
private lemma uv_mlExt_fin2 (f : (Fin 2 → Bool) → ℝ) (y : Fin 2 → ℝ) :
    mlExt f y = (∑ s, (1 + y 0 * sgn (s 0)) * (1 + y 1 * sgn (s 1)) * f s) / 4 := by
  unfold mlExt GwExponent.Streaming.expect prodLaw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  ring

/-- The density factor `1 + gDen μ0 (l, s)` as a product over the two signs. -/
private lemma uv_one_add_gDen (μ0 : L × Fin 2 → ℝ) (l : L) (s : Fin 2 → Bool) :
    1 + gDen μ0 (l, s) = (1 + μ0 (l, 0) * sgn (s 0)) * (1 + μ0 (l, 1) * sgn (s 1)) := by
  unfold gDen
  rw [Fin.prod_univ_two]
  ring

/-- For each `l`, the density factors sum to `4` over the signs. -/
private lemma uv_sum_one_add_gDen (μ0 : L × Fin 2 → ℝ) (l : L) :
    ∑ s : Fin 2 → Bool, (1 + gDen μ0 (l, s)) = 4 := by
  simp only [uv_one_add_gDen]
  rw [uv_sum_fin2]
  simp [sgn]
  ring

theorem uMean_eq_eθ (μ0 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ) :
    uMean μ0 φ = eθ (fun z : L × (Fin 2 → Bool) => φ z.1 z.2 * (1 + gDen μ0 z)) := by
  unfold uMean
  rw [uv_eθ_Z]
  simp only [uv_mlExt_fin2, uv_one_add_gDen]
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card L : ℝ) 4]
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem gDen_zero (z : L × (Fin 2 → Bool)) : gDen (0 : L × Fin 2 → ℝ) z = 0 := by
  simp [gDen]

theorem uMean_zero_eq (φ : L → (Fin 2 → Bool) → ℝ) :
    uMean 0 φ = eθ (fun z : L × (Fin 2 → Bool) => φ z.1 z.2) := by
  have h := uMean_eq_eθ (L := L) 0 φ
  simp only [gDen_zero, add_zero, mul_one] at h
  exact h

theorem uMean_mem (μ0 : L × Fin 2 → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) (φ : L → (Fin 2 → Bool) → ℝ)
    (hφ : ∀ l s, 0 ≤ φ l s ∧ φ l s ≤ 1) : 0 ≤ uMean μ0 φ ∧ uMean μ0 φ ≤ 1 := by
  -- the density factor is a product of nonnegative terms
  have hw_nonneg : ∀ z : L × (Fin 2 → Bool), 0 ≤ 1 + gDen μ0 z := by
    intro z
    have h : 1 + gDen μ0 z = ∏ b, (1 + μ0 (z.1, b) * sgn (z.2 b)) := by
      unfold gDen
      ring
    rw [h]
    apply Finset.prod_nonneg
    intro b _
    have h1 : |μ0 (z.1, b) * sgn (z.2 b)| ≤ 1 := by
      rw [abs_mul, uv_abs_sgn, mul_one]
      exact hμ _
    have h2 := (abs_le.mp h1).1
    linarith
  -- the density integrates to one over the uniform law on Z
  have hw_le : eθ (fun z : L × (Fin 2 → Bool) => 1 + gDen μ0 z) ≤ 1 := by
    rw [uv_eθ_Z]
    simp only [uv_sum_one_add_gDen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact div_le_one_of_le₀ le_rfl (by positivity)
  rw [uMean_eq_eθ]
  constructor
  · unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hφ _ _).1 (hw_nonneg z))
      (Nat.cast_nonneg _)
  · calc eθ (fun z : L × (Fin 2 → Bool) => φ z.1 z.2 * (1 + gDen μ0 z))
        ≤ eθ (fun z : L × (Fin 2 → Bool) => 1 + gDen μ0 z) :=
          uv_eθ_mono fun z => mul_le_of_le_one_left (hw_nonneg z) (hφ _ _).2
      _ ≤ 1 := hw_le

theorem uSdSum_le_varU (φ : L → (Fin 2 → Bool) → ℝ) :
    uSdSum φ ≤ Fintype.card L * varU (fun z : L × (Fin 2 → Bool) => φ z.1 z.2) := by
  unfold uSdSum varU
  simp only [nullVar, uv_expect_nullLaw, uv_eθ_Z]
  rcases Nat.eq_zero_or_pos (Fintype.card L) with h0 | hpos
  · have : IsEmpty L := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn : (0 : ℝ) < Fintype.card L := by exact_mod_cast hpos
    have hsq : (∑ l, ∑ s, φ l s) ^ 2 ≤ (Fintype.card L : ℝ) * ∑ l, (∑ s, φ l s) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset L)) (f := fun l => ∑ s, φ l s)
      simpa [Finset.card_univ] using h
    have hn' : (Fintype.card L : ℝ) ≠ 0 := ne_of_gt hn
    -- the right-hand side: n (A / (4n) - (B / (4n))²) = A / 4 - B² / (16 n)
    have hR : (Fintype.card L : ℝ) * ((∑ l, ∑ s, φ l s ^ 2) / ((Fintype.card L : ℝ) * 4)
        - ((∑ l, ∑ s, φ l s) / ((Fintype.card L : ℝ) * 4)) ^ 2)
        = (∑ l, ∑ s, φ l s ^ 2) / 4 - (∑ l, ∑ s, φ l s) ^ 2 / (16 * (Fintype.card L : ℝ)) := by
      field_simp
      ring
    -- the left-hand side: ∑_l (Q_l / 4 - (E_l / 4)²) = A / 4 - ∑_l E_l² / 16
    have hL : ∑ l, ((∑ s, φ l s ^ 2) / 4 - ((∑ s, φ l s) / 4) ^ 2)
        = (∑ l, ∑ s, φ l s ^ 2) / 4 - (∑ l, (∑ s, φ l s) ^ 2) / 16 := by
      simp only [div_pow]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
      norm_num
    have hS : (∑ l, ∑ s, φ l s) ^ 2 / (16 * (Fintype.card L : ℝ))
        ≤ (∑ l, (∑ s, φ l s) ^ 2) / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hsq]
    rw [hR, hL]
    linarith [hS]

theorem varU_le_of_unit {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    varU f ≤ eθ f * (1 - eθ f) := by
  unfold varU
  have h1 : eθ (fun z => f z ^ 2) ≤ eθ f :=
    uv_eθ_mono fun z => by nlinarith [(hf z).1, (hf z).2]
  have h2 : eθ f * (1 - eθ f) = eθ f - (eθ f) ^ 2 := by ring
  rw [h2]
  linarith

end GwExponent.Algebra

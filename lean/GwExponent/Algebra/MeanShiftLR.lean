-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LikelihoodRatio
import GwExponent.Algebra.ChirpOneSlot

/-!
# Prop. 1.1: the single-label likelihood ratio passes the mean-shift criterion (package `MeanShiftLR`)

Generic finite form. Let `N = |Θ|`, `H = ‖μ₀‖²`, `|μ₀ᵢ μ_{θ,i}| ≤ 1/2`, `∑ᵢ (μ₀ᵢ μ_{θ,i})² ≤ ρ` for all `θ`,
`|E_θ ⟨μ₀, μ_θ⟩| ≤ α`. Then for `p = lrFun μ₀`:
  `Δ ≥ (e^{H - ρ} - 1 - H)/N - α - ρ`.
(Proof: `F(μ_θ) - 1 ≥ e^{z_θ} - 1 ≥ z_θ` with `z_θ = ⟨μ₀, μ_θ⟩ - ρ`; at `θ₀`, `F(μ₀) - 1 ≥ e^{H-ρ} - 1`.
No Jensen needed.)

Chirp form (`N = n² = m⁶`, `H = h²`, `ρ = h⁴/n`, `α = h² √(260/m)` from `chirp_oneSlot` and Cauchy-Schwarz):
explicit parameter conditions under which `c σ ≤ Δ` (mean-shift criterion of CONTEXT.md sect. 2 holds for a
width-1 ROABP). Satisfiable, e.g. `c = 1`, `m = 10⁷`, `h² = 200`.

Source: LOWER.md sect. 1.2, Prop. 1.1.

Proof plan.
`lr_gap_ge`: `mlExt_lrFun`; `prod_one_add_ge_exp` with `xᵢ = μ₀ᵢ μ_{θ,i}`; `Real.add_one_le_exp`;
split `∑_θ` at `θ₀` (`Finset.sum_erase_add` / `Finset.add_sum_erase`); `mlExt f 0 = 1`
(`mlExt_lrFun` at `y = 0`); divide by `N ≥ 1`.
`chirp_lr_gap`: instantiate with `chirp_normSq`, `chirp_abs_le` (`|μ₀ᵢ μ_{θ,i}| ≤ h²/n ≤ 1/2`),
`ρ = h⁴/n` from `∑ (μ₀ᵢ μ_{θ,i})² ≤ (h²/n) ∑ μ₀ᵢ²`; `α`: `|E X| ≤ √(E X²)` and `chirp_oneSlot` with `a = μ₀`.
`Fintype.card (Label m) = m⁶`.
`chirp_lr_meanShift`: `σ² ≤ e^{h²} - 1 < e^{h²}` (`nullVar_lrFun_le`), `σ ≥ h` (`nullVar_lrFun_ge`),
`e^{h²-1} - 1 - h² ≥ e^{h²-1}/2` for `h² ≥ 4`, `hlog` ⇔ `e^{h²/2 - 1}/(2 m⁶) ≥ c + 1/2`
(`Real.exp_log`, `Real.log_le_iff_le_exp`), and `h²√(260/m) + h⁴/m³ ≤ h/2 ≤ σ/2`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [Fintype Θ] [DecidableEq Θ] in
/-- Pointwise lower bound on the shift: `F(μ_θ) - 1 ≥ exp(⟨μ₀, μ_θ⟩ - ρ) - 1` (the `∑ x²` term is `≤ ρ`). -/
private lemma shift_ge_exp (μ : Θ → ι → ℝ) (θ0 θ : Θ) {ρ : ℝ}
    (hsmall : ∀ θ i, |μ θ0 i * μ θ i| ≤ 1 / 2) (hρ : ∀ θ, ∑ i, (μ θ0 i * μ θ i) ^ 2 ≤ ρ) :
    Real.exp (∑ i, μ θ0 i * μ θ i - ρ) - 1 ≤ shift μ (lrFun (μ θ0)) θ := by
  have h1 := prod_one_add_ge_exp (fun i => μ θ0 i * μ θ i) (fun i => hsmall θ i)
  have h0 : mlExt (lrFun (μ θ0)) 0 = 1 := by rw [mlExt_lrFun]; simp
  have h4 : Real.exp (∑ i, μ θ0 i * μ θ i - ρ) ≤ ∏ i, (1 + μ θ0 i * μ θ i) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    linarith [hρ θ]
  have h5 := Real.add_one_le_exp (∑ i, μ θ0 i * μ θ i - ρ)
  unfold shift
  rw [mlExt_lrFun, h0]
  linarith

/-- Cauchy-Schwarz for the uniform average: `(E f)² ≤ E f²`. -/
private lemma eθ_sq_le {Θ' : Type*} [Fintype Θ'] (f : Θ' → ℝ) (hN : 0 < Fintype.card Θ') :
    (eθ f) ^ 2 ≤ eθ (fun θ => f θ ^ 2) := by
  unfold eθ
  have hNr : (0 : ℝ) < Fintype.card Θ' := by exact_mod_cast hN
  have hsum := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Θ')) (f := f)
  rw [Finset.card_univ] at hsum
  rw [div_pow, div_le_div_iff₀ (pow_pos hNr 2) hNr]
  nlinarith [mul_le_mul_of_nonneg_right hsum hNr.le]

/-- Chirp frame bound: `|E_θ ⟨μ_θ, μ₀⟩| ≤ h² √(260/m)` from `chirp_oneSlot` with `a = μ₀`. -/
private lemma chirp_alpha (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (_hh : 0 ≤ h) (θ0 : Label m) :
    |eθ (fun θ => ∑ i, chirpMean m h θ0 i * chirpMean m h θ i)| ≤
      h ^ 2 * Real.sqrt (260 / (m : ℝ)) := by
  have hNpos : 0 < Fintype.card (Label m) := Fintype.card_pos_iff.mpr ⟨θ0⟩
  have hOS : ∀ a : CIdx m → ℝ, eθ (fun θ => (∑ i, chirpMean m h θ i * a i) ^ 2) ≤
      260 * h ^ 2 / (m : ℝ) * ∑ i, a i ^ 2 := chirp_oneSlot m hm h
  have hH : ∑ i, chirpMean m h θ0 i ^ 2 = h ^ 2 := chirp_normSq m hm h θ0
  have hOS' := hOS (chirpMean m h θ0)
  rw [hH] at hOS'
  have hcs : (eθ (fun θ => ∑ i, chirpMean m h θ i * chirpMean m h θ0 i)) ^ 2 ≤
      eθ (fun θ => (∑ i, chirpMean m h θ i * chirpMean m h θ0 i) ^ 2) :=
    eθ_sq_le _ hNpos
  have hcomm : ∀ θ, ∑ i, chirpMean m h θ0 i * chirpMean m h θ i =
      ∑ i, chirpMean m h θ i * chirpMean m h θ0 i :=
    fun θ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [hcomm]
  have hsq2 : (eθ (fun θ => ∑ i, chirpMean m h θ i * chirpMean m h θ0 i)) ^ 2 ≤
      (h ^ 2 * Real.sqrt (260 / (m : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have e : (260 * h ^ 2 / (m : ℝ)) * h ^ 2 = (h ^ 2) ^ 2 * (260 / (m : ℝ)) := by ring
    linarith [hcs, hOS', e]
  calc |eθ (fun θ => ∑ i, chirpMean m h θ i * chirpMean m h θ0 i)|
      ≤ Real.sqrt ((h ^ 2 * Real.sqrt (260 / (m : ℝ))) ^ 2) := Real.abs_le_sqrt hsq2
    _ = h ^ 2 * Real.sqrt (260 / (m : ℝ)) := Real.sqrt_sq (by positivity)

theorem lr_gap_ge (μ : Θ → ι → ℝ) (θ0 : Θ) {H ρ α : ℝ} (hH : ∑ i, μ θ0 i ^ 2 = H)
    (hsmall : ∀ θ i, |μ θ0 i * μ θ i| ≤ 1 / 2) (hρ : ∀ θ, ∑ i, (μ θ0 i * μ θ i) ^ 2 ≤ ρ)
    (hα : |eθ (fun θ => ∑ i, μ θ0 i * μ θ i)| ≤ α) :
    (Real.exp (H - ρ) - 1 - H) / Fintype.card Θ - α - ρ ≤ gap μ (lrFun (μ θ0)) := by
  have hN1 : 1 ≤ Fintype.card Θ := Fintype.card_pos_iff.mpr ⟨θ0⟩
  have hNr : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hN1
  have hρ0 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) (hρ θ0)
  -- g θ = shift θ - (S θ - ρ) ≥ 0, where S θ = ∑ᵢ μ₀ᵢ μ_θᵢ
  have hlow : ∀ θ, 0 ≤ shift μ (lrFun (μ θ0)) θ - (∑ i, μ θ0 i * μ θ i - ρ) := by
    intro θ
    have h1 := shift_ge_exp μ θ0 θ hsmall hρ
    have h2 := Real.add_one_le_exp (∑ i, μ θ0 i * μ θ i - ρ)
    linarith
  have hS0 : ∑ i, μ θ0 i * μ θ0 i = H := by
    rw [← hH]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hg0 : Real.exp (H - ρ) - 1 - H + ρ ≤
      shift μ (lrFun (μ θ0)) θ0 - (∑ i, μ θ0 i * μ θ0 i - ρ) := by
    have h1 := shift_ge_exp μ θ0 θ0 hsmall hρ
    rw [hS0] at h1 ⊢
    linarith
  have hsplit : ∑ θ, shift μ (lrFun (μ θ0)) θ =
      ∑ θ, (∑ i, μ θ0 i * μ θ i - ρ) +
        ∑ θ, (shift μ (lrFun (μ θ0)) θ - (∑ i, μ θ0 i * μ θ i - ρ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have hgsum : shift μ (lrFun (μ θ0)) θ0 - (∑ i, μ θ0 i * μ θ0 i - ρ) ≤
      ∑ θ, (shift μ (lrFun (μ θ0)) θ - (∑ i, μ θ0 i * μ θ i - ρ)) :=
    Finset.single_le_sum (f := fun θ => shift μ (lrFun (μ θ0)) θ - (∑ i, μ θ0 i * μ θ i - ρ))
      (fun θ _ => hlow θ) (Finset.mem_univ θ0)
  have hSsum : ∑ θ, (∑ i, μ θ0 i * μ θ i - ρ) =
      ∑ θ, ∑ i, μ θ0 i * μ θ i - Fintype.card Θ * ρ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hEq : ∑ θ, ∑ i, μ θ0 i * μ θ i =
      eθ (fun θ => ∑ i, μ θ0 i * μ θ i) * Fintype.card Θ := by
    simp only [eθ]
    rw [div_mul_cancel₀ _ hNr.ne']
  have hE : -α ≤ eθ (fun θ => ∑ i, μ θ0 i * μ θ i) := (abs_le.mp hα).1
  have hgap : gap μ (lrFun (μ θ0)) = (∑ θ, shift μ (lrFun (μ θ0)) θ) / Fintype.card Θ := rfl
  rw [hgap, le_div_iff₀ hNr]
  have hXN : (Real.exp (H - ρ) - 1 - H) / Fintype.card Θ * Fintype.card Θ =
      Real.exp (H - ρ) - 1 - H := div_mul_cancel₀ _ hNr.ne'
  have hEN : -α * Fintype.card Θ ≤ eθ (fun θ => ∑ i, μ θ0 i * μ θ i) * Fintype.card Θ :=
    mul_le_mul_of_nonneg_right hE hNr.le
  have hexp : ((Real.exp (H - ρ) - 1 - H) / Fintype.card Θ - α - ρ) * Fintype.card Θ =
      (Real.exp (H - ρ) - 1 - H) - α * Fintype.card Θ - ρ * Fintype.card Θ := by
    rw [sub_mul, sub_mul, hXN]
  rw [hexp]
  linarith [hXN, hEN, hEq, hSsum, hsplit, hgsum, hg0, hρ0]

theorem chirp_lr_gap (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) (hh2 : h ^ 2 ≤ (m : ℝ) ^ 3 / 2)
    (θ0 : Label m) :
    (Real.exp (h ^ 2 - h ^ 4 / (m : ℝ) ^ 3) - 1 - h ^ 2) / (m : ℝ) ^ 6 - h ^ 2 * Real.sqrt (260 / m)
        - h ^ 4 / (m : ℝ) ^ 3 ≤
      gap (chirpMean m h) (lrFun (chirpMean m h θ0)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hsqrt : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 := Real.sq_sqrt hn.le
  have hcard : (Fintype.card (Label m) : ℝ) = (m : ℝ) ^ 6 := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hH : ∑ i, chirpMean m h θ0 i ^ 2 = h ^ 2 := chirp_normSq m hm h θ0
  have hab : ∀ θ i, |chirpMean m h θ i| ≤ h / Real.sqrt ((m : ℝ) ^ 3) := fun θ i => by
    have := chirp_abs_le m hm h θ i
    rwa [abs_of_nonneg hh] at this
  have hB0 : 0 ≤ h / Real.sqrt ((m : ℝ) ^ 3) := div_nonneg hh (Real.sqrt_nonneg _)
  have hB2 : (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, hsqrt, div_le_iff₀ hn]
    linarith
  have hsmall : ∀ θ i, |chirpMean m h θ0 i * chirpMean m h θ i| ≤ 1 / 2 := fun θ i => by
    rw [abs_mul]
    calc |chirpMean m h θ0 i| * |chirpMean m h θ i|
        ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) * (h / Real.sqrt ((m : ℝ) ^ 3)) :=
          mul_le_mul (hab θ0 i) (hab θ i) (abs_nonneg _) hB0
      _ = (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 := by ring
      _ ≤ 1 / 2 := hB2
  have hsq : ∀ θ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := fun θ i => by
    have h1 := hab θ i
    calc chirpMean m h θ i ^ 2 = |chirpMean m h θ i| ^ 2 := (sq_abs _).symm
      _ ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 := by gcongr
      _ = h ^ 2 / (m : ℝ) ^ 3 := by rw [div_pow, hsqrt]
  have hρ : ∀ θ, ∑ i, (chirpMean m h θ0 i * chirpMean m h θ i) ^ 2 ≤ h ^ 4 / (m : ℝ) ^ 3 :=
    fun θ => by
      calc ∑ i, (chirpMean m h θ0 i * chirpMean m h θ i) ^ 2
          ≤ ∑ i, chirpMean m h θ0 i ^ 2 * (h ^ 2 / (m : ℝ) ^ 3) :=
            Finset.sum_le_sum fun i _ => by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (hsq θ i) (sq_nonneg _)
        _ = h ^ 2 * (h ^ 2 / (m : ℝ) ^ 3) := by rw [← Finset.sum_mul, hH]
        _ = h ^ 4 / (m : ℝ) ^ 3 := by ring
  have hα := chirp_alpha m hm hh θ0
  have key := lr_gap_ge (chirpMean m h) θ0 (H := h ^ 2) (ρ := h ^ 4 / (m : ℝ) ^ 3)
    (α := h ^ 2 * Real.sqrt (260 / (m : ℝ))) hH hsmall hρ hα
  rw [hcard] at key
  exact key

/-- **Prop. 1.1 (finite form).** Under explicit, jointly satisfiable conditions the one-label likelihood
ratio (a width-1 ROABP with `2n` layers) satisfies the mean-shift criterion `c σ ≤ Δ`. -/
theorem chirp_lr_meanShift (m : ℕ) (hm : 1 ≤ m) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hh4 : 4 ≤ h ^ 2)
    (hρ1 : h ^ 4 ≤ (m : ℝ) ^ 3) (hsmall : h * Real.sqrt (260 / m) + h ^ 3 / (m : ℝ) ^ 3 ≤ 1 / 2)
    (hlog : 2 * Real.log (2 * Real.exp 1 * (c + 1 / 2) * (m : ℝ) ^ 6) ≤ h ^ 2) (θ0 : Label m) :
    c * Real.sqrt (nullVar (lrFun (chirpMean m h θ0))) ≤
      gap (chirpMean m h) (lrFun (chirpMean m h θ0)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have hH : ∑ i, chirpMean m h θ0 i ^ 2 = h ^ 2 := chirp_normSq m hm h θ0
  have h2 : h ^ 2 ≤ (m : ℝ) ^ 3 / 2 := by nlinarith
  have hgap := chirp_lr_gap m hm hh h2 θ0
  have hlo : h ^ 2 ≤ nullVar (lrFun (chirpMean m h θ0)) := by
    have := nullVar_lrFun_ge (chirpMean m h θ0)
    rwa [hH] at this
  have hhi : nullVar (lrFun (chirpMean m h θ0)) ≤ Real.exp (h ^ 2) - 1 := by
    have := nullVar_lrFun_le (chirpMean m h θ0)
    rwa [hH] at this
  set σ2 := nullVar (lrFun (chirpMean m h θ0)) with hσ2
  set s := Real.sqrt σ2 with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = σ2 := Real.sq_sqrt (by linarith [sq_nonneg h])
  have hs_lo : h ≤ s := by nlinarith
  have hE2 : Real.exp (h ^ 2 / 2) ^ 2 = Real.exp (h ^ 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hs_hi : s ≤ Real.exp (h ^ 2 / 2) := by
    rw [hsdef, Real.sqrt_le_left (Real.exp_nonneg _), hE2]
    linarith [Real.exp_pos (h ^ 2)]
  -- main term of the gap bound
  have hρle : h ^ 4 / (m : ℝ) ^ 3 ≤ 1 := (div_le_one hn).mpr hρ1
  have hexp1 : Real.exp (h ^ 2 - 1) ≤ Real.exp (h ^ 2 - h ^ 4 / (m : ℝ) ^ 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hquad : 1 + h ^ 2 ≤ Real.exp (h ^ 2 - 1) / 2 := by
    have hy32 : 3 / 2 ≤ (h ^ 2 - 1) / 2 := by linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ (h ^ 2 - 1) / 2 by linarith)
    have hEy : Real.exp ((h ^ 2 - 1) / 2) ^ 2 = Real.exp (h ^ 2 - 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [← hEy]
    have hq0 : 0 ≤ 1 + (h ^ 2 - 1) / 2 + ((h ^ 2 - 1) / 2) ^ 2 / 2 := by positivity
    have hsq4 : (1 + (h ^ 2 - 1) / 2 + ((h ^ 2 - 1) / 2) ^ 2 / 2) ^ 2 ≥ 4 + 4 * ((h ^ 2 - 1) / 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy32) (sub_nonneg.2 hy32)]
    nlinarith [mul_le_mul hq hq hq0 (le_trans hq0 hq)]
  have hmainLB : Real.exp (h ^ 2 - 1) / (2 * (m : ℝ) ^ 6) ≤
      (Real.exp (h ^ 2 - h ^ 4 / (m : ℝ) ^ 3) - 1 - h ^ 2) / (m : ℝ) ^ 6 := by
    have hB : Real.exp (h ^ 2 - 1) / 2 ≤ Real.exp (h ^ 2 - h ^ 4 / (m : ℝ) ^ 3) - 1 - h ^ 2 := by
      linarith
    rw [div_le_div_iff₀ (by positivity) hm6]
    nlinarith [mul_le_mul_of_nonneg_right hB hm6.le]
  have htail : h ^ 2 * Real.sqrt (260 / (m : ℝ)) + h ^ 4 / (m : ℝ) ^ 3 ≤ h / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hh
    have e : h * (h * Real.sqrt (260 / (m : ℝ)) + h ^ 3 / (m : ℝ) ^ 3) =
        h ^ 2 * Real.sqrt (260 / (m : ℝ)) + h ^ 4 / (m : ℝ) ^ 3 := by ring
    linarith
  have hfinal1 : Real.exp (h ^ 2 - 1) / (2 * (m : ℝ) ^ 6) - s / 2 ≤
      gap (chirpMean m h) (lrFun (chirpMean m h θ0)) := by
    linarith [hgap, hmainLB, htail, hs_lo]
  -- the constant condition: (c + 1/2) s ≤ e^{h²-1} / (2 m⁶)
  have hP : 0 < 2 * Real.exp 1 * (c + 1 / 2) * (m : ℝ) ^ 6 := by positivity
  have hlog' : Real.log (2 * Real.exp 1 * (c + 1 / 2) * (m : ℝ) ^ 6) ≤ h ^ 2 / 2 := by
    linarith [hlog]
  have hP' : 2 * Real.exp 1 * (c + 1 / 2) * (m : ℝ) ^ 6 ≤ Real.exp (h ^ 2 / 2) :=
    (Real.log_le_iff_le_exp hP).mp hlog'
  have hQs : Real.exp 1 * ((2 * (c + 1 / 2) * (m : ℝ) ^ 6) * s) ≤
      Real.exp 1 * Real.exp (h ^ 2 - 1) := by
    have e1 : Real.exp 1 * Real.exp (h ^ 2 - 1) = Real.exp (h ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp 1 * ((2 * (c + 1 / 2) * (m : ℝ) ^ 6) * s)
        = (2 * Real.exp 1 * (c + 1 / 2) * (m : ℝ) ^ 6) * s := by ring
      _ ≤ Real.exp (h ^ 2 / 2) * s := mul_le_mul_of_nonneg_right hP' hs0
      _ ≤ Real.exp (h ^ 2 / 2) * Real.exp (h ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hs_hi (Real.exp_nonneg _)
      _ = Real.exp (h ^ 2) := by rw [← hE2]; ring
      _ = Real.exp 1 * Real.exp (h ^ 2 - 1) := e1.symm
  have hQ : (2 * (c + 1 / 2) * (m : ℝ) ^ 6) * s ≤ Real.exp (h ^ 2 - 1) :=
    le_of_mul_le_mul_left hQs (Real.exp_pos 1)
  have hA' : (c + 1 / 2) * s ≤ Real.exp (h ^ 2 - 1) / (2 * (m : ℝ) ^ 6) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hQ]
  linarith [hfinal1, hA']

end GwExponent.Algebra

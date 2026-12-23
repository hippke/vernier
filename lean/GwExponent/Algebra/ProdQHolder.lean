-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# FACTORS Lemma 2.1 (a): Hoelder with `k` equal exponents for the `1/k` quasi-norm (package `ProdQHolder`)

For real functions `v_i` (`i ∈ s`, `k = |s| ≥ 1`) on a finite uniform label space:
  `‖∏_i v_i‖_{1/k} ≤ ∏_i ‖v_i‖_1`, i.e. `E_θ ∏_i |v_i|^{1/k} ≤ ∏_i (E_θ |v_i|)^{1/k}`.
The case `Θ = ∅` is trivial (`eθ = 0`). Source: FACTORS.md sect. 2, Lemma 2.1 (a) (proof: Hoelder).

Proof plan (AM-GM instead of Hoelder).
1. `qMass_prod_le`. Put `a_i = eθ |v_i| ≥ 0`. If some `a_i = 0` with `Θ ≠ ∅`, then `v_i = 0` everywhere
   (`Finset.sum_eq_zero_iff_of_nonneg`), so the left side is `0` (`Finset.prod_eq_zero`, `Real.zero_rpow`).
   If `Θ = ∅`, both sides are `0` / `≥ 0` (`eθ` unfolds to `0 / 0`).
   Otherwise all `a_i > 0`; for each `θ`, `∏_i (|v_i θ| / a_i)^{1/k} ≤ ∑_i (1/k) |v_i θ| / a_i`
   (`Real.geom_mean_le_arith_mean_weighted` with weights `1/k`, `∑ w = 1` from `s.card = k`).
   Average over `θ`: the right side becomes `∑_i (1/k) · 1 = 1`. Multiply by `∏_i a_i^{1/k}`
   (`Real.mul_rpow`, `Finset.prod_mul_distrib`, `Real.finset_prod_rpow`).
2. `qNorm_prod_le`: raise step 1 to the power `k` (`Real.rpow_le_rpow`, `1/(1/k) = k`,
   `Real.rpow_natCast`, `← Real.rpow_mul`, `Finset.prod_pow`). Note `|∏ v| = ∏ |v|` (`Finset.abs_prod`) and
   `(∏ |v_i|)^{1/k} = ∏ |v_i|^{1/k}` (`Real.finset_prod_rpow`).
3. `qMass_half_mul_le`: step 1 with `s = univ : Finset (Fin 2)`, `v 0 = v`, `v 1 = w`
   (`Fin.prod_univ_two`), and `a^{1/2} b^{1/2} = √(ab)` (`Real.sqrt_eq_rpow`, `Real.mul_rpow`).
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] {κ : Type*}

/-- `eθ` of a nonnegative family is nonnegative. -/
private lemma eθ_abs_nonneg (v : Θ → ℝ) : 0 ≤ eθ (fun θ => |v θ|) := by
  unfold eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- If `eθ |v| = 0` then `v` vanishes at every label (`θ` is a label, so `Θ` is nonempty). -/
private lemma eθ_abs_eq_zero_imp (v : Θ → ℝ) (h : eθ (fun θ => |v θ|) = 0) (θ : Θ) :
    v θ = 0 := by
  have hpos : (0 : ℝ) < Fintype.card Θ := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨θ⟩
  have hsum : ∑ θ, |v θ| = 0 := by
    unfold eθ at h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => abs_nonneg (v θ))).mp hsum θ
    (Finset.mem_univ θ)
  exact abs_eq_zero.mp h2

/-- Product of rpow's of nonnegative numbers: `∏ f_i^r = (∏ f_i)^r`. -/
private lemma prod_rpow_of_nonneg' {ι' : Type*} (s : Finset ι') (f : ι' → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]


theorem qMass_prod_le (s : Finset κ) (hs : s.Nonempty) (v : κ → Θ → ℝ) :
    qMass (1 / (s.card : ℝ)) (fun θ => ∏ i ∈ s, v i θ) ≤
      ∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ)) := by
  have hq : ∀ (p : ℝ) (f : Θ → ℝ),
      qMass p f = (∑ θ, |f θ| ^ p) / (Fintype.card Θ : ℝ) := fun _ _ => rfl
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hp : (0 : ℝ) < 1 / (s.card : ℝ) := by positivity
  by_cases h0 : ∃ i ∈ s, eθ (fun θ => |v i θ|) = 0
  · -- some factor vanishes: then the product vanishes pointwise and so does the left side
    obtain ⟨i, hi, hA⟩ := h0
    have hz : ∀ θ, ∏ j ∈ s, v j θ = 0 := fun θ =>
      Finset.prod_eq_zero hi (eθ_abs_eq_zero_imp (v i) hA θ)
    have hR : ∏ j ∈ s, eθ (fun θ => |v j θ|) ^ (1 / (s.card : ℝ)) = 0 :=
      Finset.prod_eq_zero hi (by rw [hA]; exact Real.zero_rpow hp.ne')
    have h0p : (0 : ℝ) ^ (1 / (s.card : ℝ)) = 0 := Real.zero_rpow hp.ne'
    rw [hR, hq]
    simp only [hz, abs_zero, h0p, Finset.sum_const_zero, zero_div, le_refl]
  · push_neg at h0
    have hApos : ∀ i ∈ s, 0 < eθ (fun θ => |v i θ|) := fun i hi =>
      lt_of_le_of_ne (eθ_abs_nonneg (v i)) (h0 i hi).symm
    obtain ⟨i₀, hi₀⟩ := hs
    have hN : (0 : ℝ) < Fintype.card Θ := by
      have hpos := hApos i₀ hi₀
      by_contra hc
      have hc0 : (Fintype.card Θ : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
      unfold eθ at hpos
      rw [hc0, div_zero] at hpos
      exact lt_irrefl _ hpos
    -- `eθ |v_i|` times the number of labels is the sum of `|v_i|`
    have hsumA : ∀ i ∈ s, ∑ θ, |v i θ| = eθ (fun θ => |v i θ|) * (Fintype.card Θ : ℝ) := by
      intro i _
      unfold eθ
      exact (div_mul_cancel₀ _ hN.ne').symm
    have hw : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    -- weighted AM-GM for each label
    have hAM : ∀ θ, ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ)) ≤
        ∑ i ∈ s, (1 / (s.card : ℝ)) * (|v i θ| / eθ (fun θ => |v i θ|)) := by
      intro θ
      exact Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ))
        (fun i => |v i θ| / eθ (fun θ => |v i θ|))
        (fun i _ => hp.le) hw (fun i hi => div_nonneg (abs_nonneg _) (hApos i hi).le)
    -- average over labels: the normalised sum is at most the number of labels
    have hsum_bound : ∑ θ, ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ)) ≤
        (Fintype.card Θ : ℝ) := by
      calc ∑ θ, ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ))
          ≤ ∑ θ, ∑ i ∈ s, (1 / (s.card : ℝ)) * (|v i θ| / eθ (fun θ => |v i θ|)) :=
            Finset.sum_le_sum fun θ _ => hAM θ
        _ = ∑ i ∈ s, ∑ θ, (1 / (s.card : ℝ)) * (|v i θ| / eθ (fun θ => |v i θ|)) :=
            Finset.sum_comm
        _ = ∑ i ∈ s, (1 / (s.card : ℝ)) * (Fintype.card Θ : ℝ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.mul_sum, ← Finset.sum_div, hsumA i hi,
              mul_div_cancel_left₀ _ (hApos i hi).ne']
        _ = (Fintype.card Θ : ℝ) := by rw [← Finset.sum_mul, hw, one_mul]
    -- factorisation of each term of the left side
    have hfac : ∀ θ, |∏ i ∈ s, v i θ| ^ (1 / (s.card : ℝ)) =
        (∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) *
          ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ)) := by
      intro θ
      rw [Finset.abs_prod, ← prod_rpow_of_nonneg' s (fun i => |v i θ|)
        (fun i _ => abs_nonneg _) _, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hA0 := (hApos i hi).ne'
      rw [← Real.mul_rpow (hApos i hi).le (div_nonneg (abs_nonneg _) (hApos i hi).le)]
      congr 1
      field_simp
    rw [hq, div_le_iff₀ hN]
    calc ∑ θ, |∏ i ∈ s, v i θ| ^ (1 / (s.card : ℝ))
        = ∑ θ, (∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) *
            ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ)) :=
          Finset.sum_congr rfl fun θ _ => hfac θ
      _ = (∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) *
            ∑ θ, ∏ i ∈ s, (|v i θ| / eθ (fun θ => |v i θ|)) ^ (1 / (s.card : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) * (Fintype.card Θ : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_bound
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (eθ_abs_nonneg _) _)

theorem qNorm_prod_le (s : Finset κ) (hs : s.Nonempty) (v : κ → Θ → ℝ) :
    qNorm (1 / (s.card : ℝ)) (fun θ => ∏ i ∈ s, v i θ) ≤ ∏ i ∈ s, eθ (fun θ => |v i θ|) := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hmass := qMass_prod_le s hs v
  have hnn : 0 ≤ qMass (1 / (s.card : ℝ)) (fun θ => ∏ i ∈ s, v i θ) := by
    show 0 ≤ (∑ θ, |∏ i ∈ s, v i θ| ^ (1 / (s.card : ℝ))) / (Fintype.card Θ : ℝ)
    exact div_nonneg (Finset.sum_nonneg fun θ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Nat.cast_nonneg _)
  have hfac : ∀ i ∈ s, (eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) ^ (s.card : ℝ) =
      eθ (fun θ => |v i θ|) := by
    intro i _
    rw [← Real.rpow_mul (eθ_abs_nonneg _), one_div_mul_cancel hk.ne', Real.rpow_one]
  unfold qNorm
  rw [one_div_one_div]
  calc qMass (1 / (s.card : ℝ)) (fun θ => ∏ i ∈ s, v i θ) ^ (s.card : ℝ)
      ≤ (∏ i ∈ s, eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) ^ (s.card : ℝ) :=
        Real.rpow_le_rpow hnn hmass hk.le
    _ = ∏ i ∈ s, (eθ (fun θ => |v i θ|) ^ (1 / (s.card : ℝ))) ^ (s.card : ℝ) :=
        (prod_rpow_of_nonneg' s _ (fun i _ => Real.rpow_nonneg (eθ_abs_nonneg _) _) _).symm
    _ = ∏ i ∈ s, eθ (fun θ => |v i θ|) := Finset.prod_congr rfl hfac

theorem qMass_half_mul_le (v w : Θ → ℝ) :
    qMass (1 / 2) (fun θ => v θ * w θ) ≤
      Real.sqrt (eθ (fun θ => |v θ|) * eθ (fun θ => |w θ|)) := by
  have h := qMass_prod_le (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty ![v, w]
  have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hcard] at h
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (eθ_abs_nonneg v) (eθ_abs_nonneg w)]
  exact h

end GwExponent.Algebra

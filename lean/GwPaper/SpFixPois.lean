-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScFixPois

/-!
# SpFixPois

Soundness of the mass loop `spPois`.
Plan: copy of `ScFixPois.sc_pois_le` (loop invariant by induction on the fuel: `w ≤ q μ^{j+1}/(j+1)!`,
`q x^j/j! ≤ xp`, `q Σ_{i≤j} x^i/i! ≤ T`, `(EL - T) q / EU ≤ q (1 - chiSf j t)` from
`EL ≤ q e^x ≤ EU`; `Nat.cast_div_le`, `Nat.cast_sub` cases).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private lemma spfp_P_le {q EL EU T : ℕ} {t : ℝ} {k : ℕ} (hq : 0 < q) (hEU0 : 0 < EU) (ht : 0 ≤ t)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU)
    (hT : (q : ℝ) * tailPoly k t ≤ T) :
    (((EL - T) * q / EU : ℕ) : ℝ) ≤ q * (1 - chiSf k t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hEUr : (0 : ℝ) < EU := by exact_mod_cast hEU0
  by_cases h : EL ≤ T
  · have : EL - T = 0 := Nat.sub_eq_zero_of_le h
    rw [this]
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero]
    exact mul_nonneg hqr.le (GwPaper.Sg.sc_one_sub_chiSf_nonneg k ht)
  · rw [not_le] at h
    have hsub : (((EL - T : ℕ)) : ℝ) = (EL : ℝ) - T := Nat.cast_sub h.le
    have hex : 0 < Real.exp (t / 2) := Real.exp_pos _
    set E := Real.exp (t / 2) with hE
    set tp := tailPoly k t with htp
    have hA0 : (0 : ℝ) ≤ ((EL - T : ℕ) : ℝ) := Nat.cast_nonneg _
    have hA : (((EL - T : ℕ)) : ℝ) ≤ q * E - q * tp := by
      rw [hsub]; linarith
    have h1 : (((EL - T) * q / EU : ℕ) : ℝ) ≤ (((EL - T : ℕ) : ℝ) * q) / EU := by
      have := (Nat.cast_div_le (α := ℝ) (m := (EL - T) * q) (n := EU))
      simpa using this
    have h2 : (((EL - T : ℕ) : ℝ) * q) / EU ≤ (((EL - T : ℕ) : ℝ) * q) / (q * E) :=
      div_le_div_of_nonneg_left (mul_nonneg hA0 hqr.le) (by positivity) hEU
    have h3 : (((EL - T : ℕ) : ℝ) * q) / (q * E) ≤ ((q * E - q * tp) * q) / (q * E) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hqr.le) (by positivity)
    have h4 : ((q * E - q * tp) * q) / (q * E) = q * (1 - chiSf k t) := by
      unfold chiSf
      rw [Real.exp_neg, ← hE, ← htp]
      field_simp
    linarith

private lemma spfp_loop {q an ad xn xd EL EU : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad)
    (hxd : 0 < xd) (hEU0 : 0 < EU) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) (J : ℕ) :
    ∀ (k w xp T acc : ℕ),
      (w : ℝ) ≤ q * (((an : ℝ) / ad) ^ (k + 1) / ((k + 1).factorial : ℝ)) →
      (q : ℝ) * ((t / 2) ^ k / (k.factorial : ℝ)) ≤ xp →
      (q : ℝ) * tailPoly k t ≤ T →
      (acc : ℝ) ≤ q * ∑ j ∈ range k, ((an : ℝ) / ad) ^ (j + 1) / ((j + 1).factorial : ℝ) * (1 - chiSf j t) →
      (spPoisLoop q an ad xn xd EL EU J k w xp T acc : ℝ) ≤
        q * ∑ j ∈ range (k + J), ((an : ℝ) / ad) ^ (j + 1) / ((j + 1).factorial : ℝ) * (1 - chiSf j t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hadr : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdr : (0 : ℝ) < xd := by exact_mod_cast hxd
  induction J with
  | zero =>
    intro k w xp T acc _ _ _ hacc
    simpa [spPoisLoop] using hacc
  | succ J ih =>
    intro k w xp T acc hw hxp hT hacc
    have hrw : spPoisLoop q an ad xn xd EL EU (J + 1) k w xp T acc =
        spPoisLoop q an ad xn xd EL EU J (k + 1) (w * an / (ad * (k + 2)))
          (xp * xn / (xd * (k + 1)) + 1) (T + (xp * xn / (xd * (k + 1)) + 1))
          (acc + w * ((EL - T) * q / EU) / q) := rfl
    rw [hrw]
    have hk : k + (J + 1) = k + 1 + J := by omega
    rw [hk]
    set μ : ℝ := (an : ℝ) / ad with hμ
    have hμ0 : 0 ≤ μ := by positivity
    have hx0 : 0 ≤ t / 2 := by linarith
    have hP := spfp_P_le (k := k) hq hEU0 ht hEL hEU hT
    have hc := GwPaper.Sg.sc_one_sub_chiSf_nonneg k ht
    have hacc' : ((acc + w * ((EL - T) * q / EU) / q : ℕ) : ℝ) ≤
        q * ∑ j ∈ range (k + 1), μ ^ (j + 1) / ((j + 1).factorial : ℝ) * (1 - chiSf j t) := by
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      have hPn : (0 : ℝ) ≤ (((EL - T) * q / EU : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((w * ((EL - T) * q / EU) / q : ℕ) : ℝ) ≤ (w : ℝ) * (((EL - T) * q / EU : ℕ) : ℝ) / q := by
        have := (Nat.cast_div_le (α := ℝ) (m := w * ((EL - T) * q / EU)) (n := q))
        simpa using this
      have h2 : (w : ℝ) * (((EL - T) * q / EU : ℕ) : ℝ) / q ≤
          (q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ))) * (q * (1 - chiSf k t)) / q := by
        apply div_le_div_of_nonneg_right _ hqr.le
        exact mul_le_mul hw hP hPn (by positivity)
      have h3 : (q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ))) * (q * (1 - chiSf k t)) / q =
          q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ) * (1 - chiSf k t)) := by
        field_simp
      linarith
    have hw' : ((w * an / (ad * (k + 2)) : ℕ) : ℝ) ≤
        q * (μ ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) := by
      have h1 : ((w * an / (ad * (k + 2)) : ℕ) : ℝ) ≤ (w : ℝ) * an / (ad * (k + 2)) := by
        have := (Nat.cast_div_le (α := ℝ) (m := w * an) (n := ad * (k + 2)))
        simpa using this
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : (w : ℝ) * an / (ad * (k + 2)) = (w : ℝ) * μ / (k + 2) := by
        rw [hμ]; field_simp
      have h3 : (w : ℝ) * μ / (k + 2) ≤ q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ)) * μ / (k + 2) := by
        apply div_le_div_of_nonneg_right _ hk1.le
        exact mul_le_mul_of_nonneg_right hw hμ0
      have h4 : q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ)) * μ / (k + 2) =
          q * (μ ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ (k + 1)]; push_cast; field_simp; ring
      linarith
    have hxp' : (q : ℝ) * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
        ((xp * xn / (xd * (k + 1)) + 1 : ℕ) : ℝ) := by
      have h1 : (xp : ℝ) * xn / (xd * (k + 1)) ≤ ((xp * xn / (xd * (k + 1)) : ℕ) : ℝ) + 1 := by
        have h := Nat.lt_mul_div_succ (xp * xn) (show 0 < xd * (k + 1) by positivity)
        have h' : ((xp * xn : ℕ) : ℝ) < ((xd * (k + 1) : ℕ) : ℝ) * ((xp * xn / (xd * (k + 1)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h
        have hpos : (0 : ℝ) < xd * (k + 1) := by positivity
        rw [div_le_iff₀ hpos]
        push_cast at h' ⊢
        nlinarith
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : (q : ℝ) * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
          (xp : ℝ) * xn / (xd * (k + 1)) := by
        have e : (xp : ℝ) * xn / (xd * (k + 1)) = (xp : ℝ) * ((xn : ℝ) / xd) / (k + 1) := by
          field_simp
        rw [e, hx]
        have : (q : ℝ) * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
            (q * ((t / 2) ^ k / (k.factorial : ℝ))) * (t / 2) / (k + 1) := by
          rw [Nat.factorial_succ k]; push_cast; field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hk2.le
        exact mul_le_mul_of_nonneg_right hxp hx0
      push_cast at h1 ⊢
      linarith
    have hT' : (q : ℝ) * tailPoly (k + 1) t ≤ ((T + (xp * xn / (xd * (k + 1)) + 1) : ℕ) : ℝ) := by
      rw [tailPoly_succ, mul_add]
      push_cast at hxp' ⊢
      linarith
    exact ih (k + 1) _ _ _ _ hw' hxp' hT' hacc'

theorem sp_pois_le {q an ad xn xd EL EU J : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd)
    (hEU0 : 0 < EU) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) :
    (spPois q an ad xn xd EL EU J : ℝ) ≤
      q * ∑ j ∈ range J, ((an : ℝ) / ad) ^ (j + 1) / ((j + 1).factorial : ℝ) * (1 - chiSf j t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hadr : (0 : ℝ) < ad := by exact_mod_cast had
  have h := spfp_loop (an := an) hq had hxd hEU0 ht hx hEL hEU J 0 (q * an / ad) q q 0
    ?_ ?_ ?_ (by simp)
  · simpa [spPois] using h
  · have h1 : ((q * an / ad : ℕ) : ℝ) ≤ (q : ℝ) * an / ad := by
      have := (Nat.cast_div_le (α := ℝ) (m := q * an) (n := ad)); simpa using this
    have : (q : ℝ) * an / ad = q * (((an : ℝ) / ad) ^ (0 + 1) / (((0 + 1).factorial : ℕ) : ℝ)) := by
      simp; ring
    linarith
  · simp
  · simp [tailPoly]

end GwPaper.Sp

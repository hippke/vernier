-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScChiTail

/-!
# Sc package `ScFixPois`: soundness of the Poisson loop `scPois`

With `μ = an/ad`, `x = xn/xd = t/2`, `EL ≤ q e^x ≤ EU`:
`scPois q an ad xn xd EL EU J ≤ q Σ_{k<J} μ^k/k! (1 - chiSf (k+1) t)`.

Source: `ScDefs.lean` (`scPoisLoop`), pattern of `GwQ5/Sound.lean` (`loop`).

## Proof plan
Unfold `scPoisLoop q .. (J+1) k w xp T acc = scPoisLoop q .. J (k+1) (w*an/(ad*(k+1))) xp' (T+xp')
(acc + w*P/q)` by `rfl`. Invariant (induction on `J`, generalizing `k w xp T acc`):
`w ≤ q μ^k/k!`, `xp ≥ q x^{k+1}/(k+1)!`, `T ≥ q tailPoly (k+1) t`, `acc ≤ q Σ_{j<k} (...)` ⇒
result `≤ q Σ_{j<k+J} (...)`.
Step facts: (i) `P = (EL - T) q / EU ≤ q (1 - chiSf (k+1) t)`: if `EL ≤ T` then `P = 0` and use
`sc_one_sub_chiSf_nonneg`; else `((EL - T : ℕ) : ℝ) = EL - T ≤ q e^x - q tailPoly (k+1) t` and
`(EL - T) q / EU ≤ (q e^x - q tp) q/(q e^x) = q (1 - e^{-x} tp)` (`div_le_div_of_nonneg_left`, `EU ≥ q e^x`,
`GwQ1.chiSf` unfolds to `exp (-(t/2)) * tailPoly`); (ii) `w P / q ≤ (q μ^k/k!) (q(1-chiSf))/q`;
(iii) `w*an/(ad*(k+1))` and `xp*xn/(xd*(k+2)) + 1` keep the invariants (`Nat.cast_div_le`, `pow_succ`,
`Nat.factorial_succ`), `tailPoly (k+2) = tailPoly (k+1) + x^{k+2}/(k+2)!` (`GwQ1.tailPoly_succ`).
Start: `xp = q xn/xd + 1 ≥ q x`, `T = q + xp ≥ q (1 + x) = q tailPoly 1 t`.
-/

open Real Finset GwQ1

namespace GwPaper.Sg

/-- Step fact (i): the per-term probability bound. -/
private lemma scfp_P_le {q EL EU T : ℕ} {t : ℝ} {k : ℕ} (hq : 0 < q) (hEU0 : 0 < EU) (ht : 0 ≤ t)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU)
    (hT : (q : ℝ) * tailPoly (k + 1) t ≤ T) :
    (((EL - T) * q / EU : ℕ) : ℝ) ≤ q * (1 - chiSf (k + 1) t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hEUr : (0 : ℝ) < EU := by exact_mod_cast hEU0
  by_cases h : EL ≤ T
  · have : EL - T = 0 := Nat.sub_eq_zero_of_le h
    rw [this]
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero]
    exact mul_nonneg hqr.le (sc_one_sub_chiSf_nonneg (k + 1) ht)
  · rw [not_le] at h
    have hsub : (((EL - T : ℕ)) : ℝ) = (EL : ℝ) - T := Nat.cast_sub h.le
    have hex : 0 < Real.exp (t / 2) := Real.exp_pos _
    set E := Real.exp (t / 2) with hE
    set tp := tailPoly (k + 1) t with htp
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
    have h4 : ((q * E - q * tp) * q) / (q * E) = q * (1 - chiSf (k + 1) t) := by
      unfold chiSf
      rw [Real.exp_neg, ← hE, ← htp]
      field_simp
    linarith

private lemma scfp_loop {q an ad xn xd EL EU : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad)
    (hxd : 0 < xd) (hEU0 : 0 < EU) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) (J : ℕ) :
    ∀ (k w xp T acc : ℕ),
      (w : ℝ) ≤ q * (((an : ℝ) / ad) ^ k / (k.factorial : ℝ)) →
      (q : ℝ) * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤ xp →
      (q : ℝ) * tailPoly (k + 1) t ≤ T →
      (acc : ℝ) ≤ q * ∑ j ∈ range k, ((an : ℝ) / ad) ^ j / (j.factorial : ℝ) * (1 - chiSf (j + 1) t) →
      (scPoisLoop q an ad xn xd EL EU J k w xp T acc : ℝ) ≤
        q * ∑ j ∈ range (k + J), ((an : ℝ) / ad) ^ j / (j.factorial : ℝ) * (1 - chiSf (j + 1) t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hadr : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdr : (0 : ℝ) < xd := by exact_mod_cast hxd
  induction J with
  | zero =>
    intro k w xp T acc _ _ _ hacc
    simpa [scPoisLoop] using hacc
  | succ J ih =>
    intro k w xp T acc hw hxp hT hacc
    have hrw : scPoisLoop q an ad xn xd EL EU (J + 1) k w xp T acc =
        scPoisLoop q an ad xn xd EL EU J (k + 1) (w * an / (ad * (k + 1)))
          (xp * xn / (xd * (k + 2)) + 1) (T + (xp * xn / (xd * (k + 2)) + 1))
          (acc + w * ((EL - T) * q / EU) / q) := rfl
    rw [hrw]
    have hk : k + (J + 1) = k + 1 + J := by omega
    rw [hk]
    set μ : ℝ := (an : ℝ) / ad with hμ
    have hμ0 : 0 ≤ μ := by positivity
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfk1 : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hx0 : 0 ≤ t / 2 := by linarith
    have hP := scfp_P_le (k := k) hq hEU0 ht hEL hEU hT
    have hc := sc_one_sub_chiSf_nonneg (k + 1) ht
    -- accumulator
    have hacc' : ((acc + w * ((EL - T) * q / EU) / q : ℕ) : ℝ) ≤
        q * ∑ j ∈ range (k + 1), μ ^ j / (j.factorial : ℝ) * (1 - chiSf (j + 1) t) := by
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      have hPn : (0 : ℝ) ≤ (((EL - T) * q / EU : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((w * ((EL - T) * q / EU) / q : ℕ) : ℝ) ≤ (w : ℝ) * (((EL - T) * q / EU : ℕ) : ℝ) / q := by
        have := (Nat.cast_div_le (α := ℝ) (m := w * ((EL - T) * q / EU)) (n := q))
        simpa using this
      have h2 : (w : ℝ) * (((EL - T) * q / EU : ℕ) : ℝ) / q ≤
          (q * (μ ^ k / (k.factorial : ℝ))) * (q * (1 - chiSf (k + 1) t)) / q := by
        apply div_le_div_of_nonneg_right _ hqr.le
        exact mul_le_mul hw hP hPn (by positivity)
      have h3 : (q * (μ ^ k / (k.factorial : ℝ))) * (q * (1 - chiSf (k + 1) t)) / q =
          q * (μ ^ k / (k.factorial : ℝ) * (1 - chiSf (k + 1) t)) := by
        field_simp
      linarith
    -- w
    have hw' : ((w * an / (ad * (k + 1)) : ℕ) : ℝ) ≤
        q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have h1 : ((w * an / (ad * (k + 1)) : ℕ) : ℝ) ≤ (w : ℝ) * an / (ad * (k + 1)) := by
        have := (Nat.cast_div_le (α := ℝ) (m := w * an) (n := ad * (k + 1)))
        simpa using this
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : (w : ℝ) * an / (ad * (k + 1)) = (w : ℝ) * μ / (k + 1) := by
        rw [hμ]; field_simp
      have h3 : (w : ℝ) * μ / (k + 1) ≤ q * (μ ^ k / (k.factorial : ℝ)) * μ / (k + 1) := by
        apply div_le_div_of_nonneg_right _ hk1.le
        exact mul_le_mul_of_nonneg_right hw hμ0
      have h4 : q * (μ ^ k / (k.factorial : ℝ)) * μ / (k + 1) =
          q * (μ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      linarith
    -- xp
    have hxp' : (q : ℝ) * ((t / 2) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) ≤
        ((xp * xn / (xd * (k + 2)) + 1 : ℕ) : ℝ) := by
      have h1 : (xp : ℝ) * xn / (xd * (k + 2)) ≤ ((xp * xn / (xd * (k + 2)) : ℕ) : ℝ) + 1 := by
        have h := Nat.lt_mul_div_succ (xp * xn) (show 0 < xd * (k + 2) by positivity)
        have h' : ((xp * xn : ℕ) : ℝ) < ((xd * (k + 2) : ℕ) : ℝ) * ((xp * xn / (xd * (k + 2)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h
        have hpos : (0 : ℝ) < xd * (k + 2) := by positivity
        rw [div_le_iff₀ hpos]
        push_cast at h' ⊢
        nlinarith
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : (q : ℝ) * ((t / 2) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) ≤
          (xp : ℝ) * xn / (xd * (k + 2)) := by
        have e : (xp : ℝ) * xn / (xd * (k + 2)) = (xp : ℝ) * ((xn : ℝ) / xd) / (k + 2) := by
          field_simp
        rw [e, hx]
        have : (q : ℝ) * ((t / 2) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) =
            (q * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ))) * (t / 2) / (k + 2) := by
          rw [Nat.factorial_succ (k + 1)]; push_cast; field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hk2.le
        exact mul_le_mul_of_nonneg_right hxp hx0
      push_cast at h1 ⊢
      linarith
    have hT' : (q : ℝ) * tailPoly (k + 1 + 1) t ≤ ((T + (xp * xn / (xd * (k + 2)) + 1) : ℕ) : ℝ) := by
      rw [tailPoly_succ, mul_add]
      push_cast at hxp' ⊢
      have : (q : ℝ) * ((t / 2) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) =
          (q : ℝ) * ((t / 2) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) := rfl
      linarith
    exact ih (k + 1) _ _ _ _ hw' hxp' hT' hacc'

theorem sc_pois_le {q an ad xn xd EL EU J : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd)
    (hEU0 : 0 < EU) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) :
    (scPois q an ad xn xd EL EU J : ℝ) ≤
      q * ∑ k ∈ range J, ((an : ℝ) / ad) ^ k / (k.factorial : ℝ) * (1 - chiSf (k + 1) t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have h := scfp_loop (an := an) hq had hxd hEU0 ht hx hEL hEU J 0 q (q * xn / xd + 1) (q + (q * xn / xd + 1)) 0
    (by simp) ?_ ?_ (by simp)
  · simpa [scPois] using h
  · have h1 : (q : ℝ) * (t / 2) ≤ ((q * xn / xd + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_mul_div_succ (q * xn) hxd
      have h' : ((q * xn : ℕ) : ℝ) < (xd : ℝ) * ((q * xn / xd + 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [← hx]
      have : (q : ℝ) * ((xn : ℝ) / xd) = (q * xn : ℕ) / xd := by push_cast; ring
      rw [this, div_le_iff₀ hxd']
      linarith
    simpa using h1
  · have h1 : (q : ℝ) * (t / 2) ≤ ((q * xn / xd + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_mul_div_succ (q * xn) hxd
      have h' : ((q * xn : ℕ) : ℝ) < (xd : ℝ) * ((q * xn / xd + 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [← hx]
      have : (q : ℝ) * ((xn : ℝ) / xd) = (q * xn : ℕ) / xd := by push_cast; ring
      rw [this, div_le_iff₀ hxd']
      linarith
    have : tailPoly (0 + 1) t = 1 + t / 2 := by
      simp [tailPoly, Finset.sum_range_succ]
    rw [this]
    push_cast at h1 ⊢
    linarith

end GwPaper.Sg

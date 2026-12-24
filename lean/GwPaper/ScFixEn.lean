-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScChiTail
import GwPaper.ScVander

/-!
# Sc package `ScFixEn`: soundness of the energy loop `scEn`

With `μ = an/ad`, `x = xn/xd = t/2`, `0 < EL ≤ q e^x ≤ EU`:
`q Σ_{k<K} scCE k μ^{k+2} (1 - chiSf (k+2) t) ≤ (scEn ...).1` and `q scCE K μ^{K+2} ≤ (scEn ...).2`.

Source: `ScDefs.lean` (`scEnLoop`), the S2 certificate verifier step 4 (`ck` recursion).

## Proof plan
Unfold one step by `rfl`. Invariant (induction on `K`, generalizing `k c xl T acc`):
`c ≥ q scCE k μ^{k+2}`, `xl ≤ q x^{k+2}/(k+2)!`, `T ≤ q tailPoly (k+2) t`,
`acc ≥ q Σ_{j<k} (...)` ⇒ `(result).1 ≥ q Σ_{j<k+K}` and `(result).2 ≥ q scCE (k+K) μ^{k+K+2}`.
Step facts: (i) `T ≤ q tailPoly (k+2) t ≤ q e^x ≤ EU` (`sc_tailPoly_le_exp`), so
`((EU - T : ℕ) : ℝ) = EU - T ≥ q e^x - q tp ≥ 0` and `P = (EU - T) q / EL + 1 ≥ (EU - T) q/EL ≥
(q e^x - q tp) q/(q e^x) = q (1 - chiSf (k+2) t)` (`EL ≤ q e^x`, `Nat.lt_div_mul_add`-type for the `+1`);
(ii) `c P/q + 1 ≥ c P/q ≥ q scCE k μ^{k+2} (1 - chiSf (k+2) t)` (`sc_one_sub_chiSf_nonneg`);
(iii) `c' ≥ c (2k+6)(2k+5) μ/((k+3)(k+1)(k+5)) ≥ q scCE (k+1) μ^{k+3}` (`sc_cE_succ`);
(iv) `xl' ≤ q x^{k+3}/(k+3)!`, `T + xl' ≤ q tailPoly (k+3) t` (`GwQ1.tailPoly_succ`).
Start: `c = q an²/ad² + 1 ≥ q μ² = q scCE 0 μ²` (`sc_cE_zero`), `xl = q xn²/(2 xd²) ≤ q x²/2`,
`T = q + q xn/xd + xl ≤ q (1 + x + x²/2) = q tailPoly 2 t`.
-/

open Real Finset GwQ1

namespace GwPaper.Sg

private theorem scfe_div_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  nlinarith

private theorem scfe_step {q an ad xn xd EL EU : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad)
    (hxd : 0 < xd) (hEL0 : 0 < EL) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU)
    (K : ℕ) : ∀ (k c xl T acc : ℕ),
    (q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2)) ≤ c →
    (xl : ℝ) ≤ (q : ℝ) * ((t / 2) ^ (k + 2) / ((k + 2).factorial : ℝ)) →
    (T : ℝ) ≤ q * tailPoly (k + 2) t →
    (q : ℝ) * ∑ j ∈ range k, scCE j * ((an : ℝ) / ad) ^ (j + 2) * (1 - chiSf (j + 2) t) ≤ acc →
    (q : ℝ) * ∑ j ∈ range (k + K), scCE j * ((an : ℝ) / ad) ^ (j + 2) * (1 - chiSf (j + 2) t) ≤
        (scEnLoop q an ad xn xd EL EU K k c xl T acc).1 ∧
      (q : ℝ) * (scCE (k + K) * ((an : ℝ) / ad) ^ (k + K + 2)) ≤
        (scEnLoop q an ad xn xd EL EU K k c xl T acc).2 := by
  induction K with
  | zero =>
    intro k c xl T acc hc hxl hT hacc
    exact ⟨by simpa [scEnLoop] using hacc, by simpa [scEnLoop] using hc⟩
  | succ K ih =>
    intro k c xl T acc hc hxl hT hacc
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hadR : (0 : ℝ) < ad := by exact_mod_cast had
    have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hELR : (0 : ℝ) < EL := by exact_mod_cast hEL0
    have hmu : (0 : ℝ) ≤ (an : ℝ) / ad := by positivity
    have hex : 0 < Real.exp (t / 2) := Real.exp_pos _
    have hCk := sc_cE_pos k
    have htp := sc_tailPoly_le_exp (k + 2) ht
    have hnn := sc_one_sub_chiSf_nonneg (k + 2) ht
    -- step (i)
    have hTle : T ≤ EU := by
      have : (T : ℝ) ≤ EU := by nlinarith
      exact_mod_cast this
    have hsub : ((EU - T : ℕ) : ℝ) = (EU : ℝ) - T := by rw [Nat.cast_sub hTle]
    have hP : (q : ℝ) * (1 - chiSf (k + 2) t) ≤ (((EU - T) * q / EL + 1 : ℕ) : ℝ) := by
      have h1 := scfe_div_le ((EU - T) * q) EL hEL0
      push_cast at h1 ⊢
      rw [hsub] at h1
      have h2 : (q : ℝ) * (1 - chiSf (k + 2) t) ≤ ((EU : ℝ) - T) * q / EL := by
        have hch : chiSf (k + 2) t = Real.exp (-(t / 2)) * tailPoly (k + 2) t := rfl
        have hee : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
          rw [← Real.exp_add]; simp
        rw [le_div_iff₀ hELR]
        have hnum : 0 ≤ (q : ℝ) * Real.exp (t / 2) - q * tailPoly (k + 2) t := by nlinarith
        have : (q : ℝ) * (1 - chiSf (k + 2) t) * (q * Real.exp (t / 2)) =
            ((q : ℝ) * Real.exp (t / 2) - q * tailPoly (k + 2) t) * q := by
          rw [hch]
          have : (q : ℝ) * (1 - Real.exp (-(t / 2)) * tailPoly (k + 2) t) * (q * Real.exp (t / 2)) =
              q * q * (Real.exp (t / 2) - (Real.exp (-(t / 2)) * Real.exp (t / 2)) * tailPoly (k + 2) t) := by ring
          rw [this, hee]; ring
        have hq0 : (0 : ℝ) ≤ q := hqR.le
        have hle : (q : ℝ) * (1 - chiSf (k + 2) t) * EL ≤
            (q : ℝ) * (1 - chiSf (k + 2) t) * (q * Real.exp (t / 2)) :=
          mul_le_mul_of_nonneg_left hEL (mul_nonneg hq0 hnn)
        rw [this] at hle
        have : ((q : ℝ) * Real.exp (t / 2) - q * tailPoly (k + 2) t) * q ≤ ((EU : ℝ) - T) * q :=
          mul_le_mul_of_nonneg_right (by linarith) hq0
        linarith
      linarith
    -- step (ii)
    have hcP : (q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2) * (1 - chiSf (k + 2) t)) ≤
        (((c * ((EU - T) * q / EL + 1) / q : ℕ) : ℝ)) + 1 := by
      have h1 := scfe_div_le (c * ((EU - T) * q / EL + 1)) q hq
      rw [Nat.cast_mul] at h1
      have hA : (0 : ℝ) ≤ scCE k * ((an : ℝ) / ad) ^ (k + 2) := by positivity
      have h2 : (q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2) * (1 - chiSf (k + 2) t)) ≤
          (c : ℝ) * (((EU - T) * q / EL + 1 : ℕ) : ℝ) / q := by
        rw [le_div_iff₀ hqR]
        have : (q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2) * (1 - chiSf (k + 2) t)) * q =
            ((q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2))) * ((q : ℝ) * (1 - chiSf (k + 2) t)) := by ring
        rw [this]
        have hP' : (q : ℝ) * (1 - chiSf (k + 2) t) ≤ (((EU - T) * q / EL + 1 : ℕ) : ℝ) := hP
        exact mul_le_mul hc hP' (mul_nonneg hqR.le hnn) (Nat.cast_nonneg _)
      linarith
    -- step (iii)
    have hc' : (q : ℝ) * (scCE (k + 1) * ((an : ℝ) / ad) ^ (k + 1 + 2)) ≤
        ((c * ((2 * k + 6) * (2 * k + 5) * an) / ((k + 3) * (k + 1) * (k + 5) * ad) + 1 : ℕ) : ℝ) := by
      have h1 := scfe_div_le (c * ((2 * k + 6) * (2 * k + 5) * an)) ((k + 3) * (k + 1) * (k + 5) * ad)
        (by positivity)
      push_cast at h1 ⊢
      have h2 : (q : ℝ) * (scCE (k + 1) * ((an : ℝ) / ad) ^ (k + 1 + 2)) ≤
          (c : ℝ) * ((2 * k + 6) * (2 * k + 5) * an) / ((k + 3) * (k + 1) * (k + 5) * ad) := by
        rw [sc_cE_succ k]
        have hD : (0 : ℝ) < ((k : ℝ) + 3) * (k + 1) * (k + 5) * ad := by positivity
        have e : (q : ℝ) * (scCE k * (((2 * k + 6 : ℕ) : ℝ) * ((2 * k + 5 : ℕ) : ℝ)) /
            (((k + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + 5 : ℕ) : ℝ)) * ((an : ℝ) / ad) ^ (k + 1 + 2)) =
            ((q : ℝ) * (scCE k * ((an : ℝ) / ad) ^ (k + 2))) *
              (((2 * k + 6) * (2 * k + 5) * an) / (((k : ℝ) + 3) * (k + 1) * (k + 5) * ad)) := by
          have hp : ((an : ℝ) / ad) ^ (k + 1 + 2) = ((an : ℝ) / ad) ^ (k + 2) * ((an : ℝ) / ad) := pow_succ _ _
          rw [hp]
          push_cast
          field_simp
        rw [e, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hD.le
      linarith
    -- step (iv)
    have hxl' : (((xl * xn / (xd * (k + 3)) : ℕ) : ℝ)) ≤
        (q : ℝ) * ((t / 2) ^ (k + 1 + 2) / ((k + 1 + 2).factorial : ℝ)) := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := xl * xn) (n := xd * (k + 3))
      refine h1.trans ?_
      have e : (q : ℝ) * ((t / 2) ^ (k + 1 + 2) / ((k + 1 + 2).factorial : ℝ)) =
          ((q : ℝ) * ((t / 2) ^ (k + 2) / ((k + 2).factorial : ℝ))) * ((xn : ℝ) / xd) / ((k : ℝ) + 3) := by
        rw [hx]
        have : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial := by
          rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ]
        have hp : (t / 2) ^ (k + 1 + 2) = (t / 2) ^ (k + 2) * (t / 2) := pow_succ _ _
        rw [this, hp]
        push_cast
        field_simp
      rw [e]
      have hxn : (0 : ℝ) ≤ (xn : ℝ) / xd := by positivity
      calc (((xl * xn : ℕ) : ℝ)) / ((xd * (k + 3) : ℕ) : ℝ)
          = (xl : ℝ) * ((xn : ℝ) / xd) / ((k : ℝ) + 3) := by push_cast; field_simp
        _ ≤ _ := by gcongr
    have hT' : ((T + xl * xn / (xd * (k + 3)) : ℕ) : ℝ) ≤ (q : ℝ) * tailPoly (k + 1 + 2) t := by
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, tailPoly_succ]
      push_cast
      have : (k + 2 + 1).factorial = (k + 2 + 1).factorial := rfl
      have h4 : (((xl * xn / (xd * (k + 3)) : ℕ) : ℝ)) ≤
          (q : ℝ) * ((t / 2) ^ (k + 2 + 1) / ((k + 2 + 1).factorial : ℝ)) := hxl'
      nlinarith
    have hacc' : (q : ℝ) * ∑ j ∈ range (k + 1), scCE j * ((an : ℝ) / ad) ^ (j + 2) * (1 - chiSf (j + 2) t) ≤
        ((acc + c * ((EU - T) * q / EL + 1) / q + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
    have key := ih (k + 1) _ _ _ _ hc' hxl' hT' hacc'
    have e : scEnLoop q an ad xn xd EL EU (K + 1) k c xl T acc =
        scEnLoop q an ad xn xd EL EU K (k + 1)
          (c * ((2 * k + 6) * (2 * k + 5) * an) / ((k + 3) * (k + 1) * (k + 5) * ad) + 1)
          (xl * xn / (xd * (k + 3))) (T + xl * xn / (xd * (k + 3)))
          (acc + c * ((EU - T) * q / EL + 1) / q + 1) := rfl
    rw [e, show k + (K + 1) = k + 1 + K by ring]
    exact key

theorem sc_en_sound {q an ad xn xd EL EU K : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd)
    (hEL0 : 0 < EL) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) :
    (q : ℝ) * ∑ k ∈ range K, scCE k * ((an : ℝ) / ad) ^ (k + 2) * (1 - chiSf (k + 2) t) ≤
        (scEn q an ad xn xd EL EU K).1 ∧
      (q : ℝ) * (scCE K * ((an : ℝ) / ad) ^ (K + 2)) ≤ (scEn q an ad xn xd EL EU K).2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hxn : (0 : ℝ) ≤ (xn : ℝ) / xd := by positivity
  have key := scfe_step (an := an) (xn := xn) (EU := EU) hq had hxd hEL0 ht hx hEL hEU K 0
    (q * (an * an) / (ad * ad) + 1) (q * (xn * xn) / (2 * (xd * xd)))
    (q + q * xn / xd + q * (xn * xn) / (2 * (xd * xd))) 0 ?_ ?_ ?_ (by simp)
  · simpa [scEn, sc_cE_zero] using key
  · rw [sc_cE_zero]
    have h1 := scfe_div_le (q * (an * an)) (ad * ad) (by positivity)
    push_cast at h1 ⊢
    have : (q : ℝ) * (1 * ((an : ℝ) / ad) ^ (0 + 2)) = q * (an * an) / (ad * ad) := by
      have hne : (ad : ℝ) ≠ 0 := hadR.ne'
      rw [one_mul, div_pow]; field_simp; ring
    linarith
  · have h1 := Nat.cast_div_le (α := ℝ) (m := q * (xn * xn)) (n := 2 * (xd * xd))
    refine h1.trans (le_of_eq ?_)
    rw [← hx]; push_cast; field_simp; simp [Nat.factorial]
  · have h1 := Nat.cast_div_le (α := ℝ) (m := q * xn) (n := xd)
    have h2 := Nat.cast_div_le (α := ℝ) (m := q * (xn * xn)) (n := 2 * (xd * xd))
    unfold tailPoly
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast at h1 h2 ⊢
    have e1 : (q : ℝ) * xn / xd = q * ((xn : ℝ) / xd) := by ring
    have e2 : (q : ℝ) * (xn * xn) / (2 * (xd * xd)) = q * (((xn : ℝ) / xd) ^ 2 / 2) := by
      field_simp
    rw [← hx]
    rw [e1] at h1
    rw [e2] at h2
    norm_num
    nlinarith

end GwPaper.Sg

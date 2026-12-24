-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScFixEn

/-!
# SpFixUp

Soundness of the generic upper loop `spUpLoop` (state invariant, induction on the fuel).
Plan: generalisation of `ScFixEn.sc_en_sound`: invariants `q coef k ≤ c`, `xl ≤ q x^{k+o}/(k+o)!`,
`T ≤ q Σ_{i≤k+o} x^i/i!`, `q Σ_{i<k} coef i (1 - chiSf (i+o) t) ≤ acc`; one step uses
`coef (k+1) = coef k · rn k · μ / rd k`, `P = (EU - T) q/EL + 1 ≥ q (1 - chiSf (k+o) t)` and
`Nat.lt_div_mul_add`-type floor facts.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem spfu_div_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  nlinarith

private theorem spfu_coef_nn {an ad : ℕ} {rn rd : ℕ → ℕ} {coef : ℕ → ℝ} (hcoef0 : 0 ≤ coef 0)
    (hrec : ∀ k, coef (k + 1) = coef k * (rn k : ℝ) * ((an : ℝ) / ad) / (rd k : ℝ)) :
    ∀ k, 0 ≤ coef k := by
  intro k
  induction k with
  | zero => exact hcoef0
  | succ k ih => rw [hrec k]; positivity

private theorem spfu_step {q an ad xn xd EL EU o : ℕ} {rn rd : ℕ → ℕ} {t : ℝ} {coef : ℕ → ℝ}
    (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd) (hrd : ∀ k, 0 < rd k) (hEL0 : 0 < EL) (ht : 0 ≤ t)
    (hx : (xn : ℝ) / xd = t / 2) (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU)
    (hcn : ∀ k, 0 ≤ coef k)
    (hrec : ∀ k, coef (k + 1) = coef k * (rn k : ℝ) * ((an : ℝ) / ad) / (rd k : ℝ))
    (K : ℕ) : ∀ (k c xl T acc : ℕ),
    (q : ℝ) * coef k ≤ c →
    (xl : ℝ) ≤ q * (((xn : ℝ) / xd) ^ (k + o) / ((k + o).factorial : ℝ)) →
    (T : ℝ) ≤ q * ∑ i ∈ range (k + o + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ) →
    (q : ℝ) * ∑ i ∈ range k, coef i * (1 - chiSf (i + o) t) ≤ acc →
    (q : ℝ) * ∑ i ∈ range (k + K), coef i * (1 - chiSf (i + o) t) ≤
        (spUpLoop q an ad xn xd EL EU o rn rd K k c xl T acc).1 ∧
      (q : ℝ) * coef (k + K) ≤ (spUpLoop q an ad xn xd EL EU o rn rd K k c xl T acc).2 := by
  induction K with
  | zero =>
    intro k c xl T acc hc hxl hT hacc
    exact ⟨by simpa [spUpLoop] using hacc, by simpa [spUpLoop] using hc⟩
  | succ K ih =>
    intro k c xl T acc hc hxl hT hacc
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hadR : (0 : ℝ) < ad := by exact_mod_cast had
    have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hELR : (0 : ℝ) < EL := by exact_mod_cast hEL0
    have hrdR : (0 : ℝ) < rd k := by exact_mod_cast hrd k
    have hmu : (0 : ℝ) ≤ (an : ℝ) / ad := by positivity
    have hex : 0 < Real.exp (t / 2) := Real.exp_pos _
    have hCk := hcn k
    have hTP : tailPoly (k + o) t = ∑ i ∈ range (k + o + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ) := by
      unfold tailPoly; rw [hx]
    have htp := sc_tailPoly_le_exp (k + o) ht
    have hnn := sc_one_sub_chiSf_nonneg (k + o) ht
    rw [← hTP] at hT
    have hTle : T ≤ EU := by
      have : (T : ℝ) ≤ EU := by nlinarith
      exact_mod_cast this
    have hsub : ((EU - T : ℕ) : ℝ) = (EU : ℝ) - T := by rw [Nat.cast_sub hTle]
    have hP : (q : ℝ) * (1 - chiSf (k + o) t) ≤ (((EU - T) * q / EL + 1 : ℕ) : ℝ) := by
      have h1 := spfu_div_le ((EU - T) * q) EL hEL0
      push_cast at h1 ⊢
      rw [hsub] at h1
      have h2 : (q : ℝ) * (1 - chiSf (k + o) t) ≤ ((EU : ℝ) - T) * q / EL := by
        have hch : chiSf (k + o) t = Real.exp (-(t / 2)) * tailPoly (k + o) t := rfl
        have hee : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
          rw [← Real.exp_add]; simp
        rw [le_div_iff₀ hELR]
        have : (q : ℝ) * (1 - chiSf (k + o) t) * (q * Real.exp (t / 2)) =
            ((q : ℝ) * Real.exp (t / 2) - q * tailPoly (k + o) t) * q := by
          rw [hch]
          have : (q : ℝ) * (1 - Real.exp (-(t / 2)) * tailPoly (k + o) t) * (q * Real.exp (t / 2)) =
              q * q * (Real.exp (t / 2) - (Real.exp (-(t / 2)) * Real.exp (t / 2)) * tailPoly (k + o) t) := by ring
          rw [this, hee]; ring
        have hq0 : (0 : ℝ) ≤ q := hqR.le
        have hle : (q : ℝ) * (1 - chiSf (k + o) t) * EL ≤
            (q : ℝ) * (1 - chiSf (k + o) t) * (q * Real.exp (t / 2)) :=
          mul_le_mul_of_nonneg_left hEL (mul_nonneg hq0 hnn)
        rw [this] at hle
        have : ((q : ℝ) * Real.exp (t / 2) - q * tailPoly (k + o) t) * q ≤ ((EU : ℝ) - T) * q :=
          mul_le_mul_of_nonneg_right (by linarith) hq0
        linarith
      linarith
    have hcP : (q : ℝ) * (coef k * (1 - chiSf (k + o) t)) ≤
        (((c * ((EU - T) * q / EL + 1) / q : ℕ) : ℝ)) + 1 := by
      have h1 := spfu_div_le (c * ((EU - T) * q / EL + 1)) q hq
      rw [Nat.cast_mul] at h1
      have h2 : (q : ℝ) * (coef k * (1 - chiSf (k + o) t)) ≤
          (c : ℝ) * (((EU - T) * q / EL + 1 : ℕ) : ℝ) / q := by
        rw [le_div_iff₀ hqR]
        have : (q : ℝ) * (coef k * (1 - chiSf (k + o) t)) * q =
            ((q : ℝ) * coef k) * ((q : ℝ) * (1 - chiSf (k + o) t)) := by ring
        rw [this]
        have hP' : (q : ℝ) * (1 - chiSf (k + o) t) ≤ (((EU - T) * q / EL + 1 : ℕ) : ℝ) := hP
        exact mul_le_mul hc hP' (mul_nonneg hqR.le hnn) (Nat.cast_nonneg _)
      linarith
    have hc' : (q : ℝ) * coef (k + 1) ≤ ((c * (rn k * an) / (rd k * ad) + 1 : ℕ) : ℝ) := by
      have h1 := spfu_div_le (c * (rn k * an)) (rd k * ad) (by have := hrd k; positivity)
      push_cast at h1 ⊢
      have h2 : (q : ℝ) * coef (k + 1) ≤ (c : ℝ) * ((rn k : ℝ) * an) / ((rd k : ℝ) * ad) := by
        rw [hrec k]
        have e : (q : ℝ) * (coef k * (rn k : ℝ) * ((an : ℝ) / ad) / (rd k : ℝ)) =
            ((q : ℝ) * coef k) * (((rn k : ℝ) * an) / ((rd k : ℝ) * ad)) := by
          field_simp
        rw [e, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
      linarith
    have hxl' : (((xl * xn / (xd * (k + o + 1)) : ℕ) : ℝ)) ≤
        (q : ℝ) * (((xn : ℝ) / xd) ^ (k + 1 + o) / ((k + 1 + o).factorial : ℝ)) := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := xl * xn) (n := xd * (k + o + 1))
      refine h1.trans ?_
      have e : (q : ℝ) * (((xn : ℝ) / xd) ^ (k + 1 + o) / ((k + 1 + o).factorial : ℝ)) =
          ((q : ℝ) * (((xn : ℝ) / xd) ^ (k + o) / ((k + o).factorial : ℝ))) * ((xn : ℝ) / xd) / ((k : ℝ) + o + 1) := by
        have : (k + 1 + o).factorial = (k + o + 1) * (k + o).factorial := by
          rw [show k + 1 + o = (k + o) + 1 by ring, Nat.factorial_succ]
        have hp : ((xn : ℝ) / xd) ^ (k + 1 + o) = ((xn : ℝ) / xd) ^ (k + o) * ((xn : ℝ) / xd) := by
          rw [show k + 1 + o = (k + o) + 1 by ring]; exact pow_succ _ _
        rw [this, hp]
        push_cast
        field_simp
      rw [e]
      have hxn : (0 : ℝ) ≤ (xn : ℝ) / xd := by positivity
      calc (((xl * xn : ℕ) : ℝ)) / ((xd * (k + o + 1) : ℕ) : ℝ)
          = (xl : ℝ) * ((xn : ℝ) / xd) / ((k : ℝ) + o + 1) := by push_cast; field_simp
        _ ≤ _ := by gcongr
    have hT' : ((T + xl * xn / (xd * (k + o + 1)) : ℕ) : ℝ) ≤
        (q : ℝ) * ∑ i ∈ range (k + 1 + o + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ) := by
      rw [show k + 1 + o + 1 = (k + o + 1) + 1 by ring, Finset.sum_range_succ]
      push_cast
      have h4 : (((xl * xn / (xd * (k + o + 1)) : ℕ) : ℝ)) ≤
          (q : ℝ) * (((xn : ℝ) / xd) ^ (k + o + 1) / ((k + o + 1).factorial : ℝ)) := by
        have := hxl'
        rwa [show k + 1 + o = k + o + 1 by ring] at this
      push_cast at h4
      nlinarith
    have hxl'' : (((xl * xn / (xd * (k + o + 1)) : ℕ) : ℝ)) ≤
        (q : ℝ) * (((xn : ℝ) / xd) ^ (k + 1 + o) / ((k + 1 + o).factorial : ℝ)) := hxl'
    have hacc' : (q : ℝ) * ∑ i ∈ range (k + 1), coef i * (1 - chiSf (i + o) t) ≤
        ((acc + c * ((EU - T) * q / EL + 1) / q + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
    have key := ih (k + 1) (c * (rn k * an) / (rd k * ad) + 1) (xl * xn / (xd * (k + o + 1)))
      (T + xl * xn / (xd * (k + o + 1))) (acc + c * ((EU - T) * q / EL + 1) / q + 1) hc' hxl' hT' hacc'
    have e : spUpLoop q an ad xn xd EL EU o rn rd (K + 1) k c xl T acc =
        spUpLoop q an ad xn xd EL EU o rn rd K (k + 1)
          (c * (rn k * an) / (rd k * ad) + 1)
          (xl * xn / (xd * (k + o + 1))) (T + xl * xn / (xd * (k + o + 1)))
          (acc + c * ((EU - T) * q / EL + 1) / q + 1) := rfl
    rw [e, show k + (K + 1) = k + 1 + K by ring]
    exact key

theorem sp_upLoop_sound {q an ad xn xd EL EU o : ℕ} {rn rd : ℕ → ℕ} {t : ℝ} {coef : ℕ → ℝ}
    (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd) (hrd : ∀ k, 0 < rd k) (hEL0 : 0 < EL) (ht : 0 ≤ t)
    (hx : (xn : ℝ) / xd = t / 2) (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU)
    (hcoef0 : 0 ≤ coef 0)
    (hrec : ∀ k, coef (k + 1) = coef k * (rn k : ℝ) * ((an : ℝ) / ad) / (rd k : ℝ))
    (K k0 c xl T acc : ℕ)
    (hc : (q : ℝ) * coef k0 ≤ c)
    (hxl : (xl : ℝ) ≤ q * (((xn : ℝ) / xd) ^ (k0 + o) / ((k0 + o).factorial : ℝ)))
    (hT : (T : ℝ) ≤ q * ∑ i ∈ range (k0 + o + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ))
    (hacc : (q : ℝ) * ∑ i ∈ range k0, coef i * (1 - chiSf (i + o) t) ≤ acc) :
    (q : ℝ) * ∑ i ∈ range (k0 + K), coef i * (1 - chiSf (i + o) t) ≤
        (spUpLoop q an ad xn xd EL EU o rn rd K k0 c xl T acc).1 ∧
      (q : ℝ) * coef (k0 + K) ≤ (spUpLoop q an ad xn xd EL EU o rn rd K k0 c xl T acc).2 := by
  exact spfu_step hq had hxd hrd hEL0 ht hx hEL hEU (spfu_coef_nn hcoef0 hrec) hrec K k0 c xl T acc hc hxl hT hacc

end GwPaper.Sp

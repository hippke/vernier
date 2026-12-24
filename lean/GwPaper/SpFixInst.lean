-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScFixSer
import GwPaper.SpFixUp
import GwPaper.SpVander2

/-!
# SpFixInst

The two instances of `spUpLoop` and the tail tests.
Plan: `sp_upLoop_sound` with `coef k = spCE2 k μ^{k+2}` (`o = 1`, `sp_CE2_succ`) resp. `coef j = spA (j+1) μ^{j+1}`
(`o = 0`, `sp_A_succ`); start values by `Nat.lt_div_mul_add`/`Nat.cast_div_le`. Tail tests: cast the `Nat.ble`
(as `ScFixSer.sc_tailOk_sound`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem spfi_div_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  nlinarith

private theorem spfi_fact_succ (n : ℕ) : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private theorem spfi_E_rec (k : ℕ) (μ : ℝ) :
    spCE2 (k + 1) * μ ^ (k + 1 + 2) = spCE2 k * μ ^ (k + 2) * (spRnE k : ℝ) * μ / (spRdE k : ℝ) := by
  have hF : ((2 * (k + 1) + 2).factorial : ℝ) = (2 * (k : ℝ) + 4) * (2 * k + 3) * ((2 * k + 2).factorial : ℝ) := by
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have h2 : ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [spfi_fact_succ, spfi_fact_succ]; push_cast; ring
  have h3 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := spfi_fact_succ k
  have h4 : ((k + 1 + 2).factorial : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, spfi_fact_succ, spfi_fact_succ, spfi_fact_succ]; push_cast; ring
  have h5 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [show k + 2 = (k + 1) + 1 by ring, spfi_fact_succ, spfi_fact_succ]; push_cast; ring
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkf : (0 : ℝ) < (2 * k + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  unfold spCE2 spRnE spRdE
  simp only [hF, h2, h3, h4, h5]
  push_cast
  field_simp
  ring

private theorem spfi_A_rec (j : ℕ) :
    spA (j + 1 + 1) = spA (j + 1) * (2 * (2 * (j : ℝ) + 3)) / (((j : ℝ) + 2) * ((j : ℝ) + 2)) := by
  have hF : ((2 * (j + 1 + 1)).factorial : ℝ) = (2 * (j : ℝ) + 4) * (2 * j + 3) * ((2 * j + 2).factorial : ℝ) := by
    rw [show 2 * (j + 1 + 1) = (2 * j + 2) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have h2 : (((j + 1 + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) * ((j.factorial : ℕ) : ℝ) := by
    rw [spfi_fact_succ, spfi_fact_succ]; push_cast; ring
  have h3 : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * ((j.factorial : ℕ) : ℝ) := spfi_fact_succ j
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  unfold spA
  simp only [hF, h2, h3]
  push_cast
  field_simp
  ring

theorem sp_en_sound {q an ad xn xd EL EU K : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd)
    (hEL0 : 0 < EL) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) :
    (q : ℝ) * ∑ k ∈ range K, spCE2 k * ((an : ℝ) / ad) ^ (k + 2) * (1 - chiSf (k + 1) t) ≤
        (spEn q an ad xn xd EL EU K).1 ∧
      (q : ℝ) * (spCE2 K * ((an : ℝ) / ad) ^ (K + 2)) ≤ (spEn q an ad xn xd EL EU K).2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hcoef0 : (0 : ℝ) ≤ spCE2 0 * ((an : ℝ) / ad) ^ (0 + 2) := by
    unfold spCE2; positivity
  have hrec : ∀ k, spCE2 (k + 1) * ((an : ℝ) / ad) ^ (k + 1 + 2) =
      spCE2 k * ((an : ℝ) / ad) ^ (k + 2) * (spRnE k : ℝ) * ((an : ℝ) / ad) / (spRdE k : ℝ) :=
    fun k => spfi_E_rec k _
  have hc : (q : ℝ) * (spCE2 0 * ((an : ℝ) / ad) ^ (0 + 2)) ≤
      ((2 * q * (an * an) / (ad * ad) + 1 : ℕ) : ℝ) := by
    have hd := spfi_div_le (2 * q * (an * an)) (ad * ad) (by positivity)
    have h2 : spCE2 0 = 2 := by unfold spCE2; norm_num [Nat.factorial]
    rw [h2]
    push_cast at hd ⊢
    have hadne : (ad : ℝ) ≠ 0 := ne_of_gt hadR
    have e : (q : ℝ) * (2 * ((an : ℝ) / ad) ^ (0 + 2)) = 2 * q * (an * an) / (ad * ad) := by
      ring
    linarith
  have hxl : (((q * xn / xd : ℕ)) : ℝ) ≤ q * ((((xn : ℝ) / xd) ^ (0 + 1)) / (((0 + 1).factorial : ℕ) : ℝ)) := by
    have h := Nat.cast_div_le (α := ℝ) (m := q * xn) (n := xd)
    refine h.trans ?_
    have e : ((q : ℝ) * xn) / xd = q * ((xn : ℝ) / xd) := by ring
    push_cast
    rw [e]
    simp
  have hT : ((q + q * xn / xd : ℕ) : ℝ) ≤
      q * ∑ i ∈ range (0 + 1 + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ) := by
    have hxl' := hxl
    simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one] at hxl' ⊢
    push_cast at hxl' ⊢
    nlinarith
  have hacc : (q : ℝ) * ∑ i ∈ range 0, spCE2 i * ((an : ℝ) / ad) ^ (i + 2) * (1 - chiSf (i + 1) t) ≤ (0 : ℕ) := by
    simp
  have key := sp_upLoop_sound (coef := fun k => spCE2 k * ((an : ℝ) / ad) ^ (k + 2))
    (o := 1) (rn := spRnE) (rd := spRdE) (t := t) (an := an) (ad := ad) (xn := xn) (xd := xd)
    (EL := EL) (EU := EU) (q := q) hq had hxd (fun k => by unfold spRdE; positivity) hEL0 ht hx hEL hEU
    hcoef0 hrec K 0 _ (q * xn / xd) (q + q * xn / xd) 0 hc (by simpa using hxl) (by simpa using hT) hacc
  unfold spEn
  exact ⟨by simpa using key.1, by simpa using key.2⟩

theorem sp_sq_sound {q an ad xn xd EL EU K : ℕ} {t : ℝ} (hq : 0 < q) (had : 0 < ad) (hxd : 0 < xd)
    (hEL0 : 0 < EL) (ht : 0 ≤ t) (hx : (xn : ℝ) / xd = t / 2)
    (hEL : (EL : ℝ) ≤ q * Real.exp (t / 2)) (hEU : (q : ℝ) * Real.exp (t / 2) ≤ EU) :
    (q : ℝ) * ∑ j ∈ range K, spA (j + 1) * ((an : ℝ) / ad) ^ (j + 1) * (1 - chiSf j t) ≤
        (spSq q an ad xn xd EL EU K).1 ∧
      (q : ℝ) * (spA (K + 1) * ((an : ℝ) / ad) ^ (K + 1)) ≤ (spSq q an ad xn xd EL EU K).2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hcoef0 : (0 : ℝ) ≤ spA (0 + 1) * ((an : ℝ) / ad) ^ (0 + 1) := by
    unfold spA; positivity
  have hrec : ∀ k, spA (k + 1 + 1) * ((an : ℝ) / ad) ^ (k + 1 + 1) =
      spA (k + 1) * ((an : ℝ) / ad) ^ (k + 1) * (spRnQ k : ℝ) * ((an : ℝ) / ad) / (spRdQ k : ℝ) := by
    intro k
    have hadne : (ad : ℝ) ≠ 0 := ne_of_gt hadR
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    rw [spfi_A_rec k]
    unfold spRnQ spRdQ
    push_cast
    ring
  have hc : (q : ℝ) * (spA (0 + 1) * ((an : ℝ) / ad) ^ (0 + 1)) ≤
      ((2 * q * an / ad + 1 : ℕ) : ℝ) := by
    have hd := spfi_div_le (2 * q * an) ad had
    have h2 : spA (0 + 1) = 2 := by unfold spA; norm_num [Nat.factorial]
    rw [h2]
    push_cast at hd ⊢
    have hadne : (ad : ℝ) ≠ 0 := ne_of_gt hadR
    have e : (q : ℝ) * (2 * ((an : ℝ) / ad) ^ (0 + 1)) = 2 * q * an / ad := by
      ring
    linarith
  have hxl : ((q : ℕ) : ℝ) ≤ q * ((((xn : ℝ) / xd) ^ (0 + 0)) / (((0 + 0).factorial : ℕ) : ℝ)) := by
    simp
  have hT : ((q : ℕ) : ℝ) ≤
      q * ∑ i ∈ range (0 + 0 + 1), ((xn : ℝ) / xd) ^ i / (i.factorial : ℝ) := by
    simp
  have hacc : (q : ℝ) * ∑ i ∈ range 0, spA (i + 1) * ((an : ℝ) / ad) ^ (i + 1) * (1 - chiSf i t) ≤ (0 : ℕ) := by
    simp
  have key := sp_upLoop_sound (coef := fun k => spA (k + 1) * ((an : ℝ) / ad) ^ (k + 1))
    (o := 0) (rn := spRnQ) (rd := spRdQ) (t := t) (an := an) (ad := ad) (xn := xn) (xd := xd)
    (EL := EL) (EU := EU) (q := q) hq had hxd (fun k => by unfold spRdQ; positivity) hEL0 ht hx hEL hEU
    hcoef0 hrec K 0 _ q q 0 hc (by simpa using hxl) (by simpa using hT) hacc
  unfold spSq
  exact ⟨by simpa using key.1, by simpa using key.2⟩

theorem sp_tailOkE_sound {an ad xn xd K : ℕ} (had : 0 < ad) (hxd : 0 < xd)
    (h : spTailOk 1 spRnE spRdE an ad xn xd K = true) : spEnRatio K ((an : ℝ) / ad) ((xn : ℝ) / xd) ≤ 1 / 2 := by
  have h' : 2 * ((2 * K + 4) * (2 * K + 3) * an * xn) ≤ (K + 2) * (K + 1) * (K + 3) * (K + 3) * (ad * xd) := by
    unfold spTailOk at h
    simpa [spRnE, spRdE] using h
  have h3 : (2 : ℝ) * ((2 * K + 4) * (2 * K + 3) * an * xn) ≤
      (K + 2) * (K + 1) * (K + 3) * (K + 3) * (ad * xd) := by
    exact_mod_cast h'
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hden : (0 : ℝ) < (K + 2) * (K + 1) * (K + 3) * (K + 3) := by positivity
  unfold spEnRatio
  rw [div_le_iff₀ hden]
  have e : (2 * (K : ℝ) + 4) * (2 * K + 3) * ((an : ℝ) / ad) * ((xn : ℝ) / xd) =
      (2 * K + 4) * (2 * K + 3) * an * xn / (ad * xd) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [h3]

theorem sp_tailOkQ_sound {an ad xn xd K : ℕ} (had : 0 < ad) (hxd : 0 < xd)
    (h : spTailOk 0 spRnQ spRdQ an ad xn xd K = true) : spSqRatio K ((an : ℝ) / ad) ((xn : ℝ) / xd) ≤ 1 / 2 := by
  have h' : 2 * (2 * (2 * K + 3) * an * xn) ≤ (K + 2) * (K + 2) * (K + 2) * (ad * xd) := by
    unfold spTailOk at h
    simpa [spRnQ, spRdQ] using h
  have h3 : (2 : ℝ) * (2 * (2 * K + 3) * an * xn) ≤ (K + 2) * (K + 2) * (K + 2) * (ad * xd) := by
    exact_mod_cast h'
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hden : (0 : ℝ) < (K + 2) * (K + 2) * (K + 2) := by positivity
  unfold spSqRatio
  rw [div_le_iff₀ hden]
  have e : 2 * (2 * (K : ℝ) + 3) * ((an : ℝ) / ad) * ((xn : ℝ) / xd) =
      2 * (2 * K + 3) * an * xn / (ad * xd) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [h3]

end GwPaper.Sp

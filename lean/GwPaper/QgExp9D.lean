-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgExp9L

/-!
# The `Õ(D^9)` gate count for growing spans (package `QgExp9D`)

Statement. For all positive constants `a, c, ch, cb, cr, cn` there is `K` such that for every depth `D ≥ 1` and every
choice of parameters as in `growGates_le_L` with `L ≤ a D² log(2+D)` (the quantum-search notes, sect. 4: `L = C D² log(2 + D)`),
`p ≤ c log(2+D)`, `d ≤ c log(2+D)`:
`growGates n H Bs Rr m d p ≤ K · D^9 · log(2 + D)^8`.

Source: paper Appendix C ("Õ(D^9) for growing spans"); the quantum-search notes, sect. 4.

Proof plan.
1. `growGates_le_L`, then `L⁴ √L = √(L⁹) ≤ (a D² ℓ)^{9/2} ≤ a^{9/2} D^9 ℓ^5` (`ℓ = log(2+D) ≥ 1`).
2. `p² ≤ c² ℓ²`, `d + log₂ L + 1 ≤ K' ℓ` (as in `QgExp7D`, step 2).
3. `ℓ^{5+2+1} = ℓ^8`; explicit `K`.
-/

namespace GwPaper.Qg

private lemma qgexp9d_log_ge_one (D : ℝ) (hD : 1 ≤ D) : 1 ≤ Real.log (2 + D) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem growGates_D9 (a c ch cb cr cn : ℝ) (ha : 0 < a) (hc : 0 < c) (hch : 0 < ch) (hcb : 0 < cb)
    (hcr : 0 < cr) (hcn : 0 < cn) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ, 1 ≤ D → ∀ L p d H Bs Rr m n : ℕ, 1 ≤ L → 1 ≤ p → 1 ≤ H →
      (H : ℝ) ≤ ch * L → (Bs : ℝ) ≤ cb * L ^ 2 → (Rr : ℝ) ≤ cr * L ^ 2 → 2 ^ m ≤ 256 * H →
      (2 : ℝ) ^ n ≤ cn * L ^ 3 →
      (L : ℝ) ≤ a * D ^ 2 * Real.log (2 + D) → (p : ℝ) ≤ c * Real.log (2 + D) →
      (d : ℝ) ≤ c * Real.log (2 + D) →
      (growGates n H Bs Rr m d p : ℝ) ≤ K * D ^ 9 * Real.log (2 + D) ^ 8 := by
  obtain ⟨K₀, hK₀, hK⟩ := growGates_le_L ch cb cr cn hch hcb hcr hcn
  refine ⟨K₀ * c ^ 2 * (c + 2 * a + 7) * a ^ 4 * Real.sqrt a, by positivity, ?_⟩
  intro D hD L p d H Bs Rr m n hL hp hH hHc hBs hRr hm hn hLD hpl hdl
  set ℓ := Real.log (2 + D) with hℓdef
  have hℓ1 : 1 ≤ ℓ := qgexp9d_log_ge_one D hD
  have hD0 : 0 < D := by linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := hK L p d H Bs Rr m n hL hp hH hHc hBs hRr hm hn
  have hp2 : (p : ℝ) ^ 2 ≤ c ^ 2 * ℓ ^ 2 := by
    have := pow_le_pow_left₀ hpr hpl 2
    nlinarith
  have hlogD : Real.log D ≤ ℓ := by
    rw [hℓdef]; exact Real.log_le_log hD0 (by linarith)
  have hlogℓ : Real.log ℓ ≤ ℓ := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < ℓ); linarith
  have hloga : Real.log a ≤ a := by
    have := Real.log_le_sub_one_of_pos ha; linarith
  have hMpos : 0 < a * D ^ 2 * ℓ := by positivity
  have hlogL : Real.log L ≤ a + 3 * ℓ := by
    calc Real.log L ≤ Real.log (a * D ^ 2 * ℓ) := Real.log_le_log hL0 hLD
      _ = Real.log a + 2 * Real.log D + Real.log ℓ := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_mul ha.ne' (by positivity),
            Real.log_pow]
          push_cast; ring
      _ ≤ a + 3 * ℓ := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogbL : Real.logb 2 L ≤ 2 * (a + 3 * ℓ) := by
    rw [Real.logb]
    have hL1 : 0 ≤ Real.log L := Real.log_nonneg hLr
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hL1 (le_of_lt (sub_pos.2 hlog2)), hlogL]
  have hsum : (d : ℝ) + Real.logb 2 L + 1 ≤ (c + 2 * a + 7) * ℓ := by
    nlinarith [mul_le_mul_of_nonneg_left hℓ1 ha.le]
  have hsum0 : 0 ≤ (d : ℝ) + Real.logb 2 L + 1 := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLr
    linarith
  have hM : (L : ℝ) ^ 4 * Real.sqrt L ≤ (a * D ^ 2 * ℓ) ^ 4 * Real.sqrt (a * D ^ 2 * ℓ) := by
    apply mul_le_mul (pow_le_pow_left₀ hL0.le hLD 4) (Real.sqrt_le_sqrt hLD) (Real.sqrt_nonneg _)
    positivity
  have hsq : Real.sqrt (a * D ^ 2 * ℓ) ≤ Real.sqrt a * D * ℓ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hD0.le]
    have : Real.sqrt ℓ ≤ ℓ := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hM2 : (L : ℝ) ^ 4 * Real.sqrt L ≤ (a * D ^ 2 * ℓ) ^ 4 * (Real.sqrt a * D * ℓ) :=
    hM.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hfin : (growGates n H Bs Rr m d p : ℝ) ≤
      K₀ * ((c ^ 2 * ℓ ^ 2) * ((c + 2 * a + 7) * ℓ)) * ((a * D ^ 2 * ℓ) ^ 4 * (Real.sqrt a * D * ℓ)) := by
    refine h1.trans ?_
    have e : K₀ * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 4 * Real.sqrt L
        = K₀ * (p ^ 2 * (d + Real.logb 2 L + 1)) * (L ^ 4 * Real.sqrt L) := by ring
    rw [e]
    gcongr
  refine hfin.trans (le_of_eq ?_)
  have : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  ring

end GwPaper.Qg

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScFixPois
import GwPaper.ScFixSer
import GwPaper.ScRat

/-!
# Sc package `ScValH0`: `scH0Val ≤ scH0Bound` (fixed point → real bound)

Given exponential enclosures `q e^{λhi/2} ≤ EmU`, `ExL ≤ q e^{t/2} ≤ ExU` (`λhi = lhn/lhd`, `t = tn/td`),
the rational `scH0Val ...` is at most
`scH0Bound J K (lln/lld) λhi t s = (1 - UBnd J t λhi) + e^{-λhi/2} scSerPart 1 K (λlo t/4) e^{-t/2}(1+t/2)
+ s e^{-t/2} scIobsLoR t`.

Source: `ScDefs.lean` (`scH0Val`).

## Proof plan
Unfold `scH0Val`, `scH0Bound`, `GwQ9.UBnd` (so `1 - UBnd J t λhi = Σ_{j<J} poisW (λhi/2) j (1 - chiSf (j+1) t)`
`= e^{-λhi/2} Σ_{j<J} (λhi/2)^j/j! (1 - chiSf (j+1) t)`, `GwQ1.poisW`, `Finset.mul_sum`). `push_cast`.
Three pieces, each `≤` (then `add_le_add`):
1. `((A*q/EmU : ℕ) : ℝ)/q ≤ A/EmU ≤ A e^{-λhi/2}/q ≤ e^{-λhi/2} Σ...` (`Nat.cast_div_le`,
   `EmU ≥ q e^{μ}` ⇒ `1/EmU ≤ e^{-μ}/q`, `sc_pois_le` with `μ = lhn/(2 lhd) = λhi/2` and
   `x = tn/(2td) = t/2`).
2. `(((B*q/EmU)*Q0/q : ℕ) : ℝ)/q ≤ (B/q)(q/EmU)(Q0/q) ≤ scSerPart 1 K z · e^{-λhi/2} · e^{-t/2}(1+t/2)`
   (`sc_ser_le` with `z = lln tn/(4 lld td) = λlo t/4`; `Q0 = q q (2td+tn)/(2 td ExU) ≤ q e^{-t/2}(1+t/2)`).
3. `s · scIobsLoQ t · (q/ExU) ≤ s · scIobsLoR t · e^{-t/2}` (`sc_iobsLoQ_cast`, `sc_iobsLoR_nonneg`,
   `q/ExU ≤ e^{-t/2}`, `s ≥ 0`).
-/

open Real Finset GwQ1

namespace GwPaper.Sg

theorem sc_h0Val_le {q J K lln lld lhn lhd tn td EmU ExL ExU : ℕ} {s t : ℚ}
    (hq : 0 < q) (hlld : 0 < lld) (hlhd : 0 < lhd) (htd : 0 < td) (hEmU0 : 0 < EmU) (hExU0 : 0 < ExU)
    (hEmU : (q : ℝ) * Real.exp ((lhn : ℝ) / lhd / 2) ≤ EmU)
    (hExL : (ExL : ℝ) ≤ q * Real.exp ((t : ℝ) / 2)) (hExU : (q : ℝ) * Real.exp ((t : ℝ) / 2) ≤ ExU)
    (ht : (t : ℝ) = (tn : ℝ) / td) (htpos : 0 < t) (hs : 0 ≤ s) :
    ((scH0Val q J K lln lld lhn lhd tn td EmU ExL ExU s t : ℚ) : ℝ) ≤
      scH0Bound J K ((lln : ℝ) / lld) ((lhn : ℝ) / lhd) t s := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hEmUr : (0 : ℝ) < EmU := by exact_mod_cast hEmU0
  have hExUr : (0 : ℝ) < ExU := by exact_mod_cast hExU0
  have hlldr : (0 : ℝ) < lld := by exact_mod_cast hlld
  have hlhdr : (0 : ℝ) < lhd := by exact_mod_cast hlhd
  have htdr : (0 : ℝ) < td := by exact_mod_cast htd
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  set L : ℝ := (lhn : ℝ) / lhd with hL
  set tr : ℝ := (t : ℝ) with htr
  have hL0 : 0 ≤ L := by positivity
  have hex1 : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hex2 : 0 < Real.exp (tr / 2) := Real.exp_pos _
  -- exponentials
  have hem : Real.exp (-L / 2) = (Real.exp (L / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hex : Real.exp (-tr / 2) = (Real.exp (tr / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hEmU' : (q : ℝ) * (Real.exp (L / 2))⁻¹ * (Real.exp (L / 2)) = q := by
    field_simp
  -- piece 1
  have hxd : ((tn : ℝ)) / ((2 * td : ℕ) : ℝ) = tr / 2 := by
    rw [ht]; push_cast; field_simp
  have hA := sc_pois_le (q := q) (an := lhn) (ad := 2 * lhd) (xn := tn) (xd := 2 * td) (EL := ExL)
    (EU := ExU) (J := J) (t := tr) hq (by omega) (by omega) hExU0 htR.le hxd hExL hExU
  have hμ : (lhn : ℝ) / ((2 * lhd : ℕ) : ℝ) = L / 2 := by
    rw [hL]; push_cast; field_simp
  rw [hμ] at hA
  have hsum : 1 - GwQ9.UBnd J tr L =
      Real.exp (-(L / 2)) * ∑ j ∈ range J, (L / 2) ^ j / (j.factorial : ℝ) * (1 - chiSf (j + 1) tr) := by
    unfold GwQ9.UBnd poisW
    rw [sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  set Sp : ℝ := ∑ j ∈ range J, (L / 2) ^ j / (j.factorial : ℝ) * (1 - chiSf (j + 1) tr) with hSp
  have hAle : ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J : ℕ) : ℝ) / EmU ≤
      Real.exp (-(L / 2)) * Sp := by
    have h1 : ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J : ℕ) : ℝ) / EmU ≤
        (q * Sp) / (q * Real.exp (L / 2)) := by
      calc _ ≤ (q * Sp) / EmU := div_le_div_of_nonneg_right hA hEmUr.le
        _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by
            have := hA
            exact le_trans (Nat.cast_nonneg _) hA) le_rfl) (by positivity) hEmU
    have h2 : (q * Sp) / (q * Real.exp (L / 2)) = Real.exp (-(L / 2)) * Sp := by
      rw [Real.exp_neg]; field_simp
    linarith
  -- piece 2
  have hzz : ((lln * tn : ℕ) : ℝ) / ((4 * lld * td : ℕ) : ℝ) = (lln : ℝ) / lld * tr / 4 := by
    rw [ht]; push_cast; field_simp
  have hB := sc_ser_le q (lln * tn) (4 * lld * td) 1 K (by positivity)
  rw [hzz] at hB
  set S : ℝ := scSerPart 1 K ((lln : ℝ) / lld * tr / 4) with hSdef
  have hS0' : 0 ≤ S := by
    rw [hSdef]; unfold scSerPart
    refine Finset.sum_nonneg fun k _ => by positivity
  have hQ0 : ((q * q * (2 * td + tn) / (2 * td * ExU) : ℕ) : ℝ) ≤
      q * (Real.exp (-tr / 2) * (1 + tr / 2)) := by
    have h1 : ((q * q * (2 * td + tn) / (2 * td * ExU) : ℕ) : ℝ) ≤
        ((q * q * (2 * td + tn) : ℕ) : ℝ) / ((2 * td * ExU : ℕ) : ℝ) := Nat.cast_div_le
    refine le_trans h1 ?_
    have h2 : ((q * q * (2 * td + tn) : ℕ) : ℝ) / ((2 * td * ExU : ℕ) : ℝ) ≤
        ((q * q * (2 * td + tn) : ℕ) : ℝ) / ((2 * td * (q * Real.exp (tr / 2)) : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_left hExU (by positivity)
    refine le_trans h2 (le_of_eq ?_)
    rw [hex]
    have : (tn : ℝ) = tr * td := by rw [ht]; field_simp
    push_cast
    rw [this]
    field_simp
  have hB' : ((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU : ℕ) : ℝ) ≤
      q * (S * Real.exp (-L / 2)) := by
    have h1 : ((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU : ℕ) : ℝ) ≤
        ((scSer q (lln * tn) (4 * lld * td) 1 K : ℕ) : ℝ) * q / EmU := by
      have := (Nat.cast_div_le (α := ℝ) (m := scSer q (lln * tn) (4 * lld * td) 1 K * q) (n := EmU))
      simpa using this
    refine le_trans h1 ?_
    have h2 : ((scSer q (lln * tn) (4 * lld * td) 1 K : ℕ) : ℝ) * q / EmU ≤
        (q * S) * q / (q * Real.exp (L / 2)) := by
      calc _ ≤ (q * S) * q / EmU := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB hqr.le) hEmUr.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hEmU
    refine le_trans h2 (le_of_eq ?_)
    rw [hem]; field_simp
  have hP2 : (((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU) *
      (q * q * (2 * td + tn) / (2 * td * ExU)) / q : ℕ) : ℝ) / q ≤
      Real.exp (-L / 2) * S * (Real.exp (-tr / 2) * (1 + tr / 2)) := by
    have h1 : (((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU) *
        (q * q * (2 * td + tn) / (2 * td * ExU)) / q : ℕ) : ℝ) ≤
        ((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU : ℕ) : ℝ) *
        ((q * q * (2 * td + tn) / (2 * td * ExU) : ℕ) : ℝ) / q := by
      have := (Nat.cast_div_le (α := ℝ) (m := (scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU) *
        (q * q * (2 * td + tn) / (2 * td * ExU))) (n := q))
      simpa using this
    have h2 : ((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU : ℕ) : ℝ) *
        ((q * q * (2 * td + tn) / (2 * td * ExU) : ℕ) : ℝ) ≤
        (q * (S * Real.exp (-L / 2))) * (q * (Real.exp (-tr / 2) * (1 + tr / 2))) :=
      mul_le_mul hB' hQ0 (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ (((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU : ℕ) : ℝ) *
        ((q * q * (2 * td + tn) / (2 * td * ExU) : ℕ) : ℝ) / q) / q :=
          div_le_div_of_nonneg_right h1 hqr.le
      _ ≤ ((q * (S * Real.exp (-L / 2))) * (q * (Real.exp (-tr / 2) * (1 + tr / 2))) / q) / q := by
          apply div_le_div_of_nonneg_right _ hqr.le
          exact div_le_div_of_nonneg_right h2 hqr.le
      _ = _ := by field_simp
  -- piece 3
  have hR := sc_iobsLoR_nonneg htR
  have hP3 : (s : ℝ) * scIobsLoR tr * ((q : ℝ) / ExU) ≤ (s : ℝ) * (Real.exp (-tr / 2) * scIobsLoR tr) := by
    have h1 : (q : ℝ) / ExU ≤ Real.exp (-tr / 2) := by
      rw [hex, div_le_iff₀ hExUr, ← div_eq_inv_mul, le_div_iff₀ hex2]
      linarith
    have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
    calc (s : ℝ) * scIobsLoR tr * ((q : ℝ) / ExU) ≤ (s : ℝ) * scIobsLoR tr * Real.exp (-tr / 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hs' hR)
      _ = _ := by ring
  -- assembly
  unfold scH0Val scH0Bound
  simp only []
  rw [hsum]
  have hcast : (((((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J * q / EmU +
      (scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU) *
        (q * q * (2 * td + tn) / (2 * td * ExU)) / q : ℕ) : ℚ) / q +
      s * scIobsLoQ t * ((q : ℚ) / ExU) : ℚ)) : ℝ) =
      ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J * q / EmU : ℕ) : ℝ) / q +
      (((scSer q (lln * tn) (4 * lld * td) 1 K * q / EmU) *
        (q * q * (2 * td + tn) / (2 * td * ExU)) / q : ℕ) : ℝ) / q +
      (s : ℝ) * scIobsLoR tr * ((q : ℝ) / ExU) := by
    push_cast [sc_iobsLoQ_cast]
    ring
  rw [hcast]
  have hP1 : ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J * q / EmU : ℕ) : ℝ) / q ≤
      Real.exp (-(L / 2)) * Sp := by
    have h1 : ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J * q / EmU : ℕ) : ℝ) / q ≤
        (((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J : ℕ) : ℝ) * q / EmU) / q := by
      apply div_le_div_of_nonneg_right _ hqr.le
      have := (Nat.cast_div_le (α := ℝ) (m := scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J * q) (n := EmU))
      simpa using this
    have h2 : (((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J : ℕ) : ℝ) * q / EmU) / q =
        ((scPois q lhn (2 * lhd) tn (2 * td) ExL ExU J : ℕ) : ℝ) / EmU := by
      field_simp
    linarith
  have hsum2 : 1 - GwQ9.UBnd J tr L = Real.exp (-(L / 2)) * Sp := hsum
  linarith

end GwPaper.Sg

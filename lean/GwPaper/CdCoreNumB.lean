-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdCoreNumB: numeric leaf `cdCoreRS m + cdTail m ≤ cdD0 · IhatW m` for `21 ≤ m ≤ 80` (package; kernel)

Checked with mpmath, 50 digits (N = 500): relative margins 7-13 %.
Plan: exactly as `CdCoreNumA` (reuse its checker and soundness lemma); `interval_cases m`, one kernel run per `m`.
For `m ≥ 16` the tail `Shat^{2(m-16)} X16` is below 1e-3 of the target from m = 40 on (it may be bounded crudely).

Implementation note: the olean of `GwPaper.CdCoreNumA` in the build tree predates its checker lemmas, so this file
imports `GwPaper.CdDefs` only and carries its own copy of the checker (`cdb*` names, same statements as the
`cdn*` ones of `CdCoreNumA`, same proofs). Numerals: `Num_m` = least integer with `Σ_m ≤ Num_m / 10^9` for the
fixed-point checker, `s_m = ⌊√(π_lo/m)·10^7⌋ / 10^7` (`s_m² m ≤ π_lo`); the leaf inequality of `cdb_leaf` was
checked in exact rationals for every m (smallest margin 7.8 % at m = 21).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Fixed-point checker for the Riemann sum -/

/-- Scale `2^256` of the fixed-point numbers. -/
@[irreducible] def cdbS : ℕ := Nat.pow 2 256
lemma cdbS_pos : 0 < cdbS := by unfold cdbS; exact Nat.pow_pos (by norm_num)

/-- `h² = cdbA / cdbB` with `h = rc/500 = 39/25000`. -/
def cdbA : ℕ := 1521
def cdbB : ℕ := 625000000
def cdbDp : ℕ := 100 * cdbB ^ 2

/-- Numerator of `cdP ((k h)²) = cdbPN k / cdbDp` (exact). -/
def cdbPN (k : ℕ) : ℕ := 100 * cdbB ^ 2 + 81 * k ^ 4 * cdbA ^ 2 - 100 * k ^ 2 * cdbA * cdbB

/-- Upper fixed-point value of `cdP ((k h)²)`. -/
def cdbPU (k : ℕ) : ℕ := cdbPN k * cdbS / cdbDp + 1

/-- `m`-th power with rounding up, `Y/S` an upper bound of the base. -/
def cdbPw (Y : ℕ) (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) cdbS (fun _ ih => Nat.succ (Nat.div (Nat.mul ih Y) cdbS)) m

/-- Upper fixed-point value of the `k`-th Riemann term `h ((k+1)h)² cdP((kh)²)^m`. -/
def cdbT (m k : ℕ) : ℕ := (k + 1) ^ 2 * 59319 * cdbPw (cdbPU k) m / 15625000000000 + 1

/-- Sum of the first `n` terms. -/
def cdbSum (m : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (cdbT m k)) n

/-- The kernel check: `Σ ≤ Num / Den`. -/
def cdbChk (m Num Den : ℕ) : Bool := Nat.ble (cdbSum m 500 * Den) (Num * cdbS)

/-! ## Soundness -/

lemma cdbPw_zero (Y : ℕ) : cdbPw Y 0 = cdbS := rfl
lemma cdbPw_succ (Y m : ℕ) : cdbPw Y (m + 1) = cdbPw Y m * Y / cdbS + 1 := rfl
lemma cdbSum_zero (m : ℕ) : cdbSum m 0 = 0 := rfl
lemma cdbSum_succ (m n : ℕ) : cdbSum m (n + 1) = cdbSum m n + cdbT m n := rfl

lemma cdb_le_div_succ (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma cdbPw_sound (Y : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ (Y : ℝ) / cdbS) :
    ∀ m : ℕ, y ^ m ≤ (cdbPw Y m : ℝ) / cdbS := by
  have hs : (0 : ℝ) < cdbS := by exact_mod_cast cdbS_pos
  intro m
  induction m with
  | zero => rw [cdbPw_zero]; simp; exact (div_self hs.ne').ge
  | succ m ih =>
    rw [cdbPw_succ, pow_succ]
    have h0 : (0 : ℝ) ≤ y ^ m := pow_nonneg hy0 m
    have h1 : y ^ m * y ≤ (cdbPw Y m : ℝ) / cdbS * ((Y : ℝ) / cdbS) :=
      mul_le_mul ih hy hy0 (le_trans h0 ih)
    have h2 : (cdbPw Y m : ℝ) / cdbS * ((Y : ℝ) / cdbS) = ((cdbPw Y m * Y : ℕ) : ℝ) / cdbS / cdbS := by
      push_cast; field_simp
    have h3 := cdb_le_div_succ (cdbPw Y m * Y) cdbS cdbS_pos
    calc y ^ m * y ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := div_le_div_of_nonneg_right h3 hs.le

/-- The real Riemann term. -/
def cdbTerm (m k : ℕ) : ℝ :=
  (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 * cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) ^ m

lemma cdb_P_eq (k : ℕ) (hk : k < 500) : cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) = (cdbPN k : ℝ) / cdbDp := by
  have hle : 100 * k ^ 2 * cdbA * cdbB ≤ 100 * cdbB ^ 2 + 81 * k ^ 4 * cdbA ^ 2 := by
    have h1 : k ^ 2 ≤ 250000 := by nlinarith
    have h2 : 100 * k ^ 2 * cdbA * cdbB ≤ 100 * 250000 * cdbA * cdbB := by gcongr
    have h3 : 100 * 250000 * cdbA * cdbB ≤ 100 * cdbB ^ 2 := by unfold cdbA cdbB; norm_num
    omega
  unfold cdbPN
  rw [Nat.cast_sub hle]
  unfold cdP cdQ cdRc cdNR cdbDp cdbA cdbB
  push_cast
  field_simp
  ring

lemma cdb_term_le (m k : ℕ) (hk : k < 500) : cdbTerm m k ≤ (cdbT m k : ℝ) / cdbS := by
  have hs : (0 : ℝ) < cdbS := by exact_mod_cast cdbS_pos
  have hP := cdb_P_eq k hk
  have hDp : (0 : ℝ) < cdbDp := by unfold cdbDp cdbB; norm_num
  have hP0 : (0 : ℝ) ≤ (cdbPN k : ℝ) / cdbDp := by positivity
  have hPle : (cdbPN k : ℝ) / cdbDp ≤ (cdbPU k : ℝ) / cdbS := by
    have h := cdb_le_div_succ (cdbPN k * cdbS) cdbDp (by unfold cdbDp cdbB; norm_num)
    unfold cdbPU
    rw [div_le_div_iff₀ hDp hs]
    have h' : ((cdbPN k * cdbS : ℕ) : ℝ) / cdbDp ≤ ((cdbPN k * cdbS / cdbDp + 1 : ℕ) : ℝ) := h
    rw [div_le_iff₀ hDp] at h'
    push_cast at h' ⊢
    linarith
  have hpow := cdbPw_sound (cdbPU k) _ hP0 hPle m
  unfold cdbTerm
  rw [hP]
  have e : (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 =
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 := by
    unfold cdRc cdNR; push_cast; ring
  rw [e]
  have h4 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdbPN k : ℝ) / cdbDp) ^ m ≤
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdbPw (cdbPU k) m : ℝ) / cdbS) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have h5 := cdb_le_div_succ ((k + 1) ^ 2 * 59319 * cdbPw (cdbPU k) m) 15625000000000 (by norm_num)
  have h6 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdbPw (cdbPU k) m : ℝ) / cdbS) =
      (((k + 1) ^ 2 * 59319 * cdbPw (cdbPU k) m : ℕ) : ℝ) / 15625000000000 / cdbS := by
    push_cast; field_simp
  calc _ ≤ _ := h4
    _ = _ := h6
    _ ≤ ((cdbT m k : ℕ) : ℝ) / cdbS := by
      apply div_le_div_of_nonneg_right _ hs.le
      unfold cdbT
      exact_mod_cast h5

lemma cdb_sum_sound (m : ℕ) : ∀ n ≤ 500, ∑ k ∈ Finset.range n, cdbTerm m k ≤ (cdbSum m n : ℝ) / cdbS := by
  have hs : (0 : ℝ) < cdbS := by exact_mod_cast cdbS_pos
  intro n
  induction n with
  | zero => intro _; simp [cdbSum_zero]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, cdbSum_succ]
    push_cast
    have := ih (by omega)
    have h2 := cdb_term_le m n (by omega)
    rw [add_div]
    linarith

lemma cdb_chk_sound (m Num Den : ℕ) (hDen : 0 < Den) (h : cdbChk m Num Den = true) :
    ∑ k ∈ Finset.range 500, cdbTerm m k ≤ (Num : ℝ) / Den := by
  have hs : (0 : ℝ) < cdbS := by exact_mod_cast cdbS_pos
  have hD : (0 : ℝ) < Den := by exact_mod_cast hDen
  have h1 : cdbSum m 500 * Den ≤ Num * cdbS := Nat.le_of_ble_eq_true h
  have h2 : ((cdbSum m 500 : ℕ) : ℝ) * Den ≤ (Num : ℝ) * cdbS := by exact_mod_cast h1
  refine le_trans (cdb_sum_sound m 500 le_rfl) ?_
  rw [div_le_div_iff₀ hs hD]
  linarith

/-! ## Real-number leaf -/

lemma cdb_leaf (m : ℕ) (hm : 10 ≤ m) (q s : ℝ)
    (hq : ∑ k ∈ Finset.range 500, cdbTerm m k ≤ q) (hs0 : 0 ≤ s)
    (hs : s ^ 2 * m ≤ 314159265358979 / 10 ^ 14) (hq0 : 0 ≤ q)
    (hfin : cdTail m ≤ 15 / 4 * (102469 / 10 ^ 4) *
      ((if m < 16 then 2 else 6 / 5) * ((314159265358979 / 10 ^ 14) / m) * s * (1 + 3 / (10 * (m : ℝ))) -
        4 * (314159265358980 / 10 ^ 14) * q)) :
    cdCoreRS m + cdTail m ≤ cdD0 * IhatW m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpl : (314159265358979 / 10 ^ 14 : ℝ) < π := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpu : π < (314159265358980 / 10 ^ 14 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hsq : (102469 / 10 ^ 4 : ℝ) ≤ Real.sqrt 105 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hD0 : (15 / 4 * (102469 / 10 ^ 4) : ℝ) ≤ cdD0 := by
    unfold cdD0; linarith
  have hD0pos : 0 < cdD0 := lt_of_lt_of_le (by norm_num) hD0
  -- the sum
  have hRS : cdCoreRS m ≤ 4 * π * cdD0 * q := by
    unfold cdCoreRS
    have : ∑ k ∈ Finset.range cdNR, (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 *
        cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) ^ m ≤ q := by
      have e : cdNR = 500 := rfl
      rw [e]; exact hq
    have h4 : 0 ≤ 4 * π * cdD0 := by positivity
    exact mul_le_mul_of_nonneg_left this h4
  -- IhatW lower bound
  have hI : (if m < 16 then 2 else 6 / 5 : ℝ) * (((314159265358979 / 10 ^ 14) / m) * s) *
      (1 + 3 / (10 * (m : ℝ))) ≤ IhatW m := by
    unfold IhatW
    have hx : (0 : ℝ) < π / m := by positivity
    have hrp : (π / m) ^ ((3 : ℝ) / 2) = (π / m) * Real.sqrt (π / m) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]
      · norm_num
    rw [hrp]
    have hss : s ≤ Real.sqrt (π / m) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hm0]
      linarith
    have hk : (0 : ℝ) ≤ (if m < 16 then 2 else 6 / 5) := by split_ifs <;> norm_num
    -- Cm repair: the leaf keeps the earlier slack literal; the new table `kapW` is at least as large (m ≥ 10)
    have hkap : (if m < 16 then 2 else 6 / 5 : ℝ) ≤ kapW m := kapW_ge_old m
    have hk' : (0 : ℝ) ≤ kapW m := le_trans hk hkap
    have hpm : (314159265358979 / 10 ^ 14 : ℝ) / m ≤ π / m := div_le_div_of_nonneg_right hpl.le hm0.le
    have h1 : ((314159265358979 / 10 ^ 14 : ℝ) / m) * s ≤ (π / m) * Real.sqrt (π / m) :=
      mul_le_mul hpm hss hs0 hx.le
    have h2 : (0 : ℝ) ≤ 1 + 3 / (10 * (m : ℝ)) := by positivity
    exact mul_le_mul (mul_le_mul hkap h1 (mul_nonneg (by positivity) hs0) hk') le_rfl h2
      (mul_nonneg hk' (by positivity))
  have hbr : 4 * π * q ≤ 4 * (314159265358980 / 10 ^ 14) * q := by
    have := mul_le_mul_of_nonneg_right hpu.le hq0
    linarith
  -- combine
  have hbrk : (0 : ℝ) ≤ (if m < 16 then 2 else 6 / 5 : ℝ) * ((314159265358979 / 10 ^ 14) / m) * s *
        (1 + 3 / (10 * (m : ℝ))) - 4 * (314159265358980 / 10 ^ 14) * q := by
    have ht : 0 ≤ cdTail m := by
      unfold cdTail cdShat cdX10 cdX16; split_ifs <;> positivity
    have : (0:ℝ) ≤ 15 / 4 * (102469 / 10 ^ 4) *
      ((if m < 16 then 2 else 6 / 5 : ℝ) * ((314159265358979 / 10 ^ 14) / m) * s * (1 + 3 / (10 * (m : ℝ))) -
        4 * (314159265358980 / 10 ^ 14) * q) := le_trans ht hfin
    have hc : (0 : ℝ) < 15 / 4 * (102469 / 10 ^ 4) := by norm_num
    exact (mul_nonneg_iff_of_pos_left hc).1 this
  set B : ℝ := (if m < 16 then 2 else 6 / 5 : ℝ) * ((314159265358979 / 10 ^ 14) / m) * s *
        (1 + 3 / (10 * (m : ℝ))) - 4 * (314159265358980 / 10 ^ 14) * q with hB
  have h1 : 15 / 4 * (102469 / 10 ^ 4) * B ≤ cdD0 * B := mul_le_mul_of_nonneg_right hD0 hbrk
  have h2 : cdD0 * ((if m < 16 then 2 else 6 / 5 : ℝ) * (((314159265358979 / 10 ^ 14) / m) * s) *
      (1 + 3 / (10 * (m : ℝ)))) ≤ cdD0 * IhatW m := mul_le_mul_of_nonneg_left hI hD0pos.le
  have h3 : 4 * π * cdD0 * q ≤ cdD0 * (4 * (314159265358980 / 10 ^ 14) * q) := by
    have := mul_le_mul_of_nonneg_left hbr hD0pos.le
    linarith
  have h4 : cdD0 * ((if m < 16 then 2 else 6 / 5 : ℝ) * (((314159265358979 / 10 ^ 14) / m) * s) *
      (1 + 3 / (10 * (m : ℝ)))) = cdD0 * B + cdD0 * (4 * (314159265358980 / 10 ^ 14) * q) := by
    rw [hB]; ring
  linarith


lemma cdb_m21 : cdCoreRS 21 + cdTail 21 ≤ cdD0 * IhatW 21 := by
  have hc : cdbChk 21 5113041 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 21 5113041 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 21 (by norm_num) ((5113041 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3867811 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m22 : cdCoreRS 22 + cdTail 22 ≤ cdD0 * IhatW 22 := by
  have hc : cdbChk 22 4740369 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 22 4740369 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 22 (by norm_num) ((4740369 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3778884 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m23 : cdCoreRS 23 + cdTail 23 ≤ cdD0 * IhatW 23 := by
  have hc : cdbChk 23 4411703 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 23 4411703 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 23 (by norm_num) ((4411703 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3695821 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m24 : cdCoreRS 24 + cdTail 24 ≤ cdD0 * IhatW 24 := by
  have hc : cdbChk 24 4120080 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 24 4120080 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 24 (by norm_num) ((4120080 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3618006 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m25 : cdCoreRS 25 + cdTail 25 ≤ cdD0 * IhatW 25 := by
  have hc : cdbChk 25 3859874 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 25 3859874 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 25 (by norm_num) ((3859874 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3544907 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m26 : cdCoreRS 26 + cdTail 26 ≤ cdD0 * IhatW 26 := by
  have hc : cdbChk 26 3626499 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 26 3626499 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 26 (by norm_num) ((3626499 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3476067 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m27 : cdCoreRS 27 + cdTail 27 ≤ cdD0 * IhatW 27 := by
  have hc : cdbChk 27 3416190 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 27 3416190 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 27 (by norm_num) ((3416190 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3411089 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m28 : cdCoreRS 28 + cdTail 28 ≤ cdD0 * IhatW 28 := by
  have hc : cdbChk 28 3225835 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 28 3225835 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 28 (by norm_num) ((3225835 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3349622 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m29 : cdCoreRS 29 + cdTail 29 ≤ cdD0 * IhatW 29 := by
  have hc : cdbChk 29 3052844 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 29 3052844 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 29 (by norm_num) ((3052844 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3291364 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m30 : cdCoreRS 30 + cdTail 30 ≤ cdD0 * IhatW 30 := by
  have hc : cdbChk 30 2895046 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 30 2895046 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 30 (by norm_num) ((2895046 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3236043 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m31 : cdCoreRS 31 + cdTail 31 ≤ cdD0 * IhatW 31 := by
  have hc : cdbChk 31 2750609 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 31 2750609 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 31 (by norm_num) ((2750609 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3183421 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m32 : cdCoreRS 32 + cdTail 32 ≤ cdD0 * IhatW 32 := by
  have hc : cdbChk 32 2617979 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 32 2617979 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 32 (by norm_num) ((2617979 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3133285 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m33 : cdCoreRS 33 + cdTail 33 ≤ cdD0 * IhatW 33 := by
  have hc : cdbChk 33 2495829 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 33 2495829 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 33 (by norm_num) ((2495829 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3085446 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m34 : cdCoreRS 34 + cdTail 34 ≤ cdD0 * IhatW 34 := by
  have hc : cdbChk 34 2383019 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 34 2383019 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 34 (by norm_num) ((2383019 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3039733 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m35 : cdCoreRS 35 + cdTail 35 ≤ cdD0 * IhatW 35 := by
  have hc : cdbChk 35 2278567 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 35 2278567 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 35 (by norm_num) ((2278567 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2995993 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m36 : cdCoreRS 36 + cdTail 36 ≤ cdD0 * IhatW 36 := by
  have hc : cdbChk 36 2181621 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 36 2181621 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 36 (by norm_num) ((2181621 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2954089 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m37 : cdCoreRS 37 + cdTail 37 ≤ cdD0 * IhatW 37 := by
  have hc : cdbChk 37 2091438 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 37 2091438 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 37 (by norm_num) ((2091438 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2913896 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m38 : cdCoreRS 38 + cdTail 38 ≤ cdD0 * IhatW 38 := by
  have hc : cdbChk 38 2007369 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 38 2007369 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 38 (by norm_num) ((2007369 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2875299 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m39 : cdCoreRS 39 + cdTail 39 ≤ cdD0 * IhatW 39 := by
  have hc : cdbChk 39 1928844 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 39 1928844 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 39 (by norm_num) ((1928844 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2838197 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m40 : cdCoreRS 40 + cdTail 40 ≤ cdD0 * IhatW 40 := by
  have hc : cdbChk 40 1855359 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 40 1855359 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 40 (by norm_num) ((1855359 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2802495 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m41 : cdCoreRS 41 + cdTail 41 ≤ cdD0 * IhatW 41 := by
  have hc : cdbChk 41 1786468 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 41 1786468 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 41 (by norm_num) ((1786468 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2768107 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m42 : cdCoreRS 42 + cdTail 42 ≤ cdD0 * IhatW 42 := by
  have hc : cdbChk 42 1721777 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 42 1721777 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 42 (by norm_num) ((1721777 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2734955 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m43 : cdCoreRS 43 + cdTail 43 ≤ cdD0 * IhatW 43 := by
  have hc : cdbChk 43 1660933 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 43 1660933 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 43 (by norm_num) ((1660933 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2702966 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m44 : cdCoreRS 44 + cdTail 44 ≤ cdD0 * IhatW 44 := by
  have hc : cdbChk 44 1603620 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 44 1603620 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 44 (by norm_num) ((1603620 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2672074 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m45 : cdCoreRS 45 + cdTail 45 ≤ cdD0 * IhatW 45 := by
  have hc : cdbChk 45 1549557 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 45 1549557 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 45 (by norm_num) ((1549557 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2642218 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m46 : cdCoreRS 46 + cdTail 46 ≤ cdD0 * IhatW 46 := by
  have hc : cdbChk 46 1498489 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 46 1498489 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 46 (by norm_num) ((1498489 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2613340 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m47 : cdCoreRS 47 + cdTail 47 ≤ cdD0 * IhatW 47 := by
  have hc : cdbChk 47 1450188 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 47 1450188 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 47 (by norm_num) ((1450188 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2585389 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m48 : cdCoreRS 48 + cdTail 48 ≤ cdD0 * IhatW 48 := by
  have hc : cdbChk 48 1404448 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 48 1404448 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 48 (by norm_num) ((1404448 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2558316 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m49 : cdCoreRS 49 + cdTail 49 ≤ cdD0 * IhatW 49 := by
  have hc : cdbChk 49 1361081 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 49 1361081 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 49 (by norm_num) ((1361081 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2532076 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m50 : cdCoreRS 50 + cdTail 50 ≤ cdD0 * IhatW 50 := by
  have hc : cdbChk 50 1319918 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 50 1319918 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 50 (by norm_num) ((1319918 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2506628 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m51 : cdCoreRS 51 + cdTail 51 ≤ cdD0 * IhatW 51 := by
  have hc : cdbChk 51 1280804 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 51 1280804 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 51 (by norm_num) ((1280804 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2481931 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m52 : cdCoreRS 52 + cdTail 52 ≤ cdD0 * IhatW 52 := by
  have hc : cdbChk 52 1243598 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 52 1243598 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 52 (by norm_num) ((1243598 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2457951 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m53 : cdCoreRS 53 + cdTail 53 ≤ cdD0 * IhatW 53 := by
  have hc : cdbChk 53 1208173 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 53 1208173 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 53 (by norm_num) ((1208173 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2434652 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m54 : cdCoreRS 54 + cdTail 54 ≤ cdD0 * IhatW 54 := by
  have hc : cdbChk 54 1174410 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 54 1174410 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 54 (by norm_num) ((1174410 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2412004 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m55 : cdCoreRS 55 + cdTail 55 ≤ cdD0 * IhatW 55 := by
  have hc : cdbChk 55 1142202 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 55 1142202 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 55 (by norm_num) ((1142202 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2389976 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m56 : cdCoreRS 56 + cdTail 56 ≤ cdD0 * IhatW 56 := by
  have hc : cdbChk 56 1111450 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 56 1111450 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 56 (by norm_num) ((1111450 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2368541 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m57 : cdCoreRS 57 + cdTail 57 ≤ cdD0 * IhatW 57 := by
  have hc : cdbChk 57 1082063 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 57 1082063 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 57 (by norm_num) ((1082063 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2347672 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m58 : cdCoreRS 58 + cdTail 58 ≤ cdD0 * IhatW 58 := by
  have hc : cdbChk 58 1053958 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 58 1053958 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 58 (by norm_num) ((1053958 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2327345 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m59 : cdCoreRS 59 + cdTail 59 ≤ cdD0 * IhatW 59 := by
  have hc : cdbChk 59 1027057 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 59 1027057 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 59 (by norm_num) ((1027057 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2307538 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m60 : cdCoreRS 60 + cdTail 60 ≤ cdD0 * IhatW 60 := by
  have hc : cdbChk 60 1001289 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 60 1001289 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 60 (by norm_num) ((1001289 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2288228 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m61 : cdCoreRS 61 + cdTail 61 ≤ cdD0 * IhatW 61 := by
  have hc : cdbChk 61 976588 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 61 976588 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 61 (by norm_num) ((976588 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2269394 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m62 : cdCoreRS 62 + cdTail 62 ≤ cdD0 * IhatW 62 := by
  have hc : cdbChk 62 952894 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 62 952894 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 62 (by norm_num) ((952894 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2251018 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m63 : cdCoreRS 63 + cdTail 63 ≤ cdD0 * IhatW 63 := by
  have hc : cdbChk 63 930149 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 63 930149 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 63 (by norm_num) ((930149 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2233081 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m64 : cdCoreRS 64 + cdTail 64 ≤ cdD0 * IhatW 64 := by
  have hc : cdbChk 64 908300 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 64 908300 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 64 (by norm_num) ((908300 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2215567 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m65 : cdCoreRS 65 + cdTail 65 ≤ cdD0 * IhatW 65 := by
  have hc : cdbChk 65 887300 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 65 887300 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 65 (by norm_num) ((887300 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2198458 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m66 : cdCoreRS 66 + cdTail 66 ≤ cdD0 * IhatW 66 := by
  have hc : cdbChk 66 867102 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 66 867102 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 66 (by norm_num) ((867102 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2181739 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m67 : cdCoreRS 67 + cdTail 67 ≤ cdD0 * IhatW 67 := by
  have hc : cdbChk 67 847664 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 67 847664 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 67 (by norm_num) ((847664 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2165397 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m68 : cdCoreRS 68 + cdTail 68 ≤ cdD0 * IhatW 68 := by
  have hc : cdbChk 68 828946 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 68 828946 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 68 (by norm_num) ((828946 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2149416 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m69 : cdCoreRS 69 + cdTail 69 ≤ cdD0 * IhatW 69 := by
  have hc : cdbChk 69 810912 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 69 810912 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 69 (by norm_num) ((810912 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2133783 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m70 : cdCoreRS 70 + cdTail 70 ≤ cdD0 * IhatW 70 := by
  have hc : cdbChk 70 793527 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 70 793527 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 70 (by norm_num) ((793527 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2118487 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m71 : cdCoreRS 71 + cdTail 71 ≤ cdD0 * IhatW 71 := by
  have hc : cdbChk 71 776759 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 71 776759 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 71 (by norm_num) ((776759 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2103515 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m72 : cdCoreRS 72 + cdTail 72 ≤ cdD0 * IhatW 72 := by
  have hc : cdbChk 72 760577 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 72 760577 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 72 (by norm_num) ((760577 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2088856 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m73 : cdCoreRS 73 + cdTail 73 ≤ cdD0 * IhatW 73 := by
  have hc : cdbChk 73 744953 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 73 744953 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 73 (by norm_num) ((744953 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2074500 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m74 : cdCoreRS 74 + cdTail 74 ≤ cdD0 * IhatW 74 := by
  have hc : cdbChk 74 729860 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 74 729860 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 74 (by norm_num) ((729860 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2060435 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m75 : cdCoreRS 75 + cdTail 75 ≤ cdD0 * IhatW 75 := by
  have hc : cdbChk 75 715274 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 75 715274 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 75 (by norm_num) ((715274 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2046653 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m76 : cdCoreRS 76 + cdTail 76 ≤ cdD0 * IhatW 76 := by
  have hc : cdbChk 76 701170 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 76 701170 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 76 (by norm_num) ((701170 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2033144 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m77 : cdCoreRS 77 + cdTail 77 ≤ cdD0 * IhatW 77 := by
  have hc : cdbChk 77 687527 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 77 687527 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 77 (by norm_num) ((687527 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2019898 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m78 : cdCoreRS 78 + cdTail 78 ≤ cdD0 * IhatW 78 := by
  have hc : cdbChk 78 674324 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 78 674324 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 78 (by norm_num) ((674324 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (2006908 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m79 : cdCoreRS 79 + cdTail 79 ≤ cdD0 * IhatW 79 := by
  have hc : cdbChk 79 661541 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 79 661541 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 79 (by norm_num) ((661541 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (1994166 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdb_m80 : cdCoreRS 80 + cdTail 80 ≤ cdD0 * IhatW 80 := by
  have hc : cdbChk 80 649160 (10 ^ 9) = true := by decide +kernel
  have hq := cdb_chk_sound 80 649160 (10 ^ 9) (by norm_num) hc
  refine cdb_leaf 80 (by norm_num) ((649160 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (1981663 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

theorem cd_core_num_B : ∀ m ∈ Finset.Icc 21 80, cdCoreRS m + cdTail m ≤ cdD0 * IhatW m := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
  interval_cases m
  · exact cdb_m21
  · exact cdb_m22
  · exact cdb_m23
  · exact cdb_m24
  · exact cdb_m25
  · exact cdb_m26
  · exact cdb_m27
  · exact cdb_m28
  · exact cdb_m29
  · exact cdb_m30
  · exact cdb_m31
  · exact cdb_m32
  · exact cdb_m33
  · exact cdb_m34
  · exact cdb_m35
  · exact cdb_m36
  · exact cdb_m37
  · exact cdb_m38
  · exact cdb_m39
  · exact cdb_m40
  · exact cdb_m41
  · exact cdb_m42
  · exact cdb_m43
  · exact cdb_m44
  · exact cdb_m45
  · exact cdb_m46
  · exact cdb_m47
  · exact cdb_m48
  · exact cdb_m49
  · exact cdb_m50
  · exact cdb_m51
  · exact cdb_m52
  · exact cdb_m53
  · exact cdb_m54
  · exact cdb_m55
  · exact cdb_m56
  · exact cdb_m57
  · exact cdb_m58
  · exact cdb_m59
  · exact cdb_m60
  · exact cdb_m61
  · exact cdb_m62
  · exact cdb_m63
  · exact cdb_m64
  · exact cdb_m65
  · exact cdb_m66
  · exact cdb_m67
  · exact cdb_m68
  · exact cdb_m69
  · exact cdb_m70
  · exact cdb_m71
  · exact cdb_m72
  · exact cdb_m73
  · exact cdb_m74
  · exact cdb_m75
  · exact cdb_m76
  · exact cdb_m77
  · exact cdb_m78
  · exact cdb_m79
  · exact cdb_m80

end GwPaper.Cr

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdCoreNumC: numeric leaf `cdCoreRS m + cdTail m ≤ cdD0 · IhatW m` for `81 ≤ m ≤ 201` (package; kernel)

Checked with mpmath, 50 digits (N = 500): relative margins ≈ 12-13 %.
Plan: exactly as `CdCoreNumA` (its checker and soundness lemmas are copied verbatim below, because the
`CdCoreNumA.olean` in `.lake` is stale and lacks them); `interval_cases m`, one kernel run per `m`.
For `m ≥ 16` the tail `Shat^{2(m-16)} X16` is below 1e-3 of the target from m = 40 on (it may be bounded crudely).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

-- the tail powers `(43/50)^(2(m-16))` exceed the default exponent threshold 256 for m ≥ 145
set_option exponentiation.threshold 1000

/-! ## Fixed-point checker for the Riemann sum -/

/-- Scale `2^256` of the fixed-point numbers. -/
@[irreducible] def cdcnS : ℕ := Nat.pow 2 256
lemma cdcnS_pos : 0 < cdcnS := by unfold cdcnS; exact Nat.pow_pos (by norm_num)

/-- `h² = cdcnA / cdcnB` with `h = rc/500 = 39/25000`. -/
def cdcnA : ℕ := 1521
def cdcnB : ℕ := 625000000
def cdcnDp : ℕ := 100 * cdcnB ^ 2

/-- Numerator of `cdP ((k h)²) = cdcnPN k / cdcnDp` (exact). -/
def cdcnPN (k : ℕ) : ℕ := 100 * cdcnB ^ 2 + 81 * k ^ 4 * cdcnA ^ 2 - 100 * k ^ 2 * cdcnA * cdcnB

/-- Upper fixed-point value of `cdP ((k h)²)`. -/
def cdcnPU (k : ℕ) : ℕ := cdcnPN k * cdcnS / cdcnDp + 1

/-- `m`-th power with rounding up, `Y/S` an upper bound of the base. -/
def cdcnPw (Y : ℕ) (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) cdcnS (fun _ ih => Nat.succ (Nat.div (Nat.mul ih Y) cdcnS)) m

/-- Upper fixed-point value of the `k`-th Riemann term `h ((k+1)h)² cdP((kh)²)^m`. -/
def cdcnT (m k : ℕ) : ℕ := (k + 1) ^ 2 * 59319 * cdcnPw (cdcnPU k) m / 15625000000000 + 1

/-- Sum of the first `n` terms. -/
def cdcnSum (m : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (cdcnT m k)) n

/-- The kernel check: `Σ ≤ Num / Den`. -/
def cdcnChk (m Num Den : ℕ) : Bool := Nat.ble (cdcnSum m 500 * Den) (Num * cdcnS)

/-! ## Soundness -/

lemma cdcnPw_zero (Y : ℕ) : cdcnPw Y 0 = cdcnS := rfl
lemma cdcnPw_succ (Y m : ℕ) : cdcnPw Y (m + 1) = cdcnPw Y m * Y / cdcnS + 1 := rfl
lemma cdcnSum_zero (m : ℕ) : cdcnSum m 0 = 0 := rfl
lemma cdcnSum_succ (m n : ℕ) : cdcnSum m (n + 1) = cdcnSum m n + cdcnT m n := rfl

lemma cdcn_le_div_succ (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma cdcnPw_sound (Y : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ (Y : ℝ) / cdcnS) :
    ∀ m : ℕ, y ^ m ≤ (cdcnPw Y m : ℝ) / cdcnS := by
  have hs : (0 : ℝ) < cdcnS := by exact_mod_cast cdcnS_pos
  intro m
  induction m with
  | zero => rw [cdcnPw_zero]; simp; exact (div_self hs.ne').ge
  | succ m ih =>
    rw [cdcnPw_succ, pow_succ]
    have h0 : (0 : ℝ) ≤ y ^ m := pow_nonneg hy0 m
    have h1 : y ^ m * y ≤ (cdcnPw Y m : ℝ) / cdcnS * ((Y : ℝ) / cdcnS) :=
      mul_le_mul ih hy hy0 (le_trans h0 ih)
    have h2 : (cdcnPw Y m : ℝ) / cdcnS * ((Y : ℝ) / cdcnS) = ((cdcnPw Y m * Y : ℕ) : ℝ) / cdcnS / cdcnS := by
      push_cast; field_simp
    have h3 := cdcn_le_div_succ (cdcnPw Y m * Y) cdcnS cdcnS_pos
    calc y ^ m * y ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := div_le_div_of_nonneg_right h3 hs.le

/-- The real Riemann term. -/
def cdcnTerm (m k : ℕ) : ℝ :=
  (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 * cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) ^ m

lemma cdcn_P_eq (k : ℕ) (hk : k < 500) : cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) = (cdcnPN k : ℝ) / cdcnDp := by
  have hle : 100 * k ^ 2 * cdcnA * cdcnB ≤ 100 * cdcnB ^ 2 + 81 * k ^ 4 * cdcnA ^ 2 := by
    have h1 : k ^ 2 ≤ 250000 := by nlinarith
    have h2 : 100 * k ^ 2 * cdcnA * cdcnB ≤ 100 * 250000 * cdcnA * cdcnB := by gcongr
    have h3 : 100 * 250000 * cdcnA * cdcnB ≤ 100 * cdcnB ^ 2 := by unfold cdcnA cdcnB; norm_num
    omega
  unfold cdcnPN
  rw [Nat.cast_sub hle]
  unfold cdP cdQ cdRc cdNR cdcnDp cdcnA cdcnB
  push_cast
  field_simp
  ring

lemma cdcn_term_le (m k : ℕ) (hk : k < 500) : cdcnTerm m k ≤ (cdcnT m k : ℝ) / cdcnS := by
  have hs : (0 : ℝ) < cdcnS := by exact_mod_cast cdcnS_pos
  have hP := cdcn_P_eq k hk
  have hDp : (0 : ℝ) < cdcnDp := by unfold cdcnDp cdcnB; norm_num
  have hP0 : (0 : ℝ) ≤ (cdcnPN k : ℝ) / cdcnDp := by positivity
  have hPle : (cdcnPN k : ℝ) / cdcnDp ≤ (cdcnPU k : ℝ) / cdcnS := by
    have h := cdcn_le_div_succ (cdcnPN k * cdcnS) cdcnDp (by unfold cdcnDp cdcnB; norm_num)
    unfold cdcnPU
    rw [div_le_div_iff₀ hDp hs]
    have h' : ((cdcnPN k * cdcnS : ℕ) : ℝ) / cdcnDp ≤ ((cdcnPN k * cdcnS / cdcnDp + 1 : ℕ) : ℝ) := h
    rw [div_le_iff₀ hDp] at h'
    push_cast at h' ⊢
    linarith
  have hpow := cdcnPw_sound (cdcnPU k) _ hP0 hPle m
  unfold cdcnTerm
  rw [hP]
  have e : (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 =
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 := by
    unfold cdRc cdNR; push_cast; ring
  rw [e]
  have h4 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdcnPN k : ℝ) / cdcnDp) ^ m ≤
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdcnPw (cdcnPU k) m : ℝ) / cdcnS) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have h5 := cdcn_le_div_succ ((k + 1) ^ 2 * 59319 * cdcnPw (cdcnPU k) m) 15625000000000 (by norm_num)
  have h6 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdcnPw (cdcnPU k) m : ℝ) / cdcnS) =
      (((k + 1) ^ 2 * 59319 * cdcnPw (cdcnPU k) m : ℕ) : ℝ) / 15625000000000 / cdcnS := by
    push_cast; field_simp
  calc _ ≤ _ := h4
    _ = _ := h6
    _ ≤ ((cdcnT m k : ℕ) : ℝ) / cdcnS := by
      apply div_le_div_of_nonneg_right _ hs.le
      unfold cdcnT
      exact_mod_cast h5

lemma cdcn_sum_sound (m : ℕ) : ∀ n ≤ 500, ∑ k ∈ Finset.range n, cdcnTerm m k ≤ (cdcnSum m n : ℝ) / cdcnS := by
  have hs : (0 : ℝ) < cdcnS := by exact_mod_cast cdcnS_pos
  intro n
  induction n with
  | zero => intro _; simp [cdcnSum_zero]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, cdcnSum_succ]
    push_cast
    have := ih (by omega)
    have h2 := cdcn_term_le m n (by omega)
    rw [add_div]
    linarith

lemma cdcn_chk_sound (m Num Den : ℕ) (hDen : 0 < Den) (h : cdcnChk m Num Den = true) :
    ∑ k ∈ Finset.range 500, cdcnTerm m k ≤ (Num : ℝ) / Den := by
  have hs : (0 : ℝ) < cdcnS := by exact_mod_cast cdcnS_pos
  have hD : (0 : ℝ) < Den := by exact_mod_cast hDen
  have h1 : cdcnSum m 500 * Den ≤ Num * cdcnS := Nat.le_of_ble_eq_true h
  have h2 : ((cdcnSum m 500 : ℕ) : ℝ) * Den ≤ (Num : ℝ) * cdcnS := by exact_mod_cast h1
  refine le_trans (cdcn_sum_sound m 500 le_rfl) ?_
  rw [div_le_div_iff₀ hs hD]
  linarith

/-! ## Real-number leaf -/

lemma cdcn_leaf (m : ℕ) (hm : 10 ≤ m) (q s : ℝ)
    (hq : ∑ k ∈ Finset.range 500, cdcnTerm m k ≤ q) (hs0 : 0 ≤ s)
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




lemma cdcn_c81 : cdCoreRS 81 + cdTail 81 ≤ cdD0 * IhatW 81 := by
  have hc : cdcnChk 81 637160831 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 81 637160831 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 81 (by norm_num) (((637160831 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (196939316 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c82 : cdCoreRS 82 + cdTail 82 ≤ cdD0 * IhatW 82 := by
  have hc : cdcnChk 82 625531113 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 82 625531113 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 82 (by norm_num) (((625531113 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (195734783 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c83 : cdCoreRS 83 + cdTail 83 ≤ cdD0 * IhatW 83 := by
  have hc : cdcnChk 83 614253375 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 83 614253375 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 83 (by norm_num) (((614253375 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (194552085 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c84 : cdCoreRS 84 + cdTail 84 ≤ cdD0 * IhatW 84 := by
  have hc : cdcnChk 84 603312841 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 84 603312841 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 84 (by norm_num) (((603312841 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (193390569 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c85 : cdCoreRS 85 + cdTail 85 ≤ cdD0 * IhatW 85 := by
  have hc : cdcnChk 85 592695529 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 85 592695529 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 85 (by norm_num) (((592695529 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (192249612 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c86 : cdCoreRS 86 + cdTail 86 ≤ cdD0 * IhatW 86 := by
  have hc : cdcnChk 86 582388190 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 86 582388190 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 86 (by norm_num) (((582388190 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (191128614 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c87 : cdCoreRS 87 + cdTail 87 ≤ cdD0 * IhatW 87 := by
  have hc : cdcnChk 87 572378270 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 87 572378270 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 87 (by norm_num) (((572378270 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (190026999 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c88 : cdCoreRS 88 + cdTail 88 ≤ cdD0 * IhatW 88 := by
  have hc : cdcnChk 88 562653860 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 88 562653860 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 88 (by norm_num) (((562653860 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (188944215 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c89 : cdCoreRS 89 + cdTail 89 ≤ cdD0 * IhatW 89 := by
  have hc : cdcnChk 89 553203661 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 89 553203661 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 89 (by norm_num) (((553203661 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (187879732 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c90 : cdCoreRS 90 + cdTail 90 ≤ cdD0 * IhatW 90 := by
  have hc : cdcnChk 90 544016939 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 90 544016939 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 90 (by norm_num) (((544016939 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (186833040 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c91 : cdCoreRS 91 + cdTail 91 ≤ cdD0 * IhatW 91 := by
  have hc : cdcnChk 91 535083499 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 91 535083499 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 91 (by norm_num) (((535083499 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (185803649 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c92 : cdCoreRS 92 + cdTail 92 ≤ cdD0 * IhatW 92 := by
  have hc : cdcnChk 92 526393646 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 92 526393646 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 92 (by norm_num) (((526393646 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (184791088 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c93 : cdCoreRS 93 + cdTail 93 ≤ cdD0 * IhatW 93 := by
  have hc : cdcnChk 93 517938160 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 93 517938160 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 93 (by norm_num) (((517938160 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (183794902 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c94 : cdCoreRS 94 + cdTail 94 ≤ cdD0 * IhatW 94 := by
  have hc : cdcnChk 94 509708263 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 94 509708263 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 94 (by norm_num) (((509708263 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (182814655 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c95 : cdCoreRS 95 + cdTail 95 ≤ cdD0 * IhatW 95 := by
  have hc : cdcnChk 95 501695598 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 95 501695598 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 95 (by norm_num) (((501695598 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (181849928 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c96 : cdCoreRS 96 + cdTail 96 ≤ cdD0 * IhatW 96 := by
  have hc : cdcnChk 96 493892201 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 96 493892201 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 96 (by norm_num) (((493892201 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (180900313 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c97 : cdCoreRS 97 + cdTail 97 ≤ cdD0 * IhatW 97 := by
  have hc : cdcnChk 97 486290480 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 97 486290480 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 97 (by norm_num) (((486290480 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (179965422 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c98 : cdCoreRS 98 + cdTail 98 ≤ cdD0 * IhatW 98 := by
  have hc : cdcnChk 98 478883196 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 98 478883196 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 98 (by norm_num) (((478883196 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (179044876 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c99 : cdCoreRS 99 + cdTail 99 ≤ cdD0 * IhatW 99 := by
  have hc : cdcnChk 99 471663439 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 99 471663439 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 99 (by norm_num) (((471663439 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (178138314 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c100 : cdCoreRS 100 + cdTail 100 ≤ cdD0 * IhatW 100 := by
  have hc : cdcnChk 100 464624613 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 100 464624613 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 100 (by norm_num) (((464624613 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (177245385 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c101 : cdCoreRS 101 + cdTail 101 ≤ cdD0 * IhatW 101 := by
  have hc : cdcnChk 101 457760417 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 101 457760417 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 101 (by norm_num) (((457760417 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (176365749 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c102 : cdCoreRS 102 + cdTail 102 ≤ cdD0 * IhatW 102 := by
  have hc : cdcnChk 102 451064831 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 102 451064831 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 102 (by norm_num) (((451064831 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (175499082 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c103 : cdCoreRS 103 + cdTail 103 ≤ cdD0 * IhatW 103 := by
  have hc : cdcnChk 103 444532099 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 103 444532099 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 103 (by norm_num) (((444532099 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (174645067 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c104 : cdCoreRS 104 + cdTail 104 ≤ cdD0 * IhatW 104 := by
  have hc : cdcnChk 104 438156714 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 104 438156714 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 104 (by norm_num) (((438156714 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (173803399 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c105 : cdCoreRS 105 + cdTail 105 ≤ cdD0 * IhatW 105 := by
  have hc : cdcnChk 105 431933410 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 105 431933410 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 105 (by norm_num) (((431933410 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (172973784 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c106 : cdCoreRS 106 + cdTail 106 ≤ cdD0 * IhatW 106 := by
  have hc : cdcnChk 106 425857142 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 106 425857142 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 106 (by norm_num) (((425857142 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (172155936 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c107 : cdCoreRS 107 + cdTail 107 ≤ cdD0 * IhatW 107 := by
  have hc : cdcnChk 107 419923081 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 107 419923081 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 107 (by norm_num) (((419923081 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (171349581 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c108 : cdCoreRS 108 + cdTail 108 ≤ cdD0 * IhatW 108 := by
  have hc : cdcnChk 108 414126599 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 108 414126599 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 108 (by norm_num) (((414126599 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (170554451 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c109 : cdCoreRS 109 + cdTail 109 ≤ cdD0 * IhatW 109 := by
  have hc : cdcnChk 109 408463260 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 109 408463260 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 109 (by norm_num) (((408463260 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (169770288 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c110 : cdCoreRS 110 + cdTail 110 ≤ cdD0 * IhatW 110 := by
  have hc : cdcnChk 110 402928812 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 110 402928812 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 110 (by norm_num) (((402928812 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (168996843 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c111 : cdCoreRS 111 + cdTail 111 ≤ cdD0 * IhatW 111 := by
  have hc : cdcnChk 111 397519175 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 111 397519175 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 111 (by norm_num) (((397519175 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (168233874 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c112 : cdCoreRS 112 + cdTail 112 ≤ cdD0 * IhatW 112 := by
  have hc : cdcnChk 112 392230434 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 112 392230434 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 112 (by norm_num) (((392230434 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (167481146 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c113 : cdCoreRS 113 + cdTail 113 ≤ cdD0 * IhatW 113 := by
  have hc : cdcnChk 113 387058831 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 113 387058831 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 113 (by norm_num) (((387058831 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (166738432 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c114 : cdCoreRS 114 + cdTail 114 ≤ cdD0 * IhatW 114 := by
  have hc : cdcnChk 114 382000756 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 114 382000756 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 114 (by norm_num) (((382000756 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (166005512 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c115 : cdCoreRS 115 + cdTail 115 ≤ cdD0 * IhatW 115 := by
  have hc : cdcnChk 115 377052742 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 115 377052742 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 115 (by norm_num) (((377052742 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (165282173 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c116 : cdCoreRS 116 + cdTail 116 ≤ cdD0 * IhatW 116 := by
  have hc : cdcnChk 116 372211457 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 116 372211457 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 116 (by norm_num) (((372211457 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (164568208 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c117 : cdCoreRS 117 + cdTail 117 ≤ cdD0 * IhatW 117 := by
  have hc : cdcnChk 117 367473698 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 117 367473698 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 117 (by norm_num) (((367473698 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (163863416 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c118 : cdCoreRS 118 + cdTail 118 ≤ cdD0 * IhatW 118 := by
  have hc : cdcnChk 118 362836384 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 118 362836384 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 118 (by norm_num) (((362836384 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (163167602 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c119 : cdCoreRS 119 + cdTail 119 ≤ cdD0 * IhatW 119 := by
  have hc : cdcnChk 119 358296551 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 119 358296551 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 119 (by norm_num) (((358296551 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (162480578 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c120 : cdCoreRS 120 + cdTail 120 ≤ cdD0 * IhatW 120 := by
  have hc : cdcnChk 120 353851349 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 120 353851349 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 120 (by norm_num) (((353851349 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (161802159 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c121 : cdCoreRS 121 + cdTail 121 ≤ cdD0 * IhatW 121 := by
  have hc : cdcnChk 121 349498030 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 121 349498030 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 121 (by norm_num) (((349498030 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (161132168 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c122 : cdCoreRS 122 + cdTail 122 ≤ cdD0 * IhatW 122 := by
  have hc : cdcnChk 122 345233951 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 122 345233951 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 122 (by norm_num) (((345233951 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (160470431 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c123 : cdCoreRS 123 + cdTail 123 ≤ cdD0 * IhatW 123 := by
  have hc : cdcnChk 123 341056567 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 123 341056567 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 123 (by norm_num) (((341056567 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (159816781 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c124 : cdCoreRS 124 + cdTail 124 ≤ cdD0 * IhatW 124 := by
  have hc : cdcnChk 124 336963422 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 124 336963422 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 124 (by norm_num) (((336963422 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (159171054 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c125 : cdCoreRS 125 + cdTail 125 ≤ cdD0 * IhatW 125 := by
  have hc : cdcnChk 125 332952152 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 125 332952152 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 125 (by norm_num) (((332952152 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (158533091 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c126 : cdCoreRS 126 + cdTail 126 ≤ cdD0 * IhatW 126 := by
  have hc : cdcnChk 126 329020477 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 126 329020477 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 126 (by norm_num) (((329020477 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (157902739 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c127 : cdCoreRS 127 + cdTail 127 ≤ cdD0 * IhatW 127 := by
  have hc : cdcnChk 127 325166197 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 127 325166197 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 127 (by norm_num) (((325166197 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (157279846 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c128 : cdCoreRS 128 + cdTail 128 ≤ cdD0 * IhatW 128 := by
  have hc : cdcnChk 128 321387191 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 128 321387191 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 128 (by norm_num) (((321387191 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (156664267 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c129 : cdCoreRS 129 + cdTail 129 ≤ cdD0 * IhatW 129 := by
  have hc : cdcnChk 129 317681412 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 129 317681412 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 129 (by norm_num) (((317681412 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (156055859 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c130 : cdCoreRS 130 + cdTail 130 ≤ cdD0 * IhatW 130 := by
  have hc : cdcnChk 130 314046883 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 130 314046883 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 130 (by norm_num) (((314046883 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (155454486 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c131 : cdCoreRS 131 + cdTail 131 ≤ cdD0 * IhatW 131 := by
  have hc : cdcnChk 131 310481696 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 131 310481696 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 131 (by norm_num) (((310481696 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (154860011 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c132 : cdCoreRS 132 + cdTail 132 ≤ cdD0 * IhatW 132 := by
  have hc : cdcnChk 132 306984008 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 132 306984008 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 132 (by norm_num) (((306984008 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (154272305 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c133 : cdCoreRS 133 + cdTail 133 ≤ cdD0 * IhatW 133 := by
  have hc : cdcnChk 133 303552040 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 133 303552040 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 133 (by norm_num) (((303552040 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (153691240 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c134 : cdCoreRS 134 + cdTail 134 ≤ cdD0 * IhatW 134 := by
  have hc : cdcnChk 134 300184072 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 134 300184072 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 134 (by norm_num) (((300184072 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (153116691 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c135 : cdCoreRS 135 + cdTail 135 ≤ cdD0 * IhatW 135 := by
  have hc : cdcnChk 135 296878439 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 135 296878439 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 135 (by norm_num) (((296878439 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (152548538 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c136 : cdCoreRS 136 + cdTail 136 ≤ cdD0 * IhatW 136 := by
  have hc : cdcnChk 136 293633536 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 136 293633536 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 136 (by norm_num) (((293633536 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (151986663 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c137 : cdCoreRS 137 + cdTail 137 ≤ cdD0 * IhatW 137 := by
  have hc : cdcnChk 137 290447808 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 137 290447808 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 137 (by norm_num) (((290447808 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (151430952 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c138 : cdCoreRS 138 + cdTail 138 ≤ cdD0 * IhatW 138 := by
  have hc : cdcnChk 138 287319750 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 138 287319750 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 138 (by norm_num) (((287319750 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (150881291 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c139 : cdCoreRS 139 + cdTail 139 ≤ cdD0 * IhatW 139 := by
  have hc : cdcnChk 139 284247908 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 139 284247908 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 139 (by norm_num) (((284247908 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (150337573 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c140 : cdCoreRS 140 + cdTail 140 ≤ cdD0 * IhatW 140 := by
  have hc : cdcnChk 140 281230875 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 140 281230875 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 140 (by norm_num) (((281230875 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (149799691 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c141 : cdCoreRS 141 + cdTail 141 ≤ cdD0 * IhatW 141 := by
  have hc : cdcnChk 141 278267288 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 141 278267288 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 141 (by norm_num) (((278267288 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (149267541 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c142 : cdCoreRS 142 + cdTail 142 ≤ cdD0 * IhatW 142 := by
  have hc : cdcnChk 142 275355826 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 142 275355826 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 142 (by norm_num) (((275355826 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (148741023 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c143 : cdCoreRS 143 + cdTail 143 ≤ cdD0 * IhatW 143 := by
  have hc : cdcnChk 143 272495212 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 143 272495212 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 143 (by norm_num) (((272495212 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (148220037 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c144 : cdCoreRS 144 + cdTail 144 ≤ cdD0 * IhatW 144 := by
  have hc : cdcnChk 144 269684208 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 144 269684208 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 144 (by norm_num) (((269684208 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (147704487 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c145 : cdCoreRS 145 + cdTail 145 ≤ cdD0 * IhatW 145 := by
  have hc : cdcnChk 145 266921616 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 145 266921616 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 145 (by norm_num) (((266921616 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (147194280 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c146 : cdCoreRS 146 + cdTail 146 ≤ cdD0 * IhatW 146 := by
  have hc : cdcnChk 146 264206272 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 146 264206272 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 146 (by norm_num) (((264206272 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (146689324 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c147 : cdCoreRS 147 + cdTail 147 ≤ cdD0 * IhatW 147 := by
  have hc : cdcnChk 147 261537050 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 147 261537050 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 147 (by norm_num) (((261537050 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (146189529 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c148 : cdCoreRS 148 + cdTail 148 ≤ cdD0 * IhatW 148 := by
  have hc : cdcnChk 148 258912859 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 148 258912859 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 148 (by norm_num) (((258912859 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (145694809 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c149 : cdCoreRS 149 + cdTail 149 ≤ cdD0 * IhatW 149 := by
  have hc : cdcnChk 149 256332638 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 149 256332638 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 149 (by norm_num) (((256332638 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (145205077 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c150 : cdCoreRS 150 + cdTail 150 ≤ cdD0 * IhatW 150 := by
  have hc : cdcnChk 150 253795361 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 150 253795361 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 150 (by norm_num) (((253795361 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (144720250 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c151 : cdCoreRS 151 + cdTail 151 ≤ cdD0 * IhatW 151 := by
  have hc : cdcnChk 151 251300030 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 151 251300030 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 151 (by norm_num) (((251300030 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (144240248 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c152 : cdCoreRS 152 + cdTail 152 ≤ cdD0 * IhatW 152 := by
  have hc : cdcnChk 152 248845680 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 152 248845680 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 152 (by norm_num) (((248845680 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (143764991 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c153 : cdCoreRS 153 + cdTail 153 ≤ cdD0 * IhatW 153 := by
  have hc : cdcnChk 153 246431371 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 153 246431371 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 153 (by norm_num) (((246431371 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (143294400 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c154 : cdCoreRS 154 + cdTail 154 ≤ cdD0 * IhatW 154 := by
  have hc : cdcnChk 154 244056193 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 154 244056193 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 154 (by norm_num) (((244056193 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (142828401 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c155 : cdCoreRS 155 + cdTail 155 ≤ cdD0 * IhatW 155 := by
  have hc : cdcnChk 155 241719261 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 155 241719261 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 155 (by norm_num) (((241719261 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (142366919 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c156 : cdCoreRS 156 + cdTail 156 ≤ cdD0 * IhatW 156 := by
  have hc : cdcnChk 156 239419715 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 156 239419715 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 156 (by norm_num) (((239419715 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (141909881 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c157 : cdCoreRS 157 + cdTail 157 ≤ cdD0 * IhatW 157 := by
  have hc : cdcnChk 157 237156723 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 157 237156723 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 157 (by norm_num) (((237156723 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (141457217 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c158 : cdCoreRS 158 + cdTail 158 ≤ cdD0 * IhatW 158 := by
  have hc : cdcnChk 158 234929473 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 158 234929473 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 158 (by norm_num) (((234929473 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (141008857 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c159 : cdCoreRS 159 + cdTail 159 ≤ cdD0 * IhatW 159 := by
  have hc : cdcnChk 159 232737177 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 159 232737177 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 159 (by norm_num) (((232737177 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (140564733 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c160 : cdCoreRS 160 + cdTail 160 ≤ cdD0 * IhatW 160 := by
  have hc : cdcnChk 160 230579072 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 160 230579072 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 160 (by norm_num) (((230579072 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (140124780 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c161 : cdCoreRS 161 + cdTail 161 ≤ cdD0 * IhatW 161 := by
  have hc : cdcnChk 161 228454412 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 161 228454412 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 161 (by norm_num) (((228454412 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (139688932 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c162 : cdCoreRS 162 + cdTail 162 ≤ cdD0 * IhatW 162 := by
  have hc : cdcnChk 162 226362475 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 162 226362475 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 162 (by norm_num) (((226362475 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (139257126 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c163 : cdCoreRS 163 + cdTail 163 ≤ cdD0 * IhatW 163 := by
  have hc : cdcnChk 163 224302558 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 163 224302558 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 163 (by norm_num) (((224302558 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (138829300 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c164 : cdCoreRS 164 + cdTail 164 ≤ cdD0 * IhatW 164 := by
  have hc : cdcnChk 164 222273976 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 164 222273976 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 164 (by norm_num) (((222273976 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (138405392 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c165 : cdCoreRS 165 + cdTail 165 ≤ cdD0 * IhatW 165 := by
  have hc : cdcnChk 165 220276066 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 165 220276066 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 165 (by norm_num) (((220276066 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (137985345 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c166 : cdCoreRS 166 + cdTail 166 ≤ cdD0 * IhatW 166 := by
  have hc : cdcnChk 166 218308178 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 166 218308178 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 166 (by norm_num) (((218308178 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (137569098 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c167 : cdCoreRS 167 + cdTail 167 ≤ cdD0 * IhatW 167 := by
  have hc : cdcnChk 167 216369685 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 167 216369685 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 167 (by norm_num) (((216369685 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (137156596 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c168 : cdCoreRS 168 + cdTail 168 ≤ cdD0 * IhatW 168 := by
  have hc : cdcnChk 168 214459974 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 168 214459974 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 168 (by norm_num) (((214459974 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (136747783 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c169 : cdCoreRS 169 + cdTail 169 ≤ cdD0 * IhatW 169 := by
  have hc : cdcnChk 169 212578448 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 169 212578448 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 169 (by norm_num) (((212578448 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (136342603 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c170 : cdCoreRS 170 + cdTail 170 ≤ cdD0 * IhatW 170 := by
  have hc : cdcnChk 170 210724526 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 170 210724526 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 170 (by norm_num) (((210724526 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (135941004 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c171 : cdCoreRS 171 + cdTail 171 ≤ cdD0 * IhatW 171 := by
  have hc : cdcnChk 171 208897643 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 171 208897643 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 171 (by norm_num) (((208897643 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (135542933 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c172 : cdCoreRS 172 + cdTail 172 ≤ cdD0 * IhatW 172 := by
  have hc : cdcnChk 172 207097250 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 172 207097250 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 172 (by norm_num) (((207097250 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (135148339 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c173 : cdCoreRS 173 + cdTail 173 ≤ cdD0 * IhatW 173 := by
  have hc : cdcnChk 173 205322809 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 173 205322809 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 173 (by norm_num) (((205322809 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (134757170 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c174 : cdCoreRS 174 + cdTail 174 ≤ cdD0 * IhatW 174 := by
  have hc : cdcnChk 174 203573800 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 174 203573800 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 174 (by norm_num) (((203573800 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (134369379 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c175 : cdCoreRS 175 + cdTail 175 ≤ cdD0 * IhatW 175 := by
  have hc : cdcnChk 175 201849712 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 175 201849712 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 175 (by norm_num) (((201849712 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (133984917 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c176 : cdCoreRS 176 + cdTail 176 ≤ cdD0 * IhatW 176 := by
  have hc : cdcnChk 176 200150050 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 176 200150050 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 176 (by norm_num) (((200150050 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (133603735 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c177 : cdCoreRS 177 + cdTail 177 ≤ cdD0 * IhatW 177 := by
  have hc : cdcnChk 177 198474332 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 177 198474332 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 177 (by norm_num) (((198474332 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (133225789 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c178 : cdCoreRS 178 + cdTail 178 ≤ cdD0 * IhatW 178 := by
  have hc : cdcnChk 178 196822086 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 178 196822086 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 178 (by norm_num) (((196822086 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (132851032 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c179 : cdCoreRS 179 + cdTail 179 ≤ cdD0 * IhatW 179 := by
  have hc : cdcnChk 179 195192854 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 179 195192854 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 179 (by norm_num) (((195192854 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (132479420 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c180 : cdCoreRS 180 + cdTail 180 ≤ cdD0 * IhatW 180 := by
  have hc : cdcnChk 180 193586187 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 180 193586187 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 180 (by norm_num) (((193586187 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (132110909 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c181 : cdCoreRS 181 + cdTail 181 ≤ cdD0 * IhatW 181 := by
  have hc : cdcnChk 181 192001650 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 181 192001650 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 181 (by norm_num) (((192001650 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (131745457 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c182 : cdCoreRS 182 + cdTail 182 ≤ cdD0 * IhatW 182 := by
  have hc : cdcnChk 182 190438817 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 182 190438817 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 182 (by norm_num) (((190438817 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (131383020 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c183 : cdCoreRS 183 + cdTail 183 ≤ cdD0 * IhatW 183 := by
  have hc : cdcnChk 183 188897273 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 183 188897273 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 183 (by norm_num) (((188897273 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (131023558 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c184 : cdCoreRS 184 + cdTail 184 ≤ cdD0 * IhatW 184 := by
  have hc : cdcnChk 184 187376613 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 184 187376613 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 184 (by norm_num) (((187376613 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (130667031 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c185 : cdCoreRS 185 + cdTail 185 ≤ cdD0 * IhatW 185 := by
  have hc : cdcnChk 185 185876441 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 185 185876441 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 185 (by norm_num) (((185876441 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (130313398 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c186 : cdCoreRS 186 + cdTail 186 ≤ cdD0 * IhatW 186 := by
  have hc : cdcnChk 186 184396373 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 186 184396373 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 186 (by norm_num) (((184396373 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (129962621 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c187 : cdCoreRS 187 + cdTail 187 ≤ cdD0 * IhatW 187 := by
  have hc : cdcnChk 187 182936033 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 187 182936033 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 187 (by norm_num) (((182936033 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (129614662 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c188 : cdCoreRS 188 + cdTail 188 ≤ cdD0 * IhatW 188 := by
  have hc : cdcnChk 188 181495052 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 188 181495052 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 188 (by norm_num) (((181495052 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (129269482 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c189 : cdCoreRS 189 + cdTail 189 ≤ cdD0 * IhatW 189 := by
  have hc : cdcnChk 189 180073073 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 189 180073073 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 189 (by norm_num) (((180073073 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (128927046 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c190 : cdCoreRS 190 + cdTail 190 ≤ cdD0 * IhatW 190 := by
  have hc : cdcnChk 190 178669745 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 190 178669745 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 190 (by norm_num) (((178669745 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (128587317 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c191 : cdCoreRS 191 + cdTail 191 ≤ cdD0 * IhatW 191 := by
  have hc : cdcnChk 191 177284728 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 191 177284728 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 191 (by norm_num) (((177284728 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (128250259 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c192 : cdCoreRS 192 + cdTail 192 ≤ cdD0 * IhatW 192 := by
  have hc : cdcnChk 192 175917686 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 192 175917686 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 192 (by norm_num) (((175917686 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (127915838 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c193 : cdCoreRS 193 + cdTail 193 ≤ cdD0 * IhatW 193 := by
  have hc : cdcnChk 193 174568296 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 193 174568296 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 193 (by norm_num) (((174568296 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (127584019 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c194 : cdCoreRS 194 + cdTail 194 ≤ cdD0 * IhatW 194 := by
  have hc : cdcnChk 194 173236237 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 194 173236237 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 194 (by norm_num) (((173236237 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (127254770 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c195 : cdCoreRS 195 + cdTail 195 ≤ cdD0 * IhatW 195 := by
  have hc : cdcnChk 195 171921199 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 195 171921199 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 195 (by norm_num) (((171921199 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (126928056 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c196 : cdCoreRS 196 + cdTail 196 ≤ cdD0 * IhatW 196 := by
  have hc : cdcnChk 196 170622879 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 196 170622879 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 196 (by norm_num) (((170622879 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (126603846 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c197 : cdCoreRS 197 + cdTail 197 ≤ cdD0 * IhatW 197 := by
  have hc : cdcnChk 197 169340980 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 197 169340980 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 197 (by norm_num) (((169340980 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (126282108 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c198 : cdCoreRS 198 + cdTail 198 ≤ cdD0 * IhatW 198 := by
  have hc : cdcnChk 198 168075210 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 198 168075210 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 198 (by norm_num) (((168075210 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (125962810 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c199 : cdCoreRS 199 + cdTail 199 ≤ cdD0 * IhatW 199 := by
  have hc : cdcnChk 199 166825288 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 199 166825288 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 199 (by norm_num) (((166825288 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (125645922 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c200 : cdCoreRS 200 + cdTail 200 ≤ cdD0 * IhatW 200 := by
  have hc : cdcnChk 200 165590935 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 200 165590935 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 200 (by norm_num) (((165590935 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (125331413 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

lemma cdcn_c201 : cdCoreRS 201 + cdTail 201 ≤ cdD0 * IhatW 201 := by
  have hc : cdcnChk 201 164371881 (10 ^ 12) = true := by decide +kernel
  have hq := cdcn_chk_sound 201 164371881 (10 ^ 12) (by norm_num) hc
  refine cdcn_leaf 201 (by norm_num) (((164371881 : ℕ)) / ((10 ^ 12 : ℕ) : ℝ)) (125019255 / 10 ^ 9) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16]
  norm_num

theorem cd_core_num_C : ∀ m ∈ Finset.Icc 81 201, cdCoreRS m + cdTail m ≤ cdD0 * IhatW m := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
  interval_cases m
  · exact cdcn_c81
  · exact cdcn_c82
  · exact cdcn_c83
  · exact cdcn_c84
  · exact cdcn_c85
  · exact cdcn_c86
  · exact cdcn_c87
  · exact cdcn_c88
  · exact cdcn_c89
  · exact cdcn_c90
  · exact cdcn_c91
  · exact cdcn_c92
  · exact cdcn_c93
  · exact cdcn_c94
  · exact cdcn_c95
  · exact cdcn_c96
  · exact cdcn_c97
  · exact cdcn_c98
  · exact cdcn_c99
  · exact cdcn_c100
  · exact cdcn_c101
  · exact cdcn_c102
  · exact cdcn_c103
  · exact cdcn_c104
  · exact cdcn_c105
  · exact cdcn_c106
  · exact cdcn_c107
  · exact cdcn_c108
  · exact cdcn_c109
  · exact cdcn_c110
  · exact cdcn_c111
  · exact cdcn_c112
  · exact cdcn_c113
  · exact cdcn_c114
  · exact cdcn_c115
  · exact cdcn_c116
  · exact cdcn_c117
  · exact cdcn_c118
  · exact cdcn_c119
  · exact cdcn_c120
  · exact cdcn_c121
  · exact cdcn_c122
  · exact cdcn_c123
  · exact cdcn_c124
  · exact cdcn_c125
  · exact cdcn_c126
  · exact cdcn_c127
  · exact cdcn_c128
  · exact cdcn_c129
  · exact cdcn_c130
  · exact cdcn_c131
  · exact cdcn_c132
  · exact cdcn_c133
  · exact cdcn_c134
  · exact cdcn_c135
  · exact cdcn_c136
  · exact cdcn_c137
  · exact cdcn_c138
  · exact cdcn_c139
  · exact cdcn_c140
  · exact cdcn_c141
  · exact cdcn_c142
  · exact cdcn_c143
  · exact cdcn_c144
  · exact cdcn_c145
  · exact cdcn_c146
  · exact cdcn_c147
  · exact cdcn_c148
  · exact cdcn_c149
  · exact cdcn_c150
  · exact cdcn_c151
  · exact cdcn_c152
  · exact cdcn_c153
  · exact cdcn_c154
  · exact cdcn_c155
  · exact cdcn_c156
  · exact cdcn_c157
  · exact cdcn_c158
  · exact cdcn_c159
  · exact cdcn_c160
  · exact cdcn_c161
  · exact cdcn_c162
  · exact cdcn_c163
  · exact cdcn_c164
  · exact cdcn_c165
  · exact cdcn_c166
  · exact cdcn_c167
  · exact cdcn_c168
  · exact cdcn_c169
  · exact cdcn_c170
  · exact cdcn_c171
  · exact cdcn_c172
  · exact cdcn_c173
  · exact cdcn_c174
  · exact cdcn_c175
  · exact cdcn_c176
  · exact cdcn_c177
  · exact cdcn_c178
  · exact cdcn_c179
  · exact cdcn_c180
  · exact cdcn_c181
  · exact cdcn_c182
  · exact cdcn_c183
  · exact cdcn_c184
  · exact cdcn_c185
  · exact cdcn_c186
  · exact cdcn_c187
  · exact cdcn_c188
  · exact cdcn_c189
  · exact cdcn_c190
  · exact cdcn_c191
  · exact cdcn_c192
  · exact cdcn_c193
  · exact cdcn_c194
  · exact cdcn_c195
  · exact cdcn_c196
  · exact cdcn_c197
  · exact cdcn_c198
  · exact cdcn_c199
  · exact cdcn_c200
  · exact cdcn_c201

end GwPaper.Cr

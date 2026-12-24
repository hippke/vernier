-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdCoreNumA: numeric leaf `cdCoreRS m + cdTail m ≤ cdD0 · IhatW m` for `10 ≤ m ≤ 20` (package; kernel)

Checked with mpmath, 50 digits (N = 500). Cm repair (2026-12-23): the
slack is `kapW m` (per-m table of `CrDefs`) and the tails use `cdX10 = 20`, `cdX16 = 1`; the side condition `hfin` of every
leaf m = 10..20 was re-checked in exact rationals (smallest slack 0.062 at m = 20).

Plan (this package also writes the checker reused by `CdCoreNumB`, `CdCoreNumC`).
1. Divide by `cdD0 > 0`: equivalent to `4π · Σ + cdTail m / cdD0 ≤ IhatW m`, `Σ = ∑_{k<500} h ((k+1)h)² cdP((kh)²)^m`.
2. Upper bound of `Σ` by a kernel checker in fixed point (GwQ5 `powUp` pattern, `GwQ5/Sound.lean`):
   `cdP((kh)²) = 1 - k²h² + (81/100) k⁴h⁴` is an exact rational (`h = 39/25000`); round it UP at scale `2^256`, raise to
   the `m`-th power with `powUp` (rounding up), multiply by `h ((k+1)h)²` (exact rational, rounded up), sum. Soundness
   lemma by induction as `GwQ5.powUp_sound`/`loop_sound`. One `decide +kernel` per `m` (≈ 500 · 10 big-number ops).
3. Lower bound of `IhatW m = κ (π/m)^{3/2} (1 + 3/(10m))`: `(π/m)^{3/2} = (π/m) · √(π/m)` (`Real.rpow_natCast`,
   `Real.sqrt_eq_rpow`, `Real.rpow_add`), `π > 3.14159265358979` (`Real.pi_gt_d20` or `pi_gt_3141592`), `√` lower bound
   by squaring a rational. Upper bounds `π < 3.14159265358980`, `√105 > 10.2469` for the left side (`10.2469² < 105`).
   The toolkit `GwPaper.Nv*` (interval evaluator with `pi`, `sqrt`, `rpow`) may be used once proved.
4. `fin_cases`/`interval_cases m` over the block, one kernel check per `m`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr


/-! ## Fixed-point checker for the Riemann sum -/

/-- Scale `2^256` of the fixed-point numbers. -/
@[irreducible] def cdnS : ℕ := Nat.pow 2 256
lemma cdnS_pos : 0 < cdnS := by unfold cdnS; exact Nat.pow_pos (by norm_num)

/-- `h² = cdnA / cdnB` with `h = rc/500 = 39/25000`. -/
def cdnA : ℕ := 1521
def cdnB : ℕ := 625000000
def cdnDp : ℕ := 100 * cdnB ^ 2

/-- Numerator of `cdP ((k h)²) = cdnPN k / cdnDp` (exact). -/
def cdnPN (k : ℕ) : ℕ := 100 * cdnB ^ 2 + 81 * k ^ 4 * cdnA ^ 2 - 100 * k ^ 2 * cdnA * cdnB

/-- Upper fixed-point value of `cdP ((k h)²)`. -/
def cdnPU (k : ℕ) : ℕ := cdnPN k * cdnS / cdnDp + 1

/-- `m`-th power with rounding up, `Y/S` an upper bound of the base. -/
def cdnPw (Y : ℕ) (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) cdnS (fun _ ih => Nat.succ (Nat.div (Nat.mul ih Y) cdnS)) m

/-- Upper fixed-point value of the `k`-th Riemann term `h ((k+1)h)² cdP((kh)²)^m`. -/
def cdnT (m k : ℕ) : ℕ := (k + 1) ^ 2 * 59319 * cdnPw (cdnPU k) m / 15625000000000 + 1

/-- Sum of the first `n` terms. -/
def cdnSum (m : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (cdnT m k)) n

/-- The kernel check: `Σ ≤ Num / Den`. -/
def cdnChk (m Num Den : ℕ) : Bool := Nat.ble (cdnSum m 500 * Den) (Num * cdnS)

/-! ## Soundness -/

lemma cdnPw_zero (Y : ℕ) : cdnPw Y 0 = cdnS := rfl
lemma cdnPw_succ (Y m : ℕ) : cdnPw Y (m + 1) = cdnPw Y m * Y / cdnS + 1 := rfl
lemma cdnSum_zero (m : ℕ) : cdnSum m 0 = 0 := rfl
lemma cdnSum_succ (m n : ℕ) : cdnSum m (n + 1) = cdnSum m n + cdnT m n := rfl

lemma cdn_le_div_succ (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma cdnPw_sound (Y : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ (Y : ℝ) / cdnS) :
    ∀ m : ℕ, y ^ m ≤ (cdnPw Y m : ℝ) / cdnS := by
  have hs : (0 : ℝ) < cdnS := by exact_mod_cast cdnS_pos
  intro m
  induction m with
  | zero => rw [cdnPw_zero]; simp; exact (div_self hs.ne').ge
  | succ m ih =>
    rw [cdnPw_succ, pow_succ]
    have h0 : (0 : ℝ) ≤ y ^ m := pow_nonneg hy0 m
    have h1 : y ^ m * y ≤ (cdnPw Y m : ℝ) / cdnS * ((Y : ℝ) / cdnS) :=
      mul_le_mul ih hy hy0 (le_trans h0 ih)
    have h2 : (cdnPw Y m : ℝ) / cdnS * ((Y : ℝ) / cdnS) = ((cdnPw Y m * Y : ℕ) : ℝ) / cdnS / cdnS := by
      push_cast; field_simp
    have h3 := cdn_le_div_succ (cdnPw Y m * Y) cdnS cdnS_pos
    calc y ^ m * y ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := div_le_div_of_nonneg_right h3 hs.le

/-- The real Riemann term. -/
def cdnTerm (m k : ℕ) : ℝ :=
  (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 * cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) ^ m

lemma cdn_P_eq (k : ℕ) (hk : k < 500) : cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) = (cdnPN k : ℝ) / cdnDp := by
  have hle : 100 * k ^ 2 * cdnA * cdnB ≤ 100 * cdnB ^ 2 + 81 * k ^ 4 * cdnA ^ 2 := by
    have h1 : k ^ 2 ≤ 250000 := by nlinarith
    have h2 : 100 * k ^ 2 * cdnA * cdnB ≤ 100 * 250000 * cdnA * cdnB := by gcongr
    have h3 : 100 * 250000 * cdnA * cdnB ≤ 100 * cdnB ^ 2 := by unfold cdnA cdnB; norm_num
    omega
  unfold cdnPN
  rw [Nat.cast_sub hle]
  unfold cdP cdQ cdRc cdNR cdnDp cdnA cdnB
  push_cast
  field_simp
  ring

lemma cdn_term_le (m k : ℕ) (hk : k < 500) : cdnTerm m k ≤ (cdnT m k : ℝ) / cdnS := by
  have hs : (0 : ℝ) < cdnS := by exact_mod_cast cdnS_pos
  have hP := cdn_P_eq k hk
  have hDp : (0 : ℝ) < cdnDp := by unfold cdnDp cdnB; norm_num
  have hP0 : (0 : ℝ) ≤ (cdnPN k : ℝ) / cdnDp := by positivity
  have hPle : (cdnPN k : ℝ) / cdnDp ≤ (cdnPU k : ℝ) / cdnS := by
    have h := cdn_le_div_succ (cdnPN k * cdnS) cdnDp (by unfold cdnDp cdnB; norm_num)
    unfold cdnPU
    rw [div_le_div_iff₀ hDp hs]
    have h' : ((cdnPN k * cdnS : ℕ) : ℝ) / cdnDp ≤ ((cdnPN k * cdnS / cdnDp + 1 : ℕ) : ℝ) := h
    rw [div_le_iff₀ hDp] at h'
    push_cast at h' ⊢
    linarith
  have hpow := cdnPw_sound (cdnPU k) _ hP0 hPle m
  unfold cdnTerm
  rw [hP]
  have e : (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 =
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 := by
    unfold cdRc cdNR; push_cast; ring
  rw [e]
  have h4 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdnPN k : ℝ) / cdnDp) ^ m ≤
      ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdnPw (cdnPU k) m : ℝ) / cdnS) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have h5 := cdn_le_div_succ ((k + 1) ^ 2 * 59319 * cdnPw (cdnPU k) m) 15625000000000 (by norm_num)
  have h6 : ((k + 1) ^ 2 * 59319 : ℝ) / 15625000000000 * ((cdnPw (cdnPU k) m : ℝ) / cdnS) =
      (((k + 1) ^ 2 * 59319 * cdnPw (cdnPU k) m : ℕ) : ℝ) / 15625000000000 / cdnS := by
    push_cast; field_simp
  calc _ ≤ _ := h4
    _ = _ := h6
    _ ≤ ((cdnT m k : ℕ) : ℝ) / cdnS := by
      apply div_le_div_of_nonneg_right _ hs.le
      unfold cdnT
      exact_mod_cast h5

lemma cdn_sum_sound (m : ℕ) : ∀ n ≤ 500, ∑ k ∈ Finset.range n, cdnTerm m k ≤ (cdnSum m n : ℝ) / cdnS := by
  have hs : (0 : ℝ) < cdnS := by exact_mod_cast cdnS_pos
  intro n
  induction n with
  | zero => intro _; simp [cdnSum_zero]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, cdnSum_succ]
    push_cast
    have := ih (by omega)
    have h2 := cdn_term_le m n (by omega)
    rw [add_div]
    linarith

lemma cdn_chk_sound (m Num Den : ℕ) (hDen : 0 < Den) (h : cdnChk m Num Den = true) :
    ∑ k ∈ Finset.range 500, cdnTerm m k ≤ (Num : ℝ) / Den := by
  have hs : (0 : ℝ) < cdnS := by exact_mod_cast cdnS_pos
  have hD : (0 : ℝ) < Den := by exact_mod_cast hDen
  have h1 : cdnSum m 500 * Den ≤ Num * cdnS := Nat.le_of_ble_eq_true h
  have h2 : ((cdnSum m 500 : ℕ) : ℝ) * Den ≤ (Num : ℝ) * cdnS := by exact_mod_cast h1
  refine le_trans (cdn_sum_sound m 500 le_rfl) ?_
  rw [div_le_div_iff₀ hs hD]
  linarith

/-! ## Real-number leaf -/

lemma cdn_leaf (m : ℕ) (hm : 10 ≤ m) (q s : ℝ)
    (hq : ∑ k ∈ Finset.range 500, cdnTerm m k ≤ q) (hs0 : 0 ≤ s)
    (hs : s ^ 2 * m ≤ 314159265358979 / 10 ^ 14) (hq0 : 0 ≤ q)
    (hfin : cdTail m ≤ 15 / 4 * (102469 / 10 ^ 4) *
      (kapW m * ((314159265358979 / 10 ^ 14) / m) * s * (1 + 3 / (10 * (m : ℝ))) -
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
  have hI : kapW m * (((314159265358979 / 10 ^ 14) / m) * s) *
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
    have hk : (0 : ℝ) ≤ kapW m := (kapW_pos m).le
    have hpm : (314159265358979 / 10 ^ 14 : ℝ) / m ≤ π / m := div_le_div_of_nonneg_right hpl.le hm0.le
    have h1 : ((314159265358979 / 10 ^ 14 : ℝ) / m) * s ≤ (π / m) * Real.sqrt (π / m) :=
      mul_le_mul hpm hss hs0 hx.le
    have h2 : (0 : ℝ) ≤ 1 + 3 / (10 * (m : ℝ)) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hk) le_rfl h2 (mul_nonneg hk (by positivity))
  have hbr : 4 * π * q ≤ 4 * (314159265358980 / 10 ^ 14) * q := by
    have := mul_le_mul_of_nonneg_right hpu.le hq0
    linarith
  -- combine
  have hbrk : (0 : ℝ) ≤ kapW m * ((314159265358979 / 10 ^ 14) / m) * s *
        (1 + 3 / (10 * (m : ℝ))) - 4 * (314159265358980 / 10 ^ 14) * q := by
    have ht : 0 ≤ cdTail m := by
      unfold cdTail cdShat cdX10 cdX16; split_ifs <;> positivity
    have : (0:ℝ) ≤ 15 / 4 * (102469 / 10 ^ 4) *
      (kapW m * ((314159265358979 / 10 ^ 14) / m) * s * (1 + 3 / (10 * (m : ℝ))) -
        4 * (314159265358980 / 10 ^ 14) * q) := le_trans ht hfin
    have hc : (0 : ℝ) < 15 / 4 * (102469 / 10 ^ 4) := by norm_num
    exact (mul_nonneg_iff_of_pos_left hc).1 this
  set B : ℝ := kapW m * ((314159265358979 / 10 ^ 14) / m) * s *
        (1 + 3 / (10 * (m : ℝ))) - 4 * (314159265358980 / 10 ^ 14) * q with hB
  have h1 : 15 / 4 * (102469 / 10 ^ 4) * B ≤ cdD0 * B := mul_le_mul_of_nonneg_right hD0 hbrk
  have h2 : cdD0 * (kapW m * (((314159265358979 / 10 ^ 14) / m) * s) *
      (1 + 3 / (10 * (m : ℝ)))) ≤ cdD0 * IhatW m := mul_le_mul_of_nonneg_left hI hD0pos.le
  have h3 : 4 * π * cdD0 * q ≤ cdD0 * (4 * (314159265358980 / 10 ^ 14) * q) := by
    have := mul_le_mul_of_nonneg_left hbr hD0pos.le
    linarith
  have h4 : cdD0 * (kapW m * (((314159265358979 / 10 ^ 14) / m) * s) *
      (1 + 3 / (10 * (m : ℝ)))) = cdD0 * B + cdD0 * (4 * (314159265358980 / 10 ^ 14) * q) := by
    rw [hB]; ring
  linarith


lemma cdn_m10 : cdCoreRS 10 + cdTail 10 ≤ cdD0 * IhatW 10 := by
  have hc : cdnChk 10 17625840 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 10 17625840 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 10 (by norm_num) ((17625840 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (5604991 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m11 : cdCoreRS 11 + cdTail 11 ≤ cdD0 * IhatW 11 := by
  have hc : cdnChk 11 15089722 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 11 15089722 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 11 (by norm_num) ((15089722 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (5344149 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m12 : cdCoreRS 12 + cdTail 12 ≤ cdD0 * IhatW 12 := by
  have hc : cdnChk 12 13057602 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 12 13057602 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 12 (by norm_num) ((13057602 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (5116633 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m13 : cdCoreRS 13 + cdTail 13 ≤ cdD0 * IhatW 13 := by
  have hc : cdnChk 13 11412978 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 13 11412978 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 13 (by norm_num) ((11412978 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4915902 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m14 : cdCoreRS 14 + cdTail 14 ≤ cdD0 * IhatW 14 := by
  have hc : cdnChk 14 10068576 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 14 10068576 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 14 (by norm_num) ((10068576 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4737082 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m15 : cdCoreRS 15 + cdTail 15 ≤ cdD0 * IhatW 15 := by
  have hc : cdnChk 15 8958650 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 15 8958650 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 15 (by norm_num) ((8958650 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4576456 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m16 : cdCoreRS 16 + cdTail 16 ≤ cdD0 * IhatW 16 := by
  have hc : cdnChk 16 8033370 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 16 8033370 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 16 (by norm_num) ((8033370 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4431134 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m17 : cdCoreRS 17 + cdTail 17 ≤ cdD0 * IhatW 17 := by
  have hc : cdnChk 17 7254734 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 17 7254734 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 17 (by norm_num) ((7254734 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4298832 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m18 : cdCoreRS 18 + cdTail 18 ≤ cdD0 * IhatW 18 := by
  have hc : cdnChk 18 6593564 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 18 6593564 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 18 (by norm_num) ((6593564 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4177713 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m19 : cdCoreRS 19 + cdTail 19 ≤ cdD0 * IhatW 19 := by
  have hc : cdnChk 19 6027303 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 19 6027303 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 19 (by norm_num) ((6027303 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (4066288 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

lemma cdn_m20 : cdCoreRS 20 + cdTail 20 ≤ cdD0 * IhatW 20 := by
  have hc : cdnChk 20 5538388 (10 ^ 9) = true := by decide +kernel
  have hq := cdn_chk_sound 20 5538388 (10 ^ 9) (by norm_num) hc
  refine cdn_leaf 20 (by norm_num) ((5538388 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) (3963327 / 10 ^ 7) hq (by norm_num)
    (by norm_num) (by positivity) ?_
  simp only [cdTail, cdShat, cdX10, cdX16, kapW]
  norm_num

theorem cd_core_num_A : ∀ m ∈ Finset.Icc 10 20, cdCoreRS m + cdTail m ≤ cdD0 * IhatW m := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
  interval_cases m
  · exact cdn_m10
  · exact cdn_m11
  · exact cdn_m12
  · exact cdn_m13
  · exact cdn_m14
  · exact cdn_m15
  · exact cdn_m16
  · exact cdn_m17
  · exact cdn_m18
  · exact cdn_m19
  · exact cdn_m20

end GwPaper.Cr

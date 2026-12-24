-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxAsympPar

/-!
# Yx: the gate count is `2^q (|Bc| + 32 n log n)` for large `m` (package)

For `a ≥ 0`, `0 < Δ₀ ≤ 1`, `0 < ε ≤ 1` and the parameters of `YxAsympPar` with `r = ywR m`: for all large `m`, every
threshold `T ≤ R + 1` and every `|Bc| = sB`: `yxCost m q S R T r sB ≤ 2^q (sB + 32 n log n)`. (Numerically the
per-copy cost is `≤ 21 n log n` from `m = 10³` on for the parameter sets checked numerically.)

Proof plan. `K = S³ R ≤ 2^q` (`yx_par_q`). `yxCost = K (sB + n rotCost r + 2n(q+4)) + S³(2RT + 3) + 1`
`≤ 2^q (sB + n (9r + 22 + 2q + 8)) + K (2(R+1)) + 3 S³ + 1 ≤ 2^q (sB + n(9r + 2q + 31))` once `2R + 6 ≤ n`
(`R ≤ C λ^{3a}` polylog, as in `YxAsympErr`; `S³ ≤ K`). Then `9 r + 2 q + 31 ≤ 32 λ` (`λ = log n`) for large `m`:
`r = ⌈log₂ n⌉ + 1 ≤ λ / log 2 + 2 ≤ 1.45 λ + 2` (`Real.log_two_gt_d9`, `Nat.ceil_lt_add_one`, `Real.logb`), and
`q ≤ log₂ (2 S³ R) = O(log λ) ≤ λ` (`yx_par_q`, `Nat.clog` vs `Real.logb`; `Real.log_le_sub_one_of_pos`-type growth).
Casts: `Nat.cast_le`, `push_cast`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yxac_H_nonneg (a : ℝ) (m : ℕ) (ha : 0 ≤ a) : 0 ≤ yoH a m := by
  unfold yoH
  apply Real.rpow_nonneg
  by_cases hm : 1 ≤ m
  · apply Real.log_nonneg
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact one_le_pow₀ this
  · have : m = 0 := by omega
    subst this
    simp

private lemma yxac_growth {a Δ₀ c : ℝ} (hΔ0 : 0 < Δ₀) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in Filter.atTop, c * (4 * yoH a m / Δ₀ + 2) ≤ (m : ℝ) := by
  set A : ℝ := c * 4 * (3 : ℝ) ^ a / Δ₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set δ : ℝ := 1 / (2 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hAδ : A * δ ≤ 1 / 2 := by
    rw [hδ, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ a ≤ δ * x := by
    have := (isLittleO_log_rpow_rpow_atTop (s := 1) a one_pos).bound hδ0
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h0 : 0 ≤ Real.log x ^ a := Real.rpow_nonneg (Real.log_nonneg hx1) _
    rw [Real.rpow_one, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)] at hx
    exact hx
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  filter_upwards [h2, Filter.eventually_ge_atTop (⌈4 * c⌉₊ + 1)] with m hm hm1
  have hm1' : (4 * c : ℝ) ≤ m := by
    have : (⌈4 * c⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈4 * c⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans this
  have hmpos : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmpos
  have hyo : yoH a m = (3 : ℝ) ^ a * Real.log (m : ℝ) ^ a := by
    unfold yoH
    rw [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.mul_rpow (by norm_num) hlog0]
  have : c * (4 * yoH a m / Δ₀ + 2) = A * Real.log (m : ℝ) ^ a + 2 * c := by
    rw [hyo, hA]; field_simp
  rw [this]
  have hmm : A * Real.log (m : ℝ) ^ a ≤ A * (δ * m) := mul_le_mul_of_nonneg_left hm hA0
  have : A * (δ * m) ≤ 1 / 2 * m := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAδ (by linarith)
  linarith

theorem yx_asymp_cost {a Δ₀ ε : ℝ} (ha : 0 ≤ a) (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T sB : ℕ, T ≤ yxRr Δ₀ ε (yxS Δ₀ a m) + 1 →
      (yxCost m (yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m))) (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) T (ywR m) sB : ℝ) ≤
        2 ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) *
          ((sB : ℝ) + 32 * (m : ℝ) ^ 3 * Real.log ((m : ℝ) ^ 3)) := by
  set c : ℝ := 16 / (ε * Δ₀ ^ 2) + 8 / Δ₀ + 2 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : 2 ≤ c := by
    have : 0 ≤ 16 / (ε * Δ₀ ^ 2) + 8 / Δ₀ := by positivity
    linarith
  set c3 : ℝ := 2 * c + 6 with hc3
  have hev := yxac_growth (a := a) (c := c3) hΔ0 (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M1, hM1⟩ := hev
  refine ⟨max M1 (max 6 ⌈2 * c⌉₊), ?_⟩
  intro m hm T sB hT
  have hmM1 : M1 ≤ m := (le_max_left _ _).trans hm
  have hm6 : 6 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm2c : 2 * c ≤ (m : ℝ) := by
    have : ⌈2 * c⌉₊ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hmR6 : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hgrow := hM1 m hmM1
  obtain ⟨hS1, hR1, hR8, hR16⟩ := yx_par_basic ha hΔ0 hΔ1 hε hε1 m
  obtain ⟨hK1, hK2⟩ := yx_par_q _ _ hS1 hR1
  set S := yxS Δ₀ a m with hSdef
  set R := yxRr Δ₀ ε S with hRdef
  set q := yxQ S R with hqdef
  have hS1r : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hH0 : 0 ≤ yoH a m := yxac_H_nonneg a m ha
  have hSle : (S : ℝ) ≤ 4 * yoH a m / Δ₀ + 2 := by
    have h1 : (⌈4 * yoH a m / Δ₀⌉₊ : ℝ) < 4 * yoH a m / Δ₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have : (S : ℝ) = ⌈4 * yoH a m / Δ₀⌉₊ + 1 := by rw [hSdef]; unfold yxS; push_cast; rfl
    linarith
  have hRle : (R : ℝ) ≤ c * (S : ℝ) ^ 3 := by
    have h1 : (⌈16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)⌉₊ : ℝ) < 16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (⌈8 / Δ₀⌉₊ : ℝ) < 8 / Δ₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (R : ℝ) = ⌈16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)⌉₊ + ⌈8 / Δ₀⌉₊ := by
      rw [hRdef]; unfold yxRr; push_cast; rfl
    have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hS1r
    have h4 : 16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) = 16 / (ε * Δ₀ ^ 2) * (S : ℝ) ^ 3 := by ring
    have h5 : 0 ≤ 16 / (ε * Δ₀ ^ 2) := by positivity
    have h6 : 0 ≤ 8 / Δ₀ := by positivity
    rw [hc]
    nlinarith
  -- c3 * S ≤ m
  have hc3S : c3 * (S : ℝ) ≤ m := by
    calc c3 * (S : ℝ) ≤ c3 * (4 * yoH a m / Δ₀ + 2) := mul_le_mul_of_nonneg_left hSle (by positivity)
      _ ≤ m := hgrow
  have hc31 : 1 ≤ c3 := by rw [hc3]; linarith
  have hSm : (S : ℝ) ≤ m := by nlinarith
  have hc3S3 : c3 * (S : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by
    have h0 : 0 ≤ c3 * (S : ℝ) := by positivity
    have := pow_le_pow_left₀ h0 hc3S 3
    have h1 : c3 * (S : ℝ) ^ 3 ≤ (c3 * S) ^ 3 := by
      rw [mul_pow]
      have : 1 ≤ c3 ^ 2 := by nlinarith
      have : 0 ≤ (S : ℝ) ^ 3 := by positivity
      nlinarith [mul_pow c3 (S : ℝ) 3, pow_pos (by linarith : (0:ℝ) < c3) 3]
    linarith
  have h2R6 : 2 * (R : ℝ) + 6 ≤ (m : ℝ) ^ 3 := by
    have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hS1r
    have : 2 * (R : ℝ) + 6 ≤ c3 * (S : ℝ) ^ 3 := by rw [hc3]; nlinarith
    linarith
  -- bound on q
  have hq2 : (2 : ℝ) ^ q ≤ 2 * ((S : ℝ) ^ 3 * R) := by exact_mod_cast hK2
  have hq7 : (2 : ℝ) ^ q ≤ (m : ℝ) ^ 7 := by
    have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hS1r
    have h1 : 2 * ((S : ℝ) ^ 3 * R) ≤ 2 * c * (S : ℝ) ^ 6 := by
      have : (S : ℝ) ^ 3 * R ≤ (S : ℝ) ^ 3 * (c * (S : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hRle (by positivity)
      nlinarith
    have h2 : (S : ℝ) ^ 6 ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hSm 6
    have h3 : 2 * c * (S : ℝ) ^ 6 ≤ 2 * c * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 2 * c * (m : ℝ) ^ 6 ≤ (m : ℝ) * (m : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_right hm2c (by positivity)
    nlinarith
  have hl2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogm : (1.38 : ℝ) ≤ Real.log (m : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log m := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  set lam := Real.log ((m : ℝ) ^ 3) with hlam
  have hlam3 : lam = 3 * Real.log m := by rw [hlam, Real.log_pow]; norm_num
  have hqlog : (q : ℝ) * Real.log 2 ≤ 7 * Real.log m := by
    have : Real.log ((2 : ℝ) ^ q) ≤ Real.log ((m : ℝ) ^ 7) :=
      Real.log_le_log (by positivity) hq7
    rwa [Real.log_pow, Real.log_pow, show ((7 : ℕ) : ℝ) = 7 by norm_num] at this
  have hq_le : 2 * (q : ℝ) ≤ 6.8 * lam := by
    have hl2p : 0 < Real.log 2 := by linarith
    have hlam0 : 0 ≤ lam := by rw [hlam3]; linarith
    refine le_of_mul_le_mul_right ?_ hl2p
    have e1 : 2 * (q : ℝ) * Real.log 2 ≤ 14 / 3 * lam := by rw [hlam3]; linarith
    have e2 : 14 / 3 * lam ≤ 6.8 * lam * Real.log 2 := by
      have : (14 / 3 : ℝ) ≤ 6.8 * Real.log 2 := by linarith
      calc 14 / 3 * lam ≤ (6.8 * Real.log 2) * lam := mul_le_mul_of_nonneg_right this hlam0
        _ = _ := by ring
    linarith
  have hr : (ywR m : ℝ) ≤ 1.4427 * lam + 2 := by
    have h1 : (⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ : ℝ) < Real.logb 2 ((m : ℝ) ^ 3) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (one_le_pow₀ (by linarith)))
    have h2 : (ywR m : ℝ) = ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ + 1 := by unfold ywR; push_cast; rfl
    have h3 : Real.logb 2 ((m : ℝ) ^ 3) = lam / Real.log 2 := rfl
    have hlam0 : 0 ≤ lam := by rw [hlam3]; linarith
    have h4 : lam / Real.log 2 ≤ 1.4427 * lam := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ 1.4427 * Real.log 2 := by linarith
      calc lam = 1 * lam := by ring
        _ ≤ (1.4427 * Real.log 2) * lam := mul_le_mul_of_nonneg_right this hlam0
        _ = _ := by ring
    linarith
  have hF1 : 9 * (ywR m : ℝ) + 2 * q + 31 ≤ 32 * lam := by
    have : (4.14 : ℝ) ≤ lam := by rw [hlam3]; linarith
    linarith
  -- assemble
  have hTr : (T : ℝ) ≤ R + 1 := by exact_mod_cast hT
  have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hS1r
  have htail : (S : ℝ) ^ 3 * (2 * R * T + 3) + 1 ≤ (S : ℝ) ^ 3 * R * (2 * R + 6) := by
    have h1 : (S : ℝ) ^ 3 * (2 * R * T + 3) ≤ (S : ℝ) ^ 3 * (2 * R * (R + 1) + 3) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hTr (by positivity : (0 : ℝ) ≤ 2 * R)]) (by positivity)
    have h2 : (S : ℝ) ^ 3 * 1 ≤ (S : ℝ) ^ 3 * R := mul_le_mul_of_nonneg_left hR1r (by positivity)
    clear_value S R q
    generalize (S : ℝ) ^ 3 = s at *
    linarith
  have hKn : (S : ℝ) ^ 3 * R * (2 * R + 6) ≤ (S : ℝ) ^ 3 * R * (m : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left h2R6 (by positivity)
  have hK2r : (S : ℝ) ^ 3 * R ≤ 2 ^ q := by exact_mod_cast hK1
  have hsB : (0 : ℝ) ≤ sB := by positivity
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hcost : (yxCost m q S R T (ywR m) sB : ℝ) =
      (S : ℝ) ^ 3 * R * (sB + (m : ℝ) ^ 3 * (9 * (ywR m : ℝ) + 22) + 2 * (m : ℝ) ^ 3 * (q + 4)) +
        (S : ℝ) ^ 3 * (2 * R * T + 3) + 1 := by
    unfold yxCost rotCost; push_cast; ring
  rw [hcost]
  have hK0 : (0 : ℝ) ≤ (S : ℝ) ^ 3 * R := by positivity
  have hmain : (S : ℝ) ^ 3 * R * (sB + (m : ℝ) ^ 3 * (9 * (ywR m : ℝ) + 22) + 2 * (m : ℝ) ^ 3 * (q + 4)) +
        (S : ℝ) ^ 3 * R * (m : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 * R * (sB + 32 * (m : ℝ) ^ 3 * lam) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hK0
    have : (m : ℝ) ^ 3 * (9 * (ywR m : ℝ) + 2 * q + 31) ≤ (m : ℝ) ^ 3 * (32 * lam) :=
      mul_le_mul_of_nonneg_left hF1 hn
    linarith only [this]
  have hfin : (S : ℝ) ^ 3 * R * (sB + 32 * (m : ℝ) ^ 3 * lam) ≤ 2 ^ q * (sB + 32 * (m : ℝ) ^ 3 * lam) := by
    apply mul_le_mul_of_nonneg_right hK2r
    have : 0 ≤ lam := by rw [hlam3]; linarith
    positivity
  linarith

end GwPaper.Yw

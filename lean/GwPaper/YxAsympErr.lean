-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxAsympPar

/-!
# Yx: the errors vanish and the number of copies is polylogarithmic (package)

For `a ≥ 0`, `0 < Δ₀ ≤ 1`, `0 < ε ≤ 1`, with `S, R, q` as in `YxAsympPar`, `h = (log n)^a`, `r = ywR m`
(`= ⌈log₂ n⌉ + 1`): for all large `m`: `h ≥ 1`; `2^q ≤ 52 · 6⁶/(εΔ₀⁸) · (log n)^{6a}`; the amplitude condition
`√2 2^q h ≤ √n/2`; `R ≤ n`; and `yxErr m q S R r h ≤ ε/2`.

Proof plan. `λ = log n = 3 log m → ∞` (`Real.tendsto_log_atTop`). `h = λ^a ≥ 1` once `λ ≥ 1` (`Real.one_le_rpow`).
`S ≤ 4h/Δ₀ + 2 ≤ 6h/Δ₀` (`Nat.ceil_lt_add_one`, `h ≥ 1 ≥ Δ₀`); `R ≤ 16 S³/(εΔ₀²) + 1 + 8/Δ₀ + 1 ≤ 26 S³/(εΔ₀²)`
(`S ≥ 1`, `ε, Δ₀ ≤ 1`); `2^q ≤ 2 S³ R ≤ 52 S⁶/(εΔ₀²) ≤ 52·6⁶ h⁶/(εΔ₀⁸)` (`yx_par_q`), and `h⁶ = λ^{6a}`
(`Real.rpow_natCast`, `← Real.rpow_mul`). Hence `2^q h ≤ C λ^{7a}`, `R ≤ C λ^{3a}` with `C` depending on `ε, Δ₀`.
Polylog versus powers: `λ^c / m^{1/2} → 0` for every `c` (`isLittleO_log_rpow_rpow_atTop` composed with `m ↦ m³`, or
`Real.tendsto_pow_log_div_mul_add_atTop`); take `M` beyond all thresholds (`Filter.eventually_atTop`, `Filter.Eventually.and`).
Errors: `hS = √2 2^q h`; `yoChirpErr2 m hS`: `π²/108 · hS⁶/m⁶ → 0`; `yxThinErr m q hS`: `2 hS⁴/(n 4^q) = 8 · 4^q h⁴/n → 0`;
rotations: `4^r ≥ 4 n²` (`Nat.le_ceil`, `Real.rpow_logb`), so the rotation exponent is `≤ 32 h²/n² + 16 h⁴/n`, and
`K · ½√(e^x - 1) ≤ K √x` for `x ≤ 1` (`Real.abs_exp_sub_one_le`), `K² x → 0` (`K = S³R ≤ 2^q`). The function
`½√(e^x - 1)` is monotone and `→ 0` as `x → 0⁺`; each of the three terms `≤ ε/6`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_ae_eventually (a : ℝ) (ha : 0 ≤ a) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m ∧ 1 ≤ yoH a m ∧ yoH a m ^ k ≤ δ * (m : ℝ) ^ 3 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ (a * k) ≤ δ * x := by
    have := (isLittleO_log_rpow_rpow_atTop (a * k) one_pos).bound hδ
    filter_upwards [this, Filter.eventually_gt_atTop 0] with x hx hx0
    have h2 := (le_abs_self _).trans hx
    simpa [Real.rpow_one, abs_of_pos hx0] using h2
  have hT : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 3) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := hT.eventually h1
  have h3 := hT.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  have h4 := (Filter.eventually_ge_atTop 1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ m)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (h2.and (h3.and h4))
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hM m hm
  refine ⟨hC, ?_, ?_⟩
  · unfold yoH; exact Real.one_le_rpow hB ha
  · have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
    have : yoH a m ^ k = Real.log ((m : ℝ) ^ 3) ^ (a * k) := by
      unfold yoH; rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    rw [this]; exact hA

private lemma yx_ae_half (x η : ℝ) (hx : 0 ≤ x) (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) (h : x ≤ 2 * η ^ 2) :
    1 / 2 * Real.sqrt (Real.exp x - 1) ≤ η := by
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx]; nlinarith
  have hexp := Real.abs_exp_sub_one_le hx1
  rw [abs_of_nonneg hx] at hexp
  have h2 : Real.exp x - 1 ≤ (2 * η) ^ 2 := by
    have := (le_abs_self _).trans hexp
    nlinarith
  have := Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  linarith

private lemma yx_ae_S {Δ₀ p : ℝ} (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (hp : 1 ≤ p) :
    ((⌈4 * p / Δ₀⌉₊ + 1 : ℕ) : ℝ) ≤ 6 * p / Δ₀ := by
  have h0 : 0 ≤ 4 * p / Δ₀ := by positivity
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : (1 : ℝ) ≤ p / Δ₀ := by
    rw [le_div_iff₀ hΔ0]; linarith
  have h3 : 6 * p / Δ₀ = 6 * (p / Δ₀) := by ring
  have h4 : 4 * p / Δ₀ = 4 * (p / Δ₀) := by ring
  push_cast
  linarith

private lemma yx_ae_R {Δ₀ ε : ℝ} (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (S : ℕ)
    (hS : 1 ≤ S) : (yxRr Δ₀ ε S : ℝ) ≤ 26 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) := by
  have he : 0 < ε * Δ₀ ^ 2 := by positivity
  have he1 : ε * Δ₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg Δ₀]
  have heD : ε * Δ₀ ^ 2 ≤ Δ₀ := by nlinarith [sq_nonneg Δ₀]
  have hT : (1 : ℝ) ≤ (S : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    exact one_le_pow₀ this
  have hTe : 1 ≤ (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) := by
    rw [le_div_iff₀ he]; linarith
  have h8 : 8 / Δ₀ ≤ 8 * ((S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) := by
    have : 8 / Δ₀ ≤ 8 / (ε * Δ₀ ^ 2) := div_le_div_of_nonneg_left (by norm_num) he heD
    have h2 : 8 / (ε * Δ₀ ^ 2) ≤ 8 * ((S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) he.le
    linarith
  have c1 := Nat.ceil_lt_add_one (show 0 ≤ 16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) by positivity)
  have c2 := Nat.ceil_lt_add_one (show 0 ≤ 8 / Δ₀ by positivity)
  have e1 : 16 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) = 16 * ((S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) := by ring
  have e2 : 26 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2) = 26 * ((S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) := by ring
  unfold yxRr
  push_cast
  linarith

private lemma yx_ae_two {Δ₀ ε p : ℝ} (hΔ0 : 0 < Δ₀) (hε : 0 < ε) (S R : ℕ) (hS1 : 1 ≤ S) (hR1 : 1 ≤ R)
    (hSd : (S : ℝ) ≤ 6 * p / Δ₀) (hRd : (R : ℝ) ≤ 26 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) :
    (2 : ℝ) ^ yxQ S R ≤ 52 * 6 ^ 6 / (ε * Δ₀ ^ 8) * p ^ 6 := by
  have hq := (yx_par_q S R hS1 hR1).2
  have hq' : (2 : ℝ) ^ yxQ S R ≤ 2 * ((S : ℝ) ^ 3 * R) := by exact_mod_cast hq
  have he : 0 < ε * Δ₀ ^ 2 := by positivity
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hT0 : (0 : ℝ) ≤ (S : ℝ) ^ 3 := by positivity
  have h1 : (S : ℝ) ^ 3 * R ≤ (S : ℝ) ^ 3 * (26 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) :=
    mul_le_mul_of_nonneg_left hRd hT0
  have h2 : (S : ℝ) ^ 6 ≤ (6 * p / Δ₀) ^ 6 := pow_le_pow_left₀ hS0 hSd 6
  have h3 : (S : ℝ) ^ 3 * (26 * (S : ℝ) ^ 3 / (ε * Δ₀ ^ 2)) = 26 * (S : ℝ) ^ 6 / (ε * Δ₀ ^ 2) := by
    ring
  have h4 : 26 * (S : ℝ) ^ 6 / (ε * Δ₀ ^ 2) ≤ 26 * (6 * p / Δ₀) ^ 6 / (ε * Δ₀ ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) he.le
  have h5 : 2 * (26 * (6 * p / Δ₀) ^ 6 / (ε * Δ₀ ^ 2)) = 52 * 6 ^ 6 / (ε * Δ₀ ^ 8) * p ^ 6 := by
    field_simp
    ring
  linarith

private lemma yx_ae_four (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ 3 ≤ 4 ^ ywR m := by
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have h1 : Real.logb 2 ((m : ℝ) ^ 3) ≤ ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ := Nat.le_ceil _
  have h2 : (m : ℝ) ^ 3 = (2 : ℝ) ^ Real.logb 2 ((m : ℝ) ^ 3) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hN).symm
  have h3 : (2 : ℝ) ^ Real.logb 2 ((m : ℝ) ^ 3) ≤ (2 : ℝ) ^ (⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h3
  have h4 : (m : ℝ) ^ 3 ≤ 2 ^ ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ := h2.trans_le h3
  have h5 : (1 : ℝ) ≤ 2 ^ ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ := one_le_pow₀ (by norm_num)
  have h6 : (4 : ℝ) ^ ywR m = (2 * 2 ^ ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊) ^ 2 := by
    unfold ywR
    generalize ⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ = c
    rw [pow_succ, mul_pow, ← pow_mul, mul_comm c 2, pow_mul]
    norm_num
    ring
  rw [h6]
  nlinarith

private lemma yx_ae_errbd {m q S R r : ℕ} {p C ε : ℝ} (hp : 1 ≤ p) (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK1 : (1 : ℝ) ≤ ((S ^ 3 * R : ℕ) : ℝ)) (hKt : ((S ^ 3 * R : ℕ) : ℝ) ≤ 2 ^ q)
    (ht : (2 : ℝ) ^ q ≤ C * p ^ 6) (hN : 1 ≤ (m : ℝ) ^ 3) (hr : (m : ℝ) ^ 3 ≤ 4 ^ r)
    (hδ : p ^ 42 ≤ ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3) :
    yxErr m q S R r p ≤ ε / 2 := by
  set N : ℝ := (m : ℝ) ^ 3 with hNdef
  set K : ℝ := ((S ^ 3 * R : ℕ) : ℝ) with hKdef
  set t : ℝ := 2 ^ q with htdef
  have hN0 : 0 < N := by linarith
  have hp0 : 0 < p := by linarith
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by positivity
  have hK0 : 0 < K := by linarith
  set D : ℝ := ε ^ 2 / (3000 * C ^ 6) with hD
  have hD0 : 0 < D := by positivity
  have hCD : C ^ 6 * D = ε ^ 2 / 3000 := by rw [hD]; field_simp
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hC2 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hC2D : C ^ 2 * D ≤ ε ^ 2 / 3000 := by
    have : C ^ 2 * D ≤ C ^ 6 * D := mul_le_mul_of_nonneg_right hC2 hD0.le
    linarith
  have hpk : ∀ k : ℕ, k ≤ 42 → p ^ k ≤ D * N := fun k hk =>
    (pow_le_pow_right₀ hp hk).trans (by linarith)
  have h6 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm6 : (m : ℝ) ^ 6 = N ^ 2 := by rw [hNdef]; ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 / 108 ≤ 1 / 10 := by
    have := Real.pi_pos
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  -- the three error terms
  have hη : (0 : ℝ) ≤ ε / 6 := by positivity
  have hη2 : ε / 6 ≤ 1 / 2 := by linarith
  have hSle : Real.sqrt 2 * t * p ≤ Real.sqrt 2 * (C * p ^ 6) * p := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    gcongr
  have e1 : yoChirpErr2 m (Real.sqrt 2 * t * p) ≤ ε / 6 := by
    unfold yoChirpErr2
    apply yx_ae_half _ _ (by positivity) hη hη2
    rw [hm6, div_le_iff₀ (by positivity)]
    have hh6 : (Real.sqrt 2 * t * p) ^ 6 ≤ 8 * C ^ 6 * p ^ 42 := by
      calc (Real.sqrt 2 * t * p) ^ 6 ≤ (Real.sqrt 2 * (C * p ^ 6) * p) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hSle 6
        _ = ((Real.sqrt 2) ^ 2) ^ 3 * C ^ 6 * p ^ 42 := by ring
        _ = 8 * C ^ 6 * p ^ 42 := by rw [h6]; norm_num
    have h42 := hpk 42 le_rfl
    have : C ^ 6 * p ^ 42 ≤ C ^ 6 * (D * N) := mul_le_mul_of_nonneg_left h42 (by positivity)
    have hNN : N ≤ N ^ 2 := by nlinarith
    have hh : C ^ 6 * (D * N) = ε ^ 2 / 3000 * N := by rw [← mul_assoc, hCD]
    have := mul_le_mul_of_nonneg_left hh6 (show 0 ≤ Real.pi ^ 2 / 108 by positivity)
    have h7 : Real.pi ^ 2 / 108 * (8 * C ^ 6 * p ^ 42) ≤ 1 / 10 * (8 * C ^ 6 * p ^ 42) :=
      mul_le_mul_of_nonneg_right hpi2 (by positivity)
    have h8 : 0 ≤ ε ^ 2 := by positivity
    nlinarith
  have e2 : yxThinErr m q (Real.sqrt 2 * t * p) ≤ ε / 6 := by
    unfold yxThinErr
    apply yx_ae_half _ _ (by positivity) hη hη2
    rw [div_le_iff₀ (by positivity)]
    have h4q : (4 : ℝ) ^ q = t ^ 2 := by rw [htdef, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4q]
    have hh4 : (Real.sqrt 2 * t * p) ^ 4 = 4 * t ^ 4 * p ^ 4 := by
      have : (Real.sqrt 2 * t * p) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 * t ^ 4 * p ^ 4 := by ring
      rw [this, h6]; norm_num
    rw [hh4]
    have ht2 : t ^ 2 ≤ C ^ 2 * p ^ 12 := by
      calc t ^ 2 ≤ (C * p ^ 6) ^ 2 := pow_le_pow_left₀ ht0.le ht 2
        _ = C ^ 2 * p ^ 12 := by ring
    have h16 := hpk 16 (by norm_num)
    have h1 : t ^ 2 * p ^ 4 ≤ C ^ 2 * p ^ 16 := by
      calc t ^ 2 * p ^ 4 ≤ C ^ 2 * p ^ 12 * p ^ 4 := mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = C ^ 2 * p ^ 16 := by ring
    have h2 : C ^ 2 * p ^ 16 ≤ C ^ 2 * (D * N) := mul_le_mul_of_nonneg_left h16 (by positivity)
    have h3 : C ^ 2 * (D * N) ≤ ε ^ 2 / 3000 * N := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC2D hN0.le
    have h8 : 0 ≤ ε ^ 2 := by positivity
    have hT2 : 0 < t ^ 2 := by positivity
    have : 2 * (4 * t ^ 4 * p ^ 4) = 8 * (t ^ 2 * p ^ 4) * t ^ 2 := by ring
    rw [this]
    have hh : 8 * (t ^ 2 * p ^ 4) ≤ 2 * (ε / 6) ^ 2 * N := by nlinarith
    calc 8 * (t ^ 2 * p ^ 4) * t ^ 2 ≤ 2 * (ε / 6) ^ 2 * N * t ^ 2 :=
          mul_le_mul_of_nonneg_right hh hT2.le
      _ = _ := by ring
  have e3 : K * ywChirpErrRot m (Real.sqrt 2 * p) r ≤ ε / 6 := by
    unfold ywChirpErrRot
    have hKη : ε / (6 * K) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hx : 64 / 4 ^ r * (Real.sqrt 2 * p) ^ 2 + 4 * (Real.sqrt 2 * p) ^ 4 / N ≤ 2 * (ε / (6 * K)) ^ 2 := by
      have hh2 : (Real.sqrt 2 * p) ^ 2 = 2 * p ^ 2 := by rw [mul_pow, h6]
      have hh4 : (Real.sqrt 2 * p) ^ 4 = 4 * p ^ 4 := by
        have : (Real.sqrt 2 * p) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 * p ^ 4 := by ring
        rw [this, h6]; norm_num
      rw [hh2, hh4]
      have hr0 : 0 < (4 : ℝ) ^ r := by positivity
      have a1 : 64 / 4 ^ r * (2 * p ^ 2) ≤ 128 * p ^ 4 / N := by
        have : 64 / 4 ^ r * (2 * p ^ 2) = 128 * p ^ 2 / 4 ^ r := by ring
        rw [this, div_le_div_iff₀ hr0 hN0]
        have hp2 : p ^ 2 ≤ p ^ 4 := pow_le_pow_right₀ hp (by norm_num)
        have hp20 : 0 ≤ p ^ 2 := by positivity
        nlinarith
      have a2 : 4 * (4 * p ^ 4) / N = 16 * p ^ 4 / N := by ring
      have a3 : 128 * p ^ 4 / N + 16 * p ^ 4 / N = 144 * p ^ 4 / N := by ring
      have a4 : 144 * p ^ 4 / N ≤ 2 * (ε / (6 * K)) ^ 2 := by
        have : 2 * (ε / (6 * K)) ^ 2 = ε ^ 2 / (18 * K ^ 2) := by field_simp; ring
        rw [this, div_le_div_iff₀ hN0 (by positivity)]
        have hK2 : K ^ 2 ≤ C ^ 2 * p ^ 12 := by
          calc K ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hK0.le hKt 2
            _ ≤ (C * p ^ 6) ^ 2 := pow_le_pow_left₀ ht0.le ht 2
            _ = C ^ 2 * p ^ 12 := by ring
        have h16 := hpk 16 (by norm_num)
        have h1 : p ^ 4 * K ^ 2 ≤ C ^ 2 * p ^ 16 := by
          calc p ^ 4 * K ^ 2 ≤ p ^ 4 * (C ^ 2 * p ^ 12) := mul_le_mul_of_nonneg_left hK2 (by positivity)
            _ = C ^ 2 * p ^ 16 := by ring
        have h2 : C ^ 2 * p ^ 16 ≤ C ^ 2 * (D * N) := mul_le_mul_of_nonneg_left h16 (by positivity)
        have h3 : C ^ 2 * (D * N) ≤ ε ^ 2 / 3000 * N := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC2D hN0.le
        nlinarith
      linarith
    have := yx_ae_half _ _ (by positivity) (by positivity) hKη hx
    calc K * (1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * (Real.sqrt 2 * p) ^ 2 + 4 * (Real.sqrt 2 * p) ^ 4 / N) - 1))
        ≤ K * (ε / (6 * K)) := mul_le_mul_of_nonneg_left this hK0.le
      _ = ε / 6 := by field_simp
  unfold yxErr
  linarith

theorem yx_asymp_err {a Δ₀ ε : ℝ} (ha : 0 ≤ a) (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      1 ≤ yoH a m ∧
      (2 : ℝ) ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) ≤
        52 * 6 ^ 6 / (ε * Δ₀ ^ 8) * Real.log ((m : ℝ) ^ 3) ^ (6 * a) ∧
      Real.sqrt 2 * 2 ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) * yoH a m ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 ∧
      yxRr Δ₀ ε (yxS Δ₀ a m) ≤ m ^ 3 ∧
      yxErr m (yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m))) (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) (ywR m) (yoH a m) ≤
        ε / 2 := by
  set C : ℝ := 52 * 6 ^ 6 / (ε * Δ₀ ^ 8) with hCdef
  have hC1 : 1 ≤ C := by
    rw [hCdef, le_div_iff₀ (by positivity)]
    have : ε * Δ₀ ^ 8 ≤ 1 := by
      have : Δ₀ ^ 8 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
      nlinarith
    norm_num; linarith
  obtain ⟨M, hM⟩ := yx_ae_eventually a ha 42 (show 0 < ε ^ 2 / (3000 * C ^ 6) by positivity)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hm1, hp, hpδ⟩ := hM m hm
  have hbasic := yx_par_basic ha hΔ0 hΔ1 hε hε1 m
  obtain ⟨hS1, hR1, -, -⟩ := hbasic
  have hSd : ((yxS Δ₀ a m : ℕ) : ℝ) ≤ 6 * yoH a m / Δ₀ := by
    have := yx_ae_S hΔ0 hΔ1 hp
    exact this
  have hRd := yx_ae_R hΔ0 hΔ1 hε hε1 (yxS Δ₀ a m) hS1
  have ht := yx_ae_two hΔ0 hε _ _ hS1 hR1 hSd hRd
  have hqq := (yx_par_q _ _ hS1 hR1).1
  have hKt : (((yxS Δ₀ a m) ^ 3 * yxRr Δ₀ ε (yxS Δ₀ a m) : ℕ) : ℝ) ≤ 2 ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) := by
    exact_mod_cast hqq
  have hK1 : (1 : ℝ) ≤ (((yxS Δ₀ a m) ^ 3 * yxRr Δ₀ ε (yxS Δ₀ a m) : ℕ) : ℝ) := by
    have : 1 ≤ (yxS Δ₀ a m) ^ 3 * yxRr Δ₀ ε (yxS Δ₀ a m) := Nat.mul_pos (pow_pos hS1 3) hR1
    exact_mod_cast this
  have hN : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact one_le_pow₀ this
  have hp6 : yoH a m ^ 6 = Real.log ((m : ℝ) ^ 3) ^ (6 * a) := by
    have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by
      apply Real.log_nonneg; exact hN
    unfold yoH
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1; push_cast; ring
  have hCD : C * (ε ^ 2 / (3000 * C ^ 6)) ≤ 1 := by
    have h1 : C ≤ C ^ 6 := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ 6 := pow_le_pow_right₀ hC1 (by norm_num)
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hC0 : 0 < C := by linarith
    rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  have hDN : yoH a m ^ 6 ≤ ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3 :=
    (pow_le_pow_right₀ hp (by norm_num : 6 ≤ 42)).trans hpδ
  have hCp6 : C * yoH a m ^ 6 ≤ (m : ℝ) ^ 3 := by
    calc C * yoH a m ^ 6 ≤ C * (ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hDN (by linarith)
      _ = (C * (ε ^ 2 / (3000 * C ^ 6))) * (m : ℝ) ^ 3 := by ring
      _ ≤ 1 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hCD (by linarith)
      _ = _ := one_mul _
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [hp6] at ht; exact ht
  · have hp0 : 0 < yoH a m := by linarith
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hH : Real.sqrt 2 * 2 ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) * yoH a m ≤
        Real.sqrt 2 * (C * yoH a m ^ 6) * yoH a m := by
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have ht' : (2 : ℝ) ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) ≤ C * yoH a m ^ 6 := ht
      gcongr
    have hsq : (2 * (Real.sqrt 2 * (C * yoH a m ^ 6) * yoH a m)) ^ 2 ≤ (m : ℝ) ^ 3 := by
      have e : (2 * (Real.sqrt 2 * (C * yoH a m ^ 6) * yoH a m)) ^ 2 = 8 * C ^ 2 * yoH a m ^ 14 := by
        have : (2 * (Real.sqrt 2 * (C * yoH a m ^ 6) * yoH a m)) ^ 2 =
            4 * (Real.sqrt 2) ^ 2 * C ^ 2 * yoH a m ^ 14 := by ring
        rw [this, h2]; ring
      rw [e]
      have h14 : yoH a m ^ 14 ≤ ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3 :=
        (pow_le_pow_right₀ hp (by norm_num : 14 ≤ 42)).trans hpδ
      have hC2 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC1 (by norm_num)
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hC0 : 0 < C := by linarith
      have : 8 * C ^ 2 * yoH a m ^ 14 ≤ 8 * C ^ 2 * (ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h14 (by positivity)
      have h3 : 8 * C ^ 2 * (ε ^ 2 / (3000 * C ^ 6)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]
        nlinarith
      calc 8 * C ^ 2 * yoH a m ^ 14 ≤ 8 * C ^ 2 * (ε ^ 2 / (3000 * C ^ 6) * (m : ℝ) ^ 3) := this
        _ = (8 * C ^ 2 * (ε ^ 2 / (3000 * C ^ 6))) * (m : ℝ) ^ 3 := by ring
        _ ≤ 1 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = _ := one_mul _
    have h3 := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    linarith
  · have hle : yxRr Δ₀ ε (yxS Δ₀ a m) ≤ (yxS Δ₀ a m) ^ 3 * yxRr Δ₀ ε (yxS Δ₀ a m) :=
      Nat.le_mul_of_pos_left _ (pow_pos hS1 3)
    have h1 : (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) ≤ (m : ℝ) ^ 3 := by
      have : (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) ≤ (((yxS Δ₀ a m) ^ 3 * yxRr Δ₀ ε (yxS Δ₀ a m) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have ht' : (2 : ℝ) ^ yxQ (yxS Δ₀ a m) (yxRr Δ₀ ε (yxS Δ₀ a m)) ≤ C * yoH a m ^ 6 := ht
      linarith
    exact_mod_cast h1
  · exact yx_ae_errbd hp hC1 hε hε1 hK1 hKt ht hN (yx_ae_four m hm1) hpδ

end GwPaper.Yw

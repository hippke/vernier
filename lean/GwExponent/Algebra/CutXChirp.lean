-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutXGen
import GwExponent.Algebra.CutXRatio
import GwExponent.Algebra.CutChirp

/-!
# CANCEL.md Lemma X for the Boolean chirp, explicit constant (package `CutXChirp`)

For `a`, `b` homogeneous of degrees `d_a`, `d_b` (any variables), `j + 2t = d_a + d_b`,
`|d_a - d_b| + 18 ≤ j` and `(d_a + d_b)² ≤ n = m³`:
`E_θ |[ab]_j(μ_θ)| ≤ (1 + 729 Cbox8) · 12^{d_a + d_b} · √λ_j / n · ‖a‖ ‖b‖`
(the notes' `C_2^{d_a+d_b} √λ_j ‖a‖ ‖b‖ / n`, with `C_2 = 12 (1 + C_0)`, `C_0 = 729 Cbox8`).

Proof plan.
1. `lemmaX_gen` with `β = h²/m³` (`chirp_abs_le`: `μ² ≤ h²/m³`), `H = h²` (`chirp_normSq`),
   `Kf u = 729 Cbox8 (h²)^u / (m³)²` (`chirp_frame_geom`, `(m³)² = m⁶`).
2. Termwise: if `t + v > min(d_a, d_b)` a binomial vanishes (`Nat.choose_eq_zero_of_lt`); otherwise
   `x_ratio` (with `n = m³`, `j ≤ (d_a+d_b)² ≤ m³` since `1 ≤ j ≤ d_a + d_b`), and
   `C(t+v,t) √(C(d_a,w) C(d_b,w)) ≤ 2^w 2^{(d_a+d_b)/2} ≤ 2^{d_a+d_b}` (`Nat.choose_le_two_pow`,
   `w ≤ (d_a+d_b)/2`).
3. Sum over `v ∈ range (d+1)`, `d = d_a + d_b`: total `≤ (1 + C0) (d+1) d² 2^d 2^{d/2} ρ_j` with `j ≤ d`;
   arithmetic lemma `(d+1) d² 2^{3d/2} ≤ 12^d` (induction on `d` or `(d+1)d² ≤ 4^d` and
   `2^{3/2} · 4 ≤ 12`; work with `√(2^d)` to avoid real exponents).
4. `ρ_j = |h|^j / (m⁶ √(j!)) = √(lamJ m h j) / m³` (unfold `lamJ`; `Real.sqrt_div'`, `Real.sqrt_sq`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `√λ_j / m³ = |h|^j / (m⁶ √(j!))`, the square-root form of the constant `ρ_j`. -/
private lemma cxc_lamJ_sqrt (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j : ℕ) :
    Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3 =
      |h| ^ j / (((m : ℝ) ^ 3) ^ 2 * Real.sqrt (j.factorial : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hab : (|h| ^ j) ^ 2 = h ^ (2 * j) := by
    rw [← pow_mul, show j * 2 = 2 * j by ring, pow_mul, sq_abs, pow_mul]
  have hlam : lamJ m h j = (|h| ^ j / ((m : ℝ) ^ 3 * Real.sqrt (j.factorial : ℝ))) ^ 2 := by
    unfold lamJ
    rw [div_pow, mul_pow, Real.sq_sqrt hf.le, hab]
    field_simp
  rw [hlam, Real.sqrt_sq (by positivity)]
  field_simp

/-- `(d+1) d² ≤ 4^d` for natural numbers. -/
private lemma cxc_four_pow (d : ℕ) : (d + 1) * d ^ 2 ≤ 4 ^ d := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · have h1 : (k + 2) * (k + 1) ≤ 4 * k ^ 2 := by nlinarith
      calc (k + 1 + 1) * (k + 1) ^ 2 = (k + 1) * ((k + 2) * (k + 1)) := by ring
        _ ≤ (k + 1) * (4 * k ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 4 * ((k + 1) * k ^ 2) := by ring
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (k + 1) := by ring

/-- Real arithmetic: `(d+1) d² √(2^d) 2^d ≤ 12^d`. -/
private lemma cxc_arith (d : ℕ) :
    ((d : ℝ) + 1) * (d : ℝ) ^ 2 * Real.sqrt (2 ^ d) * 2 ^ d ≤ 12 ^ d := by
  have hnat : ((d : ℝ) + 1) * (d : ℝ) ^ 2 ≤ 4 ^ d := by
    exact_mod_cast cxc_four_pow d
  have hs0 : 0 ≤ Real.sqrt (2 ^ d : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 ^ d : ℝ) ^ 2 = 2 ^ d := Real.sq_sqrt (by positivity)
  have hy : (0 : ℝ) ≤ (3 / 2) ^ d := by positivity
  have hsle : Real.sqrt (2 ^ d : ℝ) ≤ (3 / 2) ^ d := by
    have h1 : (2 : ℝ) ^ d ≤ ((3 / 2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
      gcongr
      norm_num
    nlinarith
  have h8 : (4 : ℝ) ^ d * 2 ^ d = 8 ^ d := by
    rw [← mul_pow]; norm_num
  have h12 : (8 : ℝ) ^ d * (3 / 2) ^ d = 12 ^ d := by
    rw [← mul_pow]; norm_num
  calc ((d : ℝ) + 1) * (d : ℝ) ^ 2 * Real.sqrt (2 ^ d) * 2 ^ d
      ≤ 4 ^ d * Real.sqrt (2 ^ d) * 2 ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnat hs0) (by positivity)
    _ = 8 ^ d * Real.sqrt (2 ^ d) := by rw [← h8]; ring
    _ ≤ 8 ^ d * (3 / 2) ^ d := mul_le_mul_of_nonneg_left hsle (by positivity)
    _ = 12 ^ d := h12

/-- Binomial part of the cut term: `C(w,t) √(C(d_a,w) C(d_b,w)) ≤ 2^{d_a+d_b}` for `w = t+v`. -/
private lemma cxc_binom (t v da db : ℕ) (hwa : t + v ≤ da) (hwb : t + v ≤ db) :
    ((t + v).choose t : ℝ) * Real.sqrt ((da.choose (t + v) : ℝ) * (db.choose (t + v) : ℝ)) ≤
      2 ^ (da + db) := by
  have hc1 : ((t + v).choose t : ℝ) ≤ 2 ^ (t + v) := by
    exact_mod_cast Nat.choose_le_two_pow (t + v) t
  have hc2 : (da.choose (t + v) : ℝ) * (db.choose (t + v) : ℝ) ≤ 2 ^ (da + db) := by
    have h1 : (da.choose (t + v) : ℝ) ≤ 2 ^ da := by
      exact_mod_cast Nat.choose_le_two_pow da (t + v)
    have h2 : (db.choose (t + v) : ℝ) ≤ 2 ^ db := by
      exact_mod_cast Nat.choose_le_two_pow db (t + v)
    calc (da.choose (t + v) : ℝ) * (db.choose (t + v) : ℝ) ≤ 2 ^ da * 2 ^ db :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ (da + db) := by ring
  have e : ((2 : ℝ) ^ (t + v)) ^ 2 ≤ 2 ^ (da + db) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw : (2 : ℝ) ^ (t + v) ≤ Real.sqrt (2 ^ (da + db)) := by
    calc (2 : ℝ) ^ (t + v) = Real.sqrt (((2 : ℝ) ^ (t + v)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 ^ (da + db)) := Real.sqrt_le_sqrt e
  calc ((t + v).choose t : ℝ) * Real.sqrt ((da.choose (t + v) : ℝ) * (db.choose (t + v) : ℝ))
      ≤ Real.sqrt (2 ^ (da + db)) * Real.sqrt (2 ^ (da + db)) :=
        mul_le_mul (hc1.trans hw) (Real.sqrt_le_sqrt hc2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = 2 ^ (da + db) := Real.mul_self_sqrt (by positivity)

theorem lemmaX_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (a b : (CIdx m → Bool) → ℝ) {da db j t : ℕ}
    (ha : Homog a da) (hb : Homog b db) (hj : j + 2 * t = da + db) (hg1 : da + 18 ≤ db + j)
    (hg2 : db + 18 ≤ da + j) (hn : ((da + db : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) :
    eθ (fun θ => |degPart (fun x => a x * b x) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (da + db) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (degNormSq a da) * Real.sqrt (degNormSq b db) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  -- the chirp means: `μ² ≤ h²/m³`, `∑ μ² = h²`, frame bounds from `chirp_frame_geom`
  have hβ : ∀ (θ : Label m) (l : CIdx m), chirpMean m h θ l ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    intro θ l
    have h1 := chirp_abs_le m hm h θ l
    have h2 : chirpMean m h θ l ^ 2 ≤ (|h| / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 := by
      rw [← sq_abs (chirpMean m h θ l)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [div_pow, sq_abs, Real.sq_sqrt hn0.le] at h2
  have hH : ∀ θ : Label m, ∑ l, chirpMean m h θ l ^ 2 ≤ h ^ 2 :=
    fun θ => (chirp_normSq m hm h θ).le
  have hn3 : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
  have hK : ∀ u : ℕ, 8 ≤ u →
      FrameBound (chirpMean m h) u (729 * (Cbox8 : ℝ) * (h ^ 2) ^ u / ((m : ℝ) ^ 3) ^ 2) := by
    intro u hu
    rw [hn3]
    exact chirp_frame_geom m hm h u hu
  have hK0 : ∀ u : ℕ, 0 ≤ 729 * (Cbox8 : ℝ) * (h ^ 2) ^ u / ((m : ℝ) ^ 3) ^ 2 :=
    fun u => by positivity
  have hgen := lemmaX_gen (chirpMean m h) a b ha hb hj (β := h ^ 2 / (m : ℝ) ^ 3) (H := h ^ 2)
    (by positivity) hβ hH (fun u => 729 * (Cbox8 : ℝ) * (h ^ 2) ^ u / ((m : ℝ) ^ 3) ^ 2) hK0 hK
  -- index facts for the termwise bound
  have hjd : j ≤ da + db := by omega
  have hjsq : j ≤ (da + db) * (da + db) := le_trans hjd (Nat.le_mul_self _)
  have hjn : (j : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h1 : (j : ℝ) ≤ ((da + db : ℕ) : ℝ) * ((da + db : ℕ) : ℝ) := by exact_mod_cast hjsq
    exact le_trans h1 (by rw [← pow_two]; exact hn)
  have hjR : (j : ℝ) ≤ ((da + db : ℕ) : ℝ) := by exact_mod_cast hjd
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  refine le_trans hgen ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  rw [cxc_lamJ_sqrt m hm h j]
  -- every term is at most the common bound `B`, and there are `d + 1` terms
  refine le_trans (Finset.sum_le_card_nsmul _ _
    ((1 + 729 * (Cbox8 : ℝ)) * ((da + db : ℕ) : ℝ) ^ 2 * Real.sqrt (2 ^ (da + db)) *
      (|h| ^ j / (((m : ℝ) ^ 3) ^ 2 * Real.sqrt (j.factorial : ℝ))) * 2 ^ (da + db))
    (fun v _ => ?_)) ?_
  · by_cases hwab : t + v ≤ da ∧ t + v ≤ db
    · obtain ⟨hwa, hwb⟩ := hwab
      have hx := x_ratio (C0 := 729 * (Cbox8 : ℝ)) (h := h) (n := (m : ℝ) ^ 3) hC0 hn1 hj
        hwa hwb hg1 hg2 hjn
      have hb := cxc_binom t v da db hwa hwb
      have hmul := mul_le_mul hx hb (by positivity) (by positivity)
      refine le_trans (le_of_eq (by ring)) (le_trans hmul ?_)
      have hj2 : (j : ℝ) ^ 2 ≤ ((da + db : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjR 2
      have hs : Real.sqrt (2 ^ j) ≤ Real.sqrt (2 ^ (da + db)) :=
        Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hjd)
      gcongr
    · have h0 : da.choose (t + v) = 0 ∨ db.choose (t + v) = 0 := by
        by_cases h1 : t + v ≤ da
        · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
        · exact Or.inl (Nat.choose_eq_zero_of_lt (by omega))
      rcases h0 with h0 | h0 <;> simp [h0] <;> positivity
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    have harith := cxc_arith (da + db)
    have hcoef : (0 : ℝ) ≤ (1 + 729 * (Cbox8 : ℝ)) *
        (|h| ^ j / (((m : ℝ) ^ 3) ^ 2 * Real.sqrt (j.factorial : ℝ))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left harith hcoef]

end GwExponent.Algebra

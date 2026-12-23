-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellTwoPass
import GwExponent.Algebra.NuSketchChirpCore

/-!
# Two passes in two arbitrary orders on the Boolean chirp (package `CellChirp`, CELL.md Cor 6.2)

Source: CELL.md Cor 6.2 (exclusion of the central window, chunks of `ℓ` coordinates, remainder hypothesis
`ρ ≤ 2^{-S-(s+kS)/2} Δ/(8k)`, conclusion `s + S ≥ c Δ⁸ n/h¹⁰`). No hypothesis on the chirp.

* `cell_two_pass_chirp`: `n = m³`, `0 < Δ ≤ 1`, `h ≥ 1`, `h²/n ≤ Δ²/288`; rows (pass-1 chunks) and columns (pass-2
  blocks) of at most `ℓ` coordinates with `ℓ h⁴ ≤ Δ² n/3600`; every pass-1 chunk map (any start state) has a
  cell-rectangle partition with `NI` atoms and remainders of injective norm `≤ ρ`, where
  `K ρ |St| √(NI |St|^{sw+1}) ≤ Δ/8` (`sw = switches col order₂`); acceptance gap `≥ Δ`. Then
  `rereadC (2Δ/3) · n/h⁶ ≤ K log₂ NI + (sw + 1) log₂ |St|`.
* `cell_two_pass_chirp_k`: if moreover `K ≤ k` and `sw + 1 ≤ k`, then `rereadC (2Δ/3) · n/h⁶ ≤ k (log₂ NI + log₂ |St|)`.
  With `ℓ = ⌊Δ² n/(3600 h⁴)⌋` and chunked orders `k ≤ 2n/ℓ + 1 = O(h⁴/Δ²)` this is the notes' `s + S ≥ c Δ⁸ n/h¹⁰`
  (`rereadC (2Δ/3) ≍ Δ⁶`), and the remainder hypothesis is the notes' `ρ ≤ 2^{-S-(s+kS)/2} Δ/(8k)` with `NI = 2^s`.

Proof plan. `Δ' = 2Δ/3`, `w' = min (Δ'²/128) (1/2)/h²`, `μ = zeroMean m h w' ∅`. (1) `chirp_zero_close` with `C = ∅`:
the chirp and zeroed mixture expectations of `M.acc` differ by `≤ √(2(2 n w' + 1) h²/n) ≤ √(6Δ²/288) < Δ/6`, so the
zeroed gap is `≥ 5Δ/6`. (2) `cell_two_pass_hyb` with `μ = zeroMean` (`abs_zeroMean_le`, `hβ`), `w = 1`
(`sq_zeroMean_le`, `hrowℓ`, `ℓ h²/n ≤ 1` as in `nsc_ell_beta`): remainder `≤ (Δ/8)(1 + e^{1/2})/2 ≤ 3Δ/16`
(`Real.exp_le_...`: `e^{1/2} ≤ 2` from `Real.exp_one_lt_d9` and `Real.exp_half`-squared, or `Real.add_one_le_exp` on the
inverse), so the coin average of the zeroed gaps of `G u ∘ H u` is `≥ 5Δ/6 - 3Δ/16 ≥ Δ/2 = 3Δ'/4`.
(3) `cell_exists_ge_avg`: one coin `u` has zeroed gap `≥ 3Δ'/4`. (4) `nus_chirp_rect_core` with `Δ'`, `blk = col`, `ℓ`,
`C = ∅`, `H u`, `G u` (`hβ`: `h²/n ≤ Δ'²/128 = Δ²/288`; `hℓh`: `ℓ h⁴ ≤ Δ'²/1600 n = Δ² n/3600`). (5)
`Fintype.card ((Fin K → Fin NI) × (Fin (sw+1) → St)) = NI^K |St|^{sw+1}`, `Real.logb_mul`, `Real.logb_pow`
(`NI ≥ 1`: a partition `Fin NI`-valued exists; `|St| ≥ 1`: `M.init`). `Nonempty κ` from `col (0, 0)`.
`cell_two_pass_chirp_k`: `Real.logb_nonneg` and monotonicity.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Acceptance indicators of a two-pass machine lie in `[0, 1]`. -/
private lemma cc_acc_mem (m : ℕ) {St : Type*} {K : ℕ} (M : TwoPass (CIdx m) St K) (x : CIdx m → Bool) :
    0 ≤ M.acc x ∧ M.acc x ≤ 1 := by
  unfold TwoPass.acc
  split_ifs <;> norm_num

/-- `e^{1/2} ≤ 2`, from `e < 2.7182818286` and `(e^{1/2})² = e`. -/
private lemma cc_exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (1 / 2)
  nlinarith

/-- `log₂ n ≥ 0` for every natural number `n` (`log₂ 0 = 0`). -/
private lemma cc_logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h0)

theorem cell_two_pass_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 288) {St κ : Type*} [Fintype St] [DecidableEq St] [Fintype κ]
    [DecidableEq κ] {K NI : ℕ} (M : TwoPass (CIdx m) St K) (row : CIdx m → Option (Fin K))
    (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b) (col : CIdx m → κ) (ℓ : ℕ)
    (hrowℓ : ∀ b, (univ.filter (fun j => row j = some b)).card ≤ ℓ)
    (hcolℓ : ∀ c, (univ.filter (fun j => col j = c)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 3600 * (m : ℝ) ^ 3) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hI : ∀ b σ, ∃ I : (CIdx m → Bool) → Fin NI, CellPartition (univ.filter (fun j => row j = some b)) col I ∧
      ∀ a, InjBound (univ.filter (fun j => row j = some b)) col (cellRem I (M.chunkMap b σ) a) ρ)
    (hρ : (K : ℝ) * ρ * Fintype.card St *
      Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) ≤ Δ / 8)
    (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) :
    rereadC (2 * Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤
      K * Real.logb 2 NI + (switches col M.order₂ + 1 : ℕ) * Real.logb 2 (Fintype.card St) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hh0 : (0 : ℝ) < h := by linarith
  have hh0' : h ≠ 0 := hh0.ne'
  have hn0 : (m : ℝ) ^ 3 ≠ 0 := hn.ne'
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  have : Nonempty κ := ⟨col (⟨⟨0, pow_pos hm0 3⟩, 0⟩)⟩
  have : Nonempty (Label m) := ⟨(⟨0, hm0⟩, ⟨0, pow_pos hm0 2⟩, ⟨0, pow_pos hm0 3⟩)⟩
  set c : ℝ := min ((2 * Δ / 3) ^ 2 / 128) (1 / 2) with hcdef
  have hc0 : 0 < c := by
    rw [hcdef]; exact lt_min (div_pos (pow_pos (by linarith) 2) (by norm_num)) (by norm_num)
  have hcle : c ≤ Δ ^ 2 / 288 := by
    rw [hcdef]; exact (min_le_left _ _).trans (le_of_eq (by ring))
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := by linarith
  have hβ' : h ^ 2 / (m : ℝ) ^ 3 ≤ (2 * Δ / 3) ^ 2 / 128 := by
    have e : (2 * Δ / 3) ^ 2 / 128 = Δ ^ 2 / 288 := by ring
    rw [e]; exact hβ
  have hℓh' : (ℓ : ℝ) * h ^ 4 ≤ (2 * Δ / 3) ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    have e : (2 * Δ / 3) ^ 2 / 1600 = Δ ^ 2 / 3600 := by ring
    rw [e]; exact hℓh
  -- step 1: the zeroed chirp gap is at least `5Δ/6`
  have hsqrt : Real.sqrt ((((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (c / h ^ 2)) + 1)) *
      (h ^ 2 / (m : ℝ) ^ 3)) ≤ Δ / 6 := by
    have hX : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (c / h ^ 2)) + 1)) *
        (h ^ 2 / (m : ℝ) ^ 3) = 4 * c + 2 * (h ^ 2 / (m : ℝ) ^ 3) := by
      rw [Finset.card_empty]
      field_simp
      ring
    have key : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (c / h ^ 2)) + 1)) *
        (h ^ 2 / (m : ℝ) ^ 3) ≤ (Δ / 6) ^ 2 := by
      rw [hX]
      have e : (Δ / 6) ^ 2 = Δ ^ 2 / 36 := by ring
      rw [e]
      nlinarith [sq_nonneg Δ]
    calc _ ≤ Real.sqrt ((Δ / 6) ^ 2) := Real.sqrt_le_sqrt key
      _ = Δ / 6 := Real.sqrt_sq (by linarith)
  have hZ : 5 * Δ / 6 ≤ mixExpect (zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m))) M.acc -
      expect nullLaw M.acc := by
    have hcc := chirp_zero_close m hm h hβ4 (div_pos hc0 (pow_pos hh0 2)) (∅ : Finset (CIdx m)) M.acc
      (cc_acc_mem m M)
    have habs := (abs_le.mp (hcc.trans hsqrt)).2
    linarith [hgap]
  -- step 2: the coin average of the rectangle gaps is at least `Δ/2`
  have hμ : ∀ (θ : Label m) (j : CIdx m), |zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)) θ j| ≤ 1 :=
    fun θ j => (abs_zeroMean_le m h _ _ θ j hβ4).trans (by norm_num)
  have hℓ2 : (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1 := by
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have hh1 : 1 ≤ h ^ 2 := by nlinarith
    have hh2 : h ^ 2 ≤ h ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)]
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hh2 hℓ0, mul_le_mul_of_nonneg_right hΔ2 hn.le]
  have hw : ∀ (θ : Label m) (b : Fin K),
      ∑ j ∈ univ.filter (fun j => row j = some b), zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)) θ j ^ 2 ≤ 1 := by
    intro θ b
    calc ∑ j ∈ univ.filter (fun j => row j = some b), zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)) θ j ^ 2
        ≤ ∑ j ∈ univ.filter (fun j => row j = some b), h ^ 2 / (m : ℝ) ^ 3 :=
          Finset.sum_le_sum fun j _ => sq_zeroMean_le m h _ _ θ j
      _ = ((univ.filter (fun j => row j = some b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hrowℓ b) (by positivity)
      _ ≤ 1 := hℓ2
  obtain ⟨U, hUf, W, H, G, hW0, hW1, hH, hG, hbound⟩ :=
    cell_two_pass_hyb M row hrow col ρ hρ0 hI (zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m))) hμ 1 hw
  have hR0 : 0 ≤ (K : ℝ) * ρ * (Fintype.card St : ℝ) *
      Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hρ0) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hrem : (K : ℝ) * (1 / 2 * ρ * (Fintype.card St : ℝ) *
      Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) * (1 + Real.exp (1 / 2))) ≤
      3 * Δ / 16 := by
    have he := cc_exp_half_le
    have e1 : (K : ℝ) * (1 / 2 * ρ * (Fintype.card St : ℝ) *
        Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) * (1 + Real.exp (1 / 2))) =
        (1 + Real.exp (1 / 2)) / 2 * ((K : ℝ) * ρ * (Fintype.card St : ℝ) *
          Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1))) := by
      ring
    rw [e1]
    calc (1 + Real.exp (1 / 2)) / 2 * ((K : ℝ) * ρ * (Fintype.card St : ℝ) *
          Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)))
        ≤ 3 / 2 * ((K : ℝ) * ρ * (Fintype.card St : ℝ) *
          Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hR0
      _ ≤ 3 / 2 * (Δ / 8) := mul_le_mul_of_nonneg_left hρ (by norm_num)
      _ = 3 * Δ / 16 := by ring
  have hS : Δ / 2 ≤ ∑ u, W u * (mixExpect (zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)))
      (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x))) := by
    have habs := (abs_le.mp (hbound.trans hrem)).2
    linarith [hZ]
  -- step 3: one coin has a rectangle gap of at least `3Δ'/4 = Δ/2`
  obtain ⟨u, hu⟩ := cell_exists_ge_avg W hW0 hW1 (fun u => mixExpect (zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)))
    (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x)))
  have hgapu : 3 * (2 * Δ / 3) / 4 ≤ mixExpect (zeroMean m h (c / h ^ 2) (∅ : Finset (CIdx m)))
      (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x)) := by
    have e : 3 * (2 * Δ / 3) / 4 = Δ / 2 := by ring
    rw [e]
    exact le_trans hS hu
  -- step 4: the rectangle core bound for the chosen coin
  have hcore := nus_chirp_rect_core (Δ := 2 * Δ / 3) (by linarith) (by linarith) m hm h hh hβ'
    (∅ : Finset (CIdx m)) col ℓ hcolℓ hℓh' (H u) (hH u) (G u) (hG u) hgapu
  -- step 5: the cardinality of the transcript space
  have : Nonempty ((Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St)) := ⟨H u (fun _ => false)⟩
  have hcardeq : (Fintype.card ((Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St)) : ℝ) =
      (NI : ℝ) ^ K * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hcardpos : (0 : ℝ) < (Fintype.card ((Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [hcardeq] at hcardpos
  have hA : (NI : ℝ) ^ K ≠ 0 := left_ne_zero_of_mul hcardpos.ne'
  have hB : (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1) ≠ 0 := right_ne_zero_of_mul hcardpos.ne'
  have hlog : Real.logb 2 (Fintype.card ((Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St)) : ℝ) =
      K * Real.logb 2 NI + (switches col M.order₂ + 1 : ℕ) * Real.logb 2 (Fintype.card St) := by
    rw [hcardeq, Real.logb_mul hA hB, Real.logb_pow, Real.logb_pow]
  rw [hlog] at hcore
  exact hcore

theorem cell_two_pass_chirp_k {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 288) {St κ : Type*} [Fintype St] [DecidableEq St] [Fintype κ]
    [DecidableEq κ] {K NI : ℕ} (M : TwoPass (CIdx m) St K) (row : CIdx m → Option (Fin K))
    (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b) (col : CIdx m → κ) (ℓ : ℕ)
    (hrowℓ : ∀ b, (univ.filter (fun j => row j = some b)).card ≤ ℓ)
    (hcolℓ : ∀ c, (univ.filter (fun j => col j = c)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 3600 * (m : ℝ) ^ 3) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hI : ∀ b σ, ∃ I : (CIdx m → Bool) → Fin NI, CellPartition (univ.filter (fun j => row j = some b)) col I ∧
      ∀ a, InjBound (univ.filter (fun j => row j = some b)) col (cellRem I (M.chunkMap b σ) a) ρ)
    (hρ : (K : ℝ) * ρ * Fintype.card St *
      Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) ≤ Δ / 8)
    (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) (k : ℕ) (hK : K ≤ k)
    (hsw : switches col M.order₂ + 1 ≤ k) :
    rereadC (2 * Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤ k * (Real.logb 2 NI + Real.logb 2 (Fintype.card St)) := by
  have h1 := cell_two_pass_chirp hΔ hΔ1 m hm h hh hβ M row hrow col ℓ hrowℓ hcolℓ hℓh ρ hρ0 hI hρ hgap
  have hNI := cc_logb_nat_nonneg NI
  have hSt := cc_logb_nat_nonneg (Fintype.card St)
  have hK' : (K : ℝ) ≤ k := by exact_mod_cast hK
  have hs' : ((switches col M.order₂ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hsw
  have a1 := mul_le_mul_of_nonneg_right hK' hNI
  have a2 := mul_le_mul_of_nonneg_right hs' hSt
  rw [mul_add]
  linarith

end GwExponent.Algebra

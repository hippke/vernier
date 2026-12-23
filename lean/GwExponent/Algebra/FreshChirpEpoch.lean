-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshEpochGap
import GwExponent.Streaming.ChirpLambda
import GwExponent.Streaming.Truncate

/-!
# The epoch bound for the Boolean chirp: `p · log₂|St| ≥ c n / h⁶` (package `FreshChirpEpoch`)

Source: FRESH.md, claim, second paragraph: "epochs of arbitrary adaptive internal computation on at most
`q = ⌊c_Δ n/h⁴⌋` distinct input bits ... Between epochs all future input probes must be fresh relative to earlier
epochs ... With p epochs and S state bits, `p(S+1) = Ω_Δ(n/h⁶)`." Explicit, non-asymptotic, no hypothesis on the
chirp: with `n = m³`, `c = freshC Δ` (`FreshDefs`), for `1 ≤ h`, `h⁴ ≤ c n`, every fresh epoch machine with epochs of
depth `≤ q`, `1 ≤ q`, `q h⁴ ≤ c n`, and acceptance gap `≥ Δ` between the chirp mixture and fair signs satisfies

  `c n / h⁶ ≤ p · log₂ |St|`.

(`log₂|St| ≤ S` for an `S`-bit state, so this is the claimed `p (S+1) ≥ c n/h⁶`, with `S` in place of `S + 1`.)

Statements.
* `chirp_central_mass`: the central coordinates `|t_l| < w` carry squared mean `≤ 2 (2 n w + 1) h²/n`.
* `chirp_trunc_gap`: for `f ∈ [0,1]`, `h² ≤ n/4`, `w > 0`:
  `|mixExpect (chirpMean m h) f - mixExpect (truncMean m h w) f| ≤ √(2 (2 n w + 1) h²/n)`.
* `chirp_epoch_bound`: the display above.

Proof plan.
* `chirp_central_mass`, `chirp_trunc_gap`: copy the private lemmas `card_ctime_le`, `sq_chirpMean_le`,
  `sum_retained_le`, `abs_chirpMean_le'`, `mix_trunc_close` of `Streaming/Main.lean` (l. 146-292) under new names;
  they use `trunc_tv` (public).
* `chirp_epoch_bound`: put `c = freshC Δ`, `c₂ = min (Δ²/128) (1/2)`, `w = c₂/h²`, `β = h/√n`
  (`β² = h²/n ≤ h⁴/n ≤ c ≤ 1/4`, so `β ≤ 1/2`; `m ≥ 1` from `1 ≤ h⁴ ≤ c m³`).
  (1) `chirp_trunc_gap` with `X = 4 c₂ + 2 h²/n ≤ Δ²/32 + Δ²/32 = Δ²/16` (`c₂ ≤ Δ²/128`, `h²/n ≤ c ≤ Δ²/64`):
  the gap under `truncMean` is `≥ Δ - Δ/4 = 3Δ/4` (acceptance indicator in `[0,1]`; the null is unchanged).
  (2) `EpochMachine.epoch_gap` with `μ = truncMean m h w`, `|truncMean| ≤ β` (`|cos|, |sin| ≤ 1`),
  `Λ = 300 (h²/n)/w²` (`Streaming.chirp_lambda`, `w ≤ 1/2` as `c₂ ≤ 1/2 ≤ h²/2`), `q β² ≤ q h⁴/n ≤ c ≤ 1/4`,
  `|ι| = 2 n` (`Fintype.card_prod`, `Fintype.card_fin`):
  `9Δ²/16 ≤ 4 Λ p L + 608 q β⁴ (2n) ≤ 1200 h⁶ p L/(c₂² n) + 1216 c` with `L = log|St|`.
  (3) `1216 c ≤ 9Δ²/32` (since `c ≤ 9Δ²c₂²/38400 ≤ 9Δ²/153600`), hence `p L ≥ 9 Δ² c₂² n/(38400 h⁶) ≥ c n/h⁶`.
  (4) `log |St| ≤ log₂ |St|` (`Real.logb`, `Real.log 2 ≤ 1`, `|St| ≥ 1`), as at the end of `Streaming.streaming_bound`.
  The arithmetic of (2)-(4) follows `aux_final` in `Streaming/Main.lean`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The retained times `|t_l| < w` form a set of at most `2nw + 1` indices (`n = m³`). -/
private lemma ce_card_ctime_le (m : ℕ) (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    ((univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w)).card : ℝ) ≤
      2 * ((m : ℝ) ^ 3 * w) + 1 := by
  classical
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hSdef
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (m : ℝ) ^ 3 * w := by positivity
    linarith
  · set a := S.min' hne with ha
    set b := S.max' hne with hb
    have hmemA : a ∈ S := S.min'_mem hne
    have hmemB : b ∈ S := S.max'_mem hne
    have hab : a ≤ b := S.min'_le b hmemB
    have hsub : S ⊆ Finset.Icc a b := fun l hl =>
      Finset.mem_Icc.2 ⟨S.min'_le l hl, S.le_max' l hl⟩
    have hc1 : S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
    have hc2 : (Finset.Icc a b).card = b.val + 1 - a.val := by
      simp [Fin.card_Icc]
    have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.1 hab
    have hA : |ctime m a| < w := by
      have := hmemA
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hB : |ctime m b| < w := by
      have := hmemB
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hdiff : ctime m b - ctime m a = ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 := by
      unfold ctime
      field_simp
      ring
    have hlt : ((b.val : ℝ) - a.val) < 2 * w * (m : ℝ) ^ 3 := by
      have h1 := abs_lt.1 hA
      have h2 := abs_lt.1 hB
      have h3 : ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 < 2 * w := by
        rw [← hdiff]; linarith
      rw [div_lt_iff₀ hn] at h3
      linarith
    have hcast : ((b.val + 1 - a.val : ℕ) : ℝ) = (b.val : ℝ) - a.val + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    have hS : (S.card : ℝ) ≤ (b.val : ℝ) - a.val + 1 := by
      rw [← hcast, ← hc2]
      exact_mod_cast hc1
    nlinarith [hS, hlt]

/-- Each sign mean has square at most `h²/n`. -/
private lemma ce_sq_chirpMean_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) :
    chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold chirpMean
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [mul_pow, div_pow, Real.sq_sqrt hn]
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  split_ifs
  · exact mul_le_of_le_one_right hnn (Real.cos_sq_le_one _)
  · exact mul_le_of_le_one_right hnn (Real.sin_sq_le_one _)

/-- The retained coordinates carry at most `2 (2nw + 1) h²/n` of squared mean. -/
private lemma ce_sum_retained_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (θ : Label m) :
    ∑ j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w), chirpMean m h θ j ^ 2 ≤
      2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) := by
  classical
  set Z := univ.filter (fun j : CIdx m => |ctime m j.1| < w) with hZ
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hS
  have hsub : Z ⊆ S ×ˢ (univ : Finset (Fin 2)) := by
    intro j hj
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_product, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj, trivial⟩
  have hZcard : (Z.card : ℝ) ≤ 2 * S.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast (by omega : Z.card ≤ 2 * S.card)
  have hS' := ce_card_ctime_le m hm hw
  have hsum : ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ ∑ j ∈ Z, h ^ 2 / (m : ℝ) ^ 3 :=
    Finset.sum_le_sum (fun j _ => ce_sq_chirpMean_le m h θ j)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    positivity
  calc ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ (Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := hsum
    _ ≤ (2 * (2 * ((m : ℝ) ^ 3 * w) + 1 )) * (h ^ 2 / (m : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        linarith

/-- Sign means are at most `1/2` in modulus once `h²/n ≤ 1/4`. -/
private lemma ce_abs_chirpMean_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |chirpMean m h θ j| ≤ 1 / 2 := by
  have h1 := ce_sq_chirpMean_le m h θ j
  nlinarith [sq_abs (chirpMean m h θ j), abs_nonneg (chirpMean m h θ j)]

/-- Truncated means have square at most `h²/n`. -/
private lemma ce_sq_truncMean_le (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m) :
    truncMean m h w θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold truncMean
  split_ifs
  · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    positivity
  · exact ce_sq_chirpMean_le _ _ _ _

/-- Mixture averages move by at most `√X` when the retained squared means sum to at most `X`. -/
private lemma ce_mix_trunc_close (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4)
    {w : ℝ} (hw : 0 < w) (f : (CIdx m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {X : ℝ}
    (hX : 2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) ≤ X) :
    |mixExpect (chirpMean m h) f - mixExpect (truncMean m h w) f| ≤ Real.sqrt X := by
  classical
  have hpt : ∀ θ : Label m, |expect (prodLaw (chirpMean m h θ)) f -
      expect (prodLaw (truncMean m h w θ)) f| ≤ Real.sqrt X := by
    intro θ
    have htv := trunc_tv (chirpMean m h θ) (fun j => ce_abs_chirpMean_le m h θ j hβ)
      (univ.filter (fun j : CIdx m => |ctime m j.1| < w)) f hf
    have hfun : (fun j => if j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w) then 0
        else chirpMean m h θ j) = truncMean m h w θ := by
      funext j
      simp [truncMean]
    rw [hfun] at htv
    exact htv.trans (Real.sqrt_le_sqrt ((ce_sum_retained_le m hm h hw θ).trans hX))
  have hne : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) _⟩, ⟨0, pow_pos (by omega) _⟩)⟩
  have hcard : (0 : ℝ) < (Fintype.card (Label m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold mixExpect
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard,
    div_le_iff₀ hcard]
  calc |∑ θ, (expect (prodLaw (chirpMean m h θ)) f - expect (prodLaw (truncMean m h w θ)) f)|
      ≤ ∑ θ, |expect (prodLaw (chirpMean m h θ)) f -
          expect (prodLaw (truncMean m h w θ)) f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _θ : Label m, Real.sqrt X := Finset.sum_le_sum (fun θ _ => hpt θ)
    _ = Real.sqrt X * (Fintype.card (Label m) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

theorem chirp_central_mass (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (θ : Label m) :
    ∑ j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w), chirpMean m h θ j ^ 2 ≤
      2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) := by
  exact ce_sum_retained_le m hm h hw θ

theorem chirp_trunc_gap (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4)
    {w : ℝ} (hw : 0 < w) (f : (CIdx m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |mixExpect (chirpMean m h) f - mixExpect (truncMean m h w) f| ≤
      Real.sqrt (2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3)) := by
  exact ce_mix_trunc_close m hm h hβ hw f hf le_rfl

theorem chirp_epoch_bound {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : EpochMachine (CIdx m) St) (p q : ℕ) (hq1 : 1 ≤ q)
    (hq : (q : ℝ) * h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) (hF : M.Fresh p) (hD : M.EpochDepth q)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc p) - expect nullLaw (M.acc p)) :
    freshC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ p * Real.logb 2 (Fintype.card St) := by
  classical
  -- constants: c = freshC Δ, c₂ = min (Δ²/128) (1/2), w = c₂/h², β = √(h²/n)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (Δ ^ 2 / 128) (1 / 2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = freshC Δ := ⟨_, rfl⟩
  have hcdef : c = min (1 / 4) (min (Δ ^ 2 / 64) (9 * Δ ^ 2 * c₂ ^ 2 / 38400)) := by
    rw [hc, hc₂]; rfl
  rw [← hc] at hn hq ⊢
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]; exact lt_min (by positivity) (by norm_num)
  have hc₂Δ : c₂ ≤ Δ ^ 2 / 128 := by rw [hc₂]; exact min_le_left _ _
  have hc₂h : c₂ ≤ 1 / 2 := by rw [hc₂]; exact min_le_right _ _
  have hcpos : 0 < c := by
    rw [hcdef]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc14 : c ≤ 1 / 4 := by rw [hcdef]; exact min_le_left _ _
  have hcΔ : c ≤ Δ ^ 2 / 64 := by
    rw [hcdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcA : c ≤ 9 * Δ ^ 2 * c₂ ^ 2 / 38400 := by
    rw [hcdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- m ≥ 1 (otherwise h⁴ ≤ 0)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      subst h0
      have h4 : 1 ≤ h ^ 4 := one_le_pow₀ hh
      rw [Nat.cast_zero, zero_pow (by norm_num), mul_zero] at hn
      linarith
    · exact h0
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hNne : (m : ℝ) ^ 3 ≠ 0 := hN.ne'
  have hh0 : h ≠ 0 := (by linarith : (0 : ℝ) < h).ne'
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have hh4 : 1 ≤ h ^ 4 := one_le_pow₀ hh
  have hh24 : h ^ 2 ≤ h ^ 4 := by nlinarith
  have hcN : c * (m : ℝ) ^ 3 ≤ 1 / 4 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hc14 hN.le
  have hb : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := by
    rw [div_le_iff₀ hN]; linarith
  have hbc : h ^ 2 / (m : ℝ) ^ 3 ≤ c := by
    rw [div_le_iff₀ hN]; linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = Real.sqrt (h ^ 2 / (m : ℝ) ^ 3) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by
    rw [hβdef]; exact Real.sq_sqrt (by positivity)
  have hβhalf : β ≤ 1 / 2 := by nlinarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = c₂ / h ^ 2 := ⟨_, rfl⟩
  have hw : 0 < w := by rw [hwdef]; exact div_pos hc₂pos (by linarith)
  have hw1 : w ≤ 1 / 2 := by
    rw [hwdef]; exact (div_le_self hc₂pos.le hh2).trans hc₂h
  -- hypotheses of the generic epoch theorem
  have hμ : ∀ (θ : Label m) (j : CIdx m), |truncMean m h w θ j| ≤ β := by
    intro θ j
    rw [hβdef]
    exact Real.abs_le_sqrt (ce_sq_truncMean_le m h w θ j)
  have hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4 := by
    rw [hβ2, ← mul_div_assoc, div_le_iff₀ hN]
    have hqh : (q : ℝ) * h ^ 2 ≤ (q : ℝ) * h ^ 4 :=
      mul_le_mul_of_nonneg_left hh24 (Nat.cast_nonneg q)
    linarith
  have : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) _⟩, ⟨0, pow_pos (by omega) _⟩)⟩
  have hΛ0 : (0 : ℝ) ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 := by positivity
  have hgapE := M.epoch_gap hF hD hq1 (truncMean m h w) hμ hβhalf hqβ hΛ0
    (fun a => chirp_lambda m hm h hw hw1 a)
  -- the chirp mixture is within Δ/4 of the truncated mixture
  have hf : ∀ x, 0 ≤ M.acc p x ∧ M.acc p x ≤ 1 := by
    intro x
    unfold EpochMachine.acc
    split_ifs <;> norm_num
  have hX : 2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) ≤ Δ ^ 2 / 16 := by
    have eX : 2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) =
        4 * c₂ + 2 * (h ^ 2 / (m : ℝ) ^ 3) := by
      rw [hwdef]; field_simp; ring
    rw [eX]
    linarith
  have hsqrt : Real.sqrt (2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3)) ≤ Δ / 4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, le_trans hX (le_of_eq (by ring))⟩
  have hgapT := chirp_trunc_gap m hm h hb hw (M.acc p) hf
  have hdiff := abs_le.1 (hgapT.trans hsqrt)
  have hd : 3 * Δ / 4 ≤
      mixExpect (truncMean m h w) (M.acc p) - expect nullLaw (M.acc p) := by
    linarith [hdiff.2, hgap]
  have hsq : 9 * Δ ^ 2 / 16 ≤
      (mixExpect (truncMean m h w) (M.acc p) - expect nullLaw (M.acc p)) ^ 2 := by
    have e9 : 9 * Δ ^ 2 / 16 = (3 * Δ / 4) ^ 2 := by ring
    rw [e9]
    exact pow_le_pow_left₀ (by positivity) hd 2
  -- arithmetic of the epoch bound
  have hcard : ((Fintype.card (CIdx m) : ℕ) : ℝ) = 2 * (m : ℝ) ^ 3 := by
    simp only [CIdx, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at hgapE
  have hβ4 : β ^ 4 = (h ^ 2 / (m : ℝ) ^ 3) ^ 2 := by
    rw [← hβ2]; ring
  rw [hβ4] at hgapE
  have hΛeq : 4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2) * (p : ℝ) *
      Real.log (Fintype.card St : ℝ) =
      1200 * h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) / ((m : ℝ) ^ 3 * c₂ ^ 2) := by
    rw [hwdef]
    field_simp
    ring
  have hRq : 608 * (q : ℝ) * ((h ^ 2 / (m : ℝ) ^ 3) ^ 2) * (2 * (m : ℝ) ^ 3) =
      1216 * ((q : ℝ) * h ^ 4) / (m : ℝ) ^ 3 := by
    field_simp
    ring
  have hRq' : 1216 * ((q : ℝ) * h ^ 4) / (m : ℝ) ^ 3 ≤ 1216 * c := by
    rw [div_le_iff₀ hN]; linarith
  rw [hΛeq, hRq] at hgapE
  have hkey : 9 * Δ ^ 2 / 16 ≤
      1200 * h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) / ((m : ℝ) ^ 3 * c₂ ^ 2) +
        1216 * c := by
    linarith
  have hc_small : 1216 * c ≤ 9 * Δ ^ 2 / 32 := by
    have hc₂sq : c₂ ^ 2 ≤ 1 / 4 := by nlinarith
    have : 9 * Δ ^ 2 * c₂ ^ 2 ≤ 9 * Δ ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hc₂sq (by positivity)
    nlinarith [sq_nonneg Δ]
  have hmain : 9 * Δ ^ 2 / 32 ≤
      1200 * h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) / ((m : ℝ) ^ 3 * c₂ ^ 2) := by
    linarith
  -- clear the denominator
  have hNc : (0 : ℝ) < (m : ℝ) ^ 3 * c₂ ^ 2 := by positivity
  have hYe : 1200 * h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) / ((m : ℝ) ^ 3 * c₂ ^ 2) *
      ((m : ℝ) ^ 3 * c₂ ^ 2) = 1200 * h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) :=
    div_mul_cancel₀ _ hNc.ne'
  have hmul := mul_le_mul_of_nonneg_right hmain hNc.le
  rw [hYe] at hmul
  have hcN2 : 38400 * c * (m : ℝ) ^ 3 ≤ 9 * Δ ^ 2 * c₂ ^ 2 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hcA hN.le
    linarith
  have hcX : c * (m : ℝ) ^ 3 ≤
      h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) := by
    linarith
  -- Real.log ≤ Real.logb 2 for |St| ≥ 1
  have hcardSt : (1 : ℝ) ≤ (Fintype.card St : ℝ) := by
    have : Nonempty St := ⟨M.init⟩
    exact_mod_cast Fintype.card_pos
  have hLb : Real.log (Fintype.card St : ℝ) ≤ Real.logb 2 (Fintype.card St : ℝ) := by
    have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    have hLn : 0 ≤ Real.log (Fintype.card St : ℝ) := Real.log_nonneg hcardSt
    rw [Real.logb, le_div_iff₀ hl0]
    exact mul_le_of_le_one_right hLn hl1
  have hpL : (p : ℝ) * Real.log (Fintype.card St : ℝ) ≤
      (p : ℝ) * Real.logb 2 (Fintype.card St : ℝ) :=
    mul_le_mul_of_nonneg_left hLb (Nat.cast_nonneg p)
  have h6 : (0 : ℝ) < h ^ 6 := by positivity
  rw [div_le_iff₀ h6]
  have hfin := mul_le_mul_of_nonneg_left hpL h6.le
  calc c * (m : ℝ) ^ 3 ≤ h ^ 6 * ((p : ℝ) * Real.log (Fintype.card St : ℝ)) := hcX
    _ ≤ h ^ 6 * ((p : ℝ) * Real.logb 2 (Fintype.card St : ℝ)) := hfin
    _ = (p : ℝ) * Real.logb 2 (Fintype.card St : ℝ) * h ^ 6 := by ring

end GwExponent.Algebra

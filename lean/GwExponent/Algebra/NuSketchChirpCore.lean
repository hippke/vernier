-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadChirpZero
import GwExponent.Streaming.WeakBlock

/-!
# Chirp gap bound for any rectangle transcript (package `NuSketchChirpCore`)

Source: TL.md Cor 2.3 proof steps 1, 2, 4, 5 (central exclusion, chunks of `≤ q` coordinates, ST(1)), in the gap
form of `RereadChirpSwitch.chirp_switch_core` / `chirp_switch_bound`, with the oblivious-program transcript replaced
by an arbitrary rectangle transcript `H` and `log₂|T|` in place of `(switches + 2) log₂|St|`.

Statements (`n = m³`, `c₂ = min (Δ²/128) (1/2)`, `w = c₂/h²`, `rereadC Δ = 7 Δ² c₂²/19200`):
* `nus_chirp_rect_core`: blocks of `≤ ℓ` coordinates, `ℓ h⁴ ≤ Δ² n/1600`, `h²/n ≤ Δ²/128`, `1 ≤ h`, `0 < Δ ≤ 1`, `H`
  rectangular, `g ∈ [0,1]`, gap `≥ 3Δ/4` under `zeroMean m h w C`: `rereadC Δ · n/h⁶ ≤ log₂ |T|`.
* `nus_chirp_rect`: the same from a gap `≥ Δ` under `chirpMean m h`.

Proof plan. Copy the proofs of `chirp_switch_core` and `chirp_switch_bound` (RereadChirpSwitch.lean, both have
complete proofs there): replace `obl_gap_card` by `weak_block blk H hH μ hμ hΛ0 hΛ v hv hv1 g hg` with
`μ = zeroMean m h w C`, `Λ = 300 β²/w²` (`zeroMean_lambda`), `v b = |b| β²` (`sq_zeroMean_le`, block card `≤ ℓ`,
`∑_b v_b² ≤ ℓ β² · β² · 2n` via `Finset.card_eq_sum_card_fiberwise`), and `(switches + 2) log |St|` by `log |T|`;
the private helpers `switch_window_pos`, `switch_beta_le`, `switch_ell_beta` must be re-proved (short).
`nus_chirp_rect`: `chirp_zero_close` with `C = ∅`, `f = g ∘ H`, as in `chirp_switch_bound`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Basic bounds on the window `w = min (Δ²/128) (1/2) / h²`: it is positive and at most `1/2`. -/
private lemma nsc_window_pos {Δ : ℝ} (hΔ : 0 < Δ) {h : ℝ} (hh : 1 ≤ h) :
    0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2 ∧ min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2 ≤ 1 / 2 := by
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hc1 : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hh2 : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  refine ⟨div_pos hc0 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The `1/4` bound on `h²/m³` from `h²/m³ ≤ Δ²/128` and `Δ ≤ 1`. -/
private lemma nsc_beta_le {Δ : ℝ} (hΔ1 : Δ ≤ 1) (hΔ : 0 < Δ) {x : ℝ} (hx : x ≤ Δ ^ 2 / 128) :
    x ≤ 1 / 4 := by
  have : Δ ^ 2 ≤ 1 := by nlinarith
  linarith

/-- The block-size hypothesis turns into `ℓ · h²/m³ ≤ 1` (uses `h ≥ 1`). -/
private lemma nsc_ell_beta {Δ : ℝ} (hΔ1 : Δ ≤ 1) (hΔ : 0 < Δ) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (ℓ : ℕ) (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) :
    (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  have hh2' : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  have hh2 : h ^ 2 ≤ h ^ 4 := by
    have e : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    rw [e]; nlinarith
  have h1 : (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 1600 := by
    rw [div_le_iff₀ hn]; exact hℓh
  have h2 : h ^ 2 / (m : ℝ) ^ 3 ≤ h ^ 4 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right hh2 hn.le
  have h3 : (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ (ℓ : ℝ) * (h ^ 4 / (m : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h4 : (ℓ : ℝ) * (h ^ 4 / (m : ℝ) ^ 3) = (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 := by ring
  linarith

/-- Sum of the block sizes squared: `∑_b |b|² ≤ ℓ · 2m³` when every block has at most `ℓ` coordinates. -/
private lemma nsc_block_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (blk : CIdx m → κ) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) :
    ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) ^ 2 ≤ (ℓ : ℝ) * (2 * (m : ℝ) ^ 3) := by
  have h1 : (univ : Finset (CIdx m)).card = ∑ b : κ, (univ.filter (fun j => blk j = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have h2 : (univ : Finset (CIdx m)).card = 2 * m ^ 3 := by
    rw [Finset.card_univ]
    simp only [CIdx, Fintype.card_prod, Fintype.card_fin]
    ring
  have hsum : ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) = 2 * (m : ℝ) ^ 3 := by
    have h3 : ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) =
        (((univ : Finset (CIdx m)).card : ℕ) : ℝ) := by
      rw [h1, Nat.cast_sum]
    rw [h3, h2]
    push_cast
    ring
  calc ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) ^ 2
      ≤ ∑ b : κ, (ℓ : ℝ) * ((univ.filter (fun j => blk j = b)).card : ℝ) :=
        Finset.sum_le_sum fun b _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ b) (Nat.cast_nonneg _)
    _ = (ℓ : ℝ) * ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = (ℓ : ℝ) * (2 * (m : ℝ) ^ 3) := by rw [hsum]

/-- Weak-block bound for the zeroed chirp means `zeroMean m h w C`, with block energies `|b| β²`
(`β² = h²/m³`): the squared gap is at most `4 Λ log|T| + 100 ∑_b v_b²`, evaluated explicitly. -/
private lemma nsc_sq_bound (m : ℕ) (hm : 1 ≤ m) (h w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 2)
    (hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) (C : Finset (CIdx m)) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓB : (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1) {T : Type*} [Fintype T] [DecidableEq T]
    (H : (CIdx m → Bool) → T) (hH : RectTranscript blk H) (g : T → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    (mixExpect (zeroMean m h w C) (fun x => g (H x)) - expect nullLaw (fun x => g (H x))) ^ 2 ≤
      4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2) * Real.log (Fintype.card T) +
        100 * ((h ^ 2 / (m : ℝ) ^ 3) ^ 2 * ((ℓ : ℝ) * (2 * (m : ℝ) ^ 3))) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hB0 : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have hΛ0 : 0 ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 := by positivity
  have : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) 2⟩, ⟨0, pow_pos (by omega) 3⟩)⟩
  have hv : ∀ (θ : Label m) (b : κ), ∑ j ∈ univ.filter (fun j => blk j = b), zeroMean m h w C θ j ^ 2 ≤
      ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
    intro θ b
    refine le_trans (Finset.sum_le_sum fun j _ => sq_zeroMean_le m h w C θ j) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hv1 : ∀ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1 := by
    intro b
    have hc : ((univ.filter (fun j => blk j = b)).card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ b
    exact (mul_le_mul_of_nonneg_right hc hB0).trans hℓB
  have hW := weak_block blk H hH (zeroMean m h w C) (fun θ j => abs_zeroMean_le m h w C θ j hβ4) hΛ0
    (fun a => zeroMean_lambda m hm h hw hw1 C a)
    (fun b => ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) hv hv1 g hg
  have hV : ∑ b : κ, (((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) ^ 2 ≤
      (h ^ 2 / (m : ℝ) ^ 3) ^ 2 * ((ℓ : ℝ) * (2 * (m : ℝ) ^ 3)) := by
    have e : ∑ b : κ, (((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) ^ 2 =
        (h ^ 2 / (m : ℝ) ^ 3) ^ 2 * ∑ b : κ, ((univ.filter (fun j => blk j = b)).card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (nsc_block_sq blk ℓ hℓ) (sq_nonneg _)
  calc _ ≤ 4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2) * Real.log (Fintype.card T) +
        100 * ∑ b : κ, (((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) ^ 2 := hW
    _ ≤ _ := by linarith [hV]

theorem nus_chirp_rect_core {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (C : Finset (CIdx m)) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {T : Type*} [Fintype T] [DecidableEq T]
    (H : (CIdx m → Bool) → T) (hH : RectTranscript blk H) (g : T → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hgap : 3 * Δ / 4 ≤ mixExpect (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2) C) (fun x => g (H x)) -
      expect nullLaw (fun x => g (H x))) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ Real.logb 2 (Fintype.card T) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hn0 : (m : ℝ) ^ 3 ≠ 0 := hn.ne'
  have hh0 : (0 : ℝ) < h := by linarith
  have hh2 : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  obtain ⟨hw, hw1⟩ := nsc_window_pos hΔ hh
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hc0' : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≠ 0 := hc0.ne'
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := nsc_beta_le hΔ1 hΔ hβ
  have hsq := nsc_sq_bound m hm h _ hw hw1 hβ4 C blk ℓ hℓ (nsc_ell_beta hΔ1 hΔ m hm h hh ℓ hℓh) H hH g hg
  have hgap2 : (3 * Δ / 4) ^ 2 ≤ (mixExpect (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) C)
      (fun x => g (H x)) - expect nullLaw (fun x => g (H x))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  -- the logarithm conversion
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log (Fintype.card T) := Real.log_natCast_nonneg _
  have hlogb : Real.log (Fintype.card T) ≤ Real.logb 2 (Fintype.card T) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    exact mul_le_of_le_one_right hL0 hlog2
  -- the block term: `100 β⁴ ℓ 2n ≤ Δ²/8`
  have hE : 100 * ((h ^ 2 / (m : ℝ) ^ 3) ^ 2 * ((ℓ : ℝ) * (2 * (m : ℝ) ^ 3))) ≤ Δ ^ 2 / 8 := by
    have hEq : 100 * ((h ^ 2 / (m : ℝ) ^ 3) ^ 2 * ((ℓ : ℝ) * (2 * (m : ℝ) ^ 3))) =
        200 * ((ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3) := by
      field_simp
      ring
    rw [hEq]
    have hh4 : (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 1600 := by
      rw [div_le_iff₀ hn]; exact hℓh
    linarith
  -- the Λ term in the form `1200 · h⁶/(c² n) · L`
  have hLam : 4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ^ 2) =
      1200 * (h ^ 6 / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3)) := by
    field_simp
    ring
  have e9 : (3 * Δ / 4) ^ 2 = (9 : ℝ) * Δ ^ 2 / 16 := by ring
  have hA : (7 : ℝ) * Δ ^ 2 / 16 ≤
      1200 * (h ^ 6 / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3)) * Real.log (Fintype.card T) := by
    rw [← hLam]
    nlinarith [hsq, hgap2, hE, e9]
  have hcn : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3 := mul_pos (pow_pos hc0 2) hn
  have key2 : 7 * Δ ^ 2 / 16 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3) ≤
      1200 * (h ^ 6 * Real.log (Fintype.card T)) := by
    have e : 1200 * (h ^ 6 / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3)) *
        Real.log (Fintype.card T) * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3) =
        1200 * (h ^ 6 * Real.log (Fintype.card T)) := by
      field_simp
    have := mul_le_mul_of_nonneg_right hA hcn.le
    rw [e] at this
    exact this
  have h6 : (0 : ℝ) < h ^ 6 := by positivity
  have hfin : rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ Real.log (Fintype.card T) := by
    rw [div_le_iff₀ h6]
    unfold rereadC
    nlinarith [key2]
  exact hfin.trans hlogb

theorem nus_chirp_rect {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ] (blk : CIdx m → κ)
    (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {T : Type*} [Fintype T] [DecidableEq T]
    (H : (CIdx m → Bool) → T) (hH : RectTranscript blk H) (g : T → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (fun x => g (H x)) - expect nullLaw (fun x => g (H x))) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ Real.logb 2 (Fintype.card T) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  obtain ⟨hw, hw1⟩ := nsc_window_pos hΔ hh
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := nsc_beta_le hΔ1 hΔ hβ
  have hclose := chirp_zero_close m hm h hβ4 hw (∅ : Finset (CIdx m)) (fun x => g (H x))
    (fun x => hg (H x))
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hcle : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≤ Δ ^ 2 / 128 := min_le_left _ _
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  have hX : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
      (h ^ 2 / (m : ℝ) ^ 3) = 4 * min (Δ ^ 2 / 128) (1 / 2 : ℝ) + 2 * (h ^ 2 / (m : ℝ) ^ 3) := by
    have hh0 : h ≠ 0 := (by linarith : (0 : ℝ) < h).ne'
    have hn0 : (m : ℝ) ^ 3 ≠ 0 := hn.ne'
    rw [Finset.card_empty]
    field_simp
    ring
  have hsqrt : Real.sqrt ((((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
      (h ^ 2 / (m : ℝ) ^ 3)) ≤ Δ / 4 := by
    have key : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
        (h ^ 2 / (m : ℝ) ^ 3) ≤ (Δ / 4) ^ 2 := by
      rw [hX]
      have e : (Δ / 4) ^ 2 = Δ ^ 2 / 16 := by ring
      rw [e]
      linarith
    calc Real.sqrt _ ≤ Real.sqrt ((Δ / 4) ^ 2) := Real.sqrt_le_sqrt key
      _ = Δ / 4 := Real.sqrt_sq (by positivity)
  have habs := (abs_le.mp (hclose.trans hsqrt)).2
  have hgap' : 3 * Δ / 4 ≤ mixExpect (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ∅)
      (fun x => g (H x)) - expect nullLaw (fun x => g (H x)) := by
    have hd := habs
    linarith
  exact nus_chirp_rect_core hΔ hΔ1 m hm h hh hβ ∅ blk ℓ hℓ hℓh H hH g hg hgap'

end GwExponent.Algebra

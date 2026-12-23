-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeChirp
import GwExponent.Algebra.PipeTV

/-!
# Randomised one-tape machines (package `YlTapeRand`)

Source: LOCALITY.md sect. 1 ("randomness allowed"; "Fresh random bits may be generated locally"). A randomised
machine is a finite mixture `∑ r_ω M_ω` of deterministic machines (public coins: transition table, tape content and
placement may depend on `ω`; coins used step by step are written into the initial content of the cells, one fresh
coin sequence per cell, read at the `k`-th visit, which needs no extra head state since the cell alphabet is
arbitrary).

Statement (`yl_tape_rand`). With the hypotheses of `yl_tape_chirp` at `Δ/2` and a mixture whose average gap is
`≥ Δ`: `(Δ/2) ylTapeC(Δ/2) n²/(D h¹⁰) ≤ (log₂|St| + 1) ∑_ω r_ω E₀ W_ω`.

Proof plan. Each gap is `≤ 1`: `acc ∈ {0,1}`, `prodLaw_isProb` (PipeTV) for `chirpMean` (`|chirpMean| ≤ 1` since
`h²/n ≤ 1` from `hDh`, `D ≥ 1`, `h ≥ 1`) and for the null law, so `mixExpect ≤ 1` and `expect nullLaw ≥ 0`.
Let `G = {ω : gap_ω ≥ Δ/2}`. Then `Δ ≤ ∑_ω r_ω gap_ω ≤ ∑_{ω ∈ G} r_ω + Δ/2`, so `∑_{ω∈G} r_ω ≥ Δ/2`
(`Finset.sum_filter_add_sum_filter_not`, `r ≥ 0`). For `ω ∈ G`, `yl_tape_chirp (Δ/2)` gives
`ylTapeC(Δ/2) n²/(D h¹⁰) ≤ (log₂|St|+1) E₀W_ω`. Sum with weights over `G` and drop the rest
(`E₀W_ω ≥ 0`): `(Δ/2) ylTapeC(Δ/2) n²/(D h¹⁰) ≤ ∑_{G} r_ω (log₂|St|+1) E₀W_ω ≤ (log₂|St|+1) ∑_ω r_ω E₀W_ω`
(`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.mul_sum`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Entries of a probability vector are at most `1`. -/
private lemma yl_prob_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : (ι → Bool) → ℝ} (hp : IsProb p)
    (x : ι → Bool) : p x ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ x)

/-- An expectation of a function with values in `[0, 1]` under a probability vector is at most `1`. -/
private lemma yl_expect_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {P f : (ι → Bool) → ℝ}
    (hP : IsProb P) (hf1 : ∀ x, f x ≤ 1) : Streaming.expect P f ≤ 1 := by
  unfold Streaming.expect
  calc ∑ x, P x * f x ≤ ∑ x, P x :=
        Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hP.1 x) (hf1 x)
    _ = 1 := hP.2

/-- An expectation of a nonnegative function under a probability vector is nonnegative. -/
private lemma yl_expect_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {P f : (ι → Bool) → ℝ}
    (hP : IsProb P) (hf0 : ∀ x, 0 ≤ f x) : 0 ≤ Streaming.expect P f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (hf0 x)

/-- Each coordinate of a chirp mean is at most `1` in absolute value when `h² ≤ m³`. -/
private lemma yl_chirpMean_abs_le_one (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hh2 : h ^ 2 ≤ (m : ℝ) ^ 3) (θ : Label m) (j : CIdx m) : |chirpMean m h θ j| ≤ 1 := by
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hs : 0 < Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_pos.mpr hn
  have hhs : h ≤ Real.sqrt ((m : ℝ) ^ 3) := by
    calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_le_sqrt hh2
  have hratio : 0 ≤ h / Real.sqrt ((m : ℝ) ^ 3) := div_nonneg (by linarith) hs.le
  have hratio1 : h / Real.sqrt ((m : ℝ) ^ 3) ≤ 1 := (div_le_one hs).mpr hhs
  unfold chirpMean
  split_ifs
  · rw [abs_mul, abs_of_nonneg hratio]
    calc h / Real.sqrt ((m : ℝ) ^ 3) * |Real.cos (cphase m θ j.1)|
        ≤ 1 * 1 := mul_le_mul hratio1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [abs_mul, abs_of_nonneg hratio]
    calc h / Real.sqrt ((m : ℝ) ^ 3) * |Real.sin (cphase m θ j.1)|
        ≤ 1 * 1 := mul_le_mul hratio1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The mixture expectation of a `[0,1]`-valued function over chirp means is at most `1`. -/
private lemma yl_mixExpect_le_one (m : ℕ) (h : ℝ) (hμ : ∀ θ : Label m, ∀ j : CIdx m, |chirpMean m h θ j| ≤ 1)
    (f : (CIdx m → Bool) → ℝ) (hf1 : ∀ x, f x ≤ 1) :
    mixExpect (chirpMean m h) f ≤ 1 := by
  unfold mixExpect
  have hle : ∀ θ : Label m, expect (prodLaw (chirpMean m h θ)) f ≤ 1 := fun θ =>
    yl_expect_le_one (prodLaw_isProb (chirpMean m h θ) (hμ θ)) hf1
  rcases Nat.eq_zero_or_pos (Fintype.card (Label m)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    calc ∑ θ, expect (prodLaw (chirpMean m h θ)) f ≤ ∑ _θ : Label m, (1 : ℝ) :=
          Finset.sum_le_sum fun θ _ => hle θ
      _ = (Fintype.card (Label m) : ℝ) := by simp

theorem yl_tape_rand {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (D : ℕ) (hD1 : 1 ≤ D) (hDh : (D : ℝ) * h ^ 4 ≤ (Δ / 2) ^ 2 / 14400 * (m : ℝ) ^ 3)
    (hh6 : h ^ 6 ≤ rereadC (Δ / 2 / 3) / 4 * (m : ℝ) ^ 3)
    {St Γ Ω : Type*} [Fintype St] [DecidableEq St] [Fintype Ω] (r : Ω → ℝ) (hr0 : ∀ ω, 0 ≤ r ω)
    (hr1 : ∑ ω, r ω = 1) (M : Ω → YlTape (CIdx m) St Γ) (hM : ∀ ω, (M ω).Halts)
    (hD : ∀ ω, (M ω).DensityLe D)
    (hgap : Δ ≤ ∑ ω, r ω * (mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc)) :
    Δ / 2 * ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
      (Real.logb 2 (Fintype.card St) + 1) *
        ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
  classical
  have hΔ2 : 0 < Δ / 2 := by positivity
  have hΔ21 : Δ / 2 ≤ 1 := by linarith
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hh0 : 0 ≤ h := by linarith
  -- chirp means are bounded: h² ≤ h⁴ ≤ D h⁴ ≤ m³ (since (Δ/2)²/14400 ≤ 1)
  have hh2' : 1 ≤ h ^ 2 := by nlinarith
  have hh4 : h ^ 2 ≤ h ^ 4 := by
    have e : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) hh2'
  have hDh4 : h ^ 4 ≤ (D : ℝ) * h ^ 4 :=
    le_mul_of_one_le_left (by positivity) hD1r
  have hcoef : (Δ / 2) ^ 2 / 14400 ≤ 1 := by nlinarith
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hDh1 : (D : ℝ) * h ^ 4 ≤ (m : ℝ) ^ 3 := by
    calc (D : ℝ) * h ^ 4 ≤ (Δ / 2) ^ 2 / 14400 * (m : ℝ) ^ 3 := hDh
      _ ≤ 1 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcoef hm3
      _ = (m : ℝ) ^ 3 := one_mul _
  have hμ : ∀ θ : Label m, ∀ j : CIdx m, |chirpMean m h θ j| ≤ 1 :=
    fun θ j => yl_chirpMean_abs_le_one m hm h hh (by linarith) θ j
  -- every gap is at most 1
  have hacc : ∀ ω x, 0 ≤ (M ω).acc x ∧ (M ω).acc x ≤ 1 := by
    intro ω x
    unfold YlTape.acc
    split_ifs <;> norm_num
  have hgle : ∀ ω, mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc ≤ 1 := by
    intro ω
    have h1 := yl_mixExpect_le_one m h hμ (M ω).acc (fun x => (hacc ω x).2)
    have h2 := yl_expect_nonneg (nullLaw_isProb (ι := CIdx m)) (fun x => (hacc ω x).1)
    linarith
  -- the set of seeds with gap at least Δ/2 carries weight at least Δ/2
  set G : Finset Ω := Finset.univ.filter
    (fun ω => Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc) with hGdef
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω => Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc)
    (fun ω => r ω * (mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc))
  have hGle : ∑ ω ∈ G, r ω * (mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc)
      ≤ ∑ ω ∈ G, r ω :=
    Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hr0 ω) (hgle ω)
  have hNle : ∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc),
      r ω * (mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc)
      ≤ ∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc),
      r ω * (Δ / 2) := by
    refine Finset.sum_le_sum fun ω hω => ?_
    have hlt := (Finset.mem_filter.mp hω).2
    exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hlt)) (hr0 ω)
  have hNr : ∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc), r ω ≤ 1 := by
    rw [← hr1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => hr0 ω
  have hNr' : (∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc), r ω) * (Δ / 2)
      ≤ 1 * (Δ / 2) := mul_le_mul_of_nonneg_right hNr hΔ2.le
  have hNsum : ∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc),
      r ω * (Δ / 2) = (∑ ω ∈ Finset.univ.filter
      (fun ω => ¬ Δ / 2 ≤ mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc), r ω) * (Δ / 2) :=
    (Finset.sum_mul _ _ _).symm
  have hG : Δ / 2 ≤ ∑ ω ∈ G, r ω := by
    rw [hGdef]
    linarith [hgap, hsplit, hGle, hNle, hNr', hNsum, hr1]
  -- for seeds in G the communication bound of `yl_tape_chirp` holds at `Δ/2`
  have hT : ∀ ω ∈ G, ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)
      ≤ (Real.logb 2 (Fintype.card St) + 1) * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
    intro ω hω
    have hgapω := (Finset.mem_filter.mp hω).2
    exact yl_tape_chirp hΔ2 hΔ21 m hm h hh D hD1 hDh hh6 (M ω) (hM ω) (hD ω) hgapω
  -- nonnegativity of the constants and of the expected halting times
  have hrc : 0 ≤ rereadC (Δ / 2 / 3) := by
    unfold rereadC
    positivity
  have hyc : 0 ≤ ylTapeC (Δ / 2) := by
    unfold ylTapeC
    exact div_nonneg (mul_nonneg (by positivity) hrc) (by norm_num)
  have hTnn : 0 ≤ ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) :=
    div_nonneg (mul_nonneg hyc (by positivity)) (by positivity)
  have hLnn : 0 ≤ Real.logb 2 (Fintype.card St) + 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card St) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (Fintype.card St : ℝ) := by exact_mod_cast hpos
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
      linarith
  have hEnn : ∀ ω, 0 ≤ expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := fun ω =>
    yl_expect_nonneg (nullLaw_isProb (ι := CIdx m)) (fun x => Nat.cast_nonneg _)
  -- the chain: (Δ/2) T ≤ (∑_G r) T ≤ ∑_G r (L E) ≤ L ∑ r E
  have hkey : Δ / 2 * (ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10))
      ≤ (Real.logb 2 (Fintype.card St) + 1) *
        ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
    calc Δ / 2 * (ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10))
        ≤ (∑ ω ∈ G, r ω) * (ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)) :=
          mul_le_mul_of_nonneg_right hG hTnn
      _ = ∑ ω ∈ G, r ω * (ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)) :=
          (Finset.sum_mul _ _ _)
      _ ≤ ∑ ω ∈ G, r ω * ((Real.logb 2 (Fintype.card St) + 1) *
            expect nullLaw (fun x => ((M ω).haltTime x : ℝ))) :=
          Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hT ω hω) (hr0 ω)
      _ ≤ ∑ ω, r ω * ((Real.logb 2 (Fintype.card St) + 1) *
            expect nullLaw (fun x => ((M ω).haltTime x : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
            mul_nonneg (hr0 ω) (mul_nonneg hLnn (hEnn ω))
      _ = (Real.logb 2 (Fintype.card St) + 1) *
          ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
  calc Δ / 2 * ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)
      = Δ / 2 * (ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)) := by ring
    _ ≤ _ := hkey

end GwExponent.Algebra

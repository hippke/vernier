-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumWindow
import GwExponent.Algebra.WchSpread
import GwExponent.Algebra.ProdChi2Chirp

/-!
# Semi-coherent sensitivity law for the chirp (package `DsumChirp`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC); per-time chirp energy `chirp_blockChi2_le`
(ProdChi2Chirp), as used by `wch_chirp_spread_times` (WchChirp).

Normalisation (`Streaming.Defs`): `n = m³` sample times, two letters per time (`CIdx m = Fin (m³) × Fin 2`); the two letters of one
time carry `μ² = h²/n` together, so a letter set whose times lie in `S` has window chi-square `≤ exp(|S| h²/n) - 1`.

Statements (`m ≥ 1`, `Q = |κ|` segments, pairwise disjoint letter sets `A q`, `f q` depending only on `A q`, `0 < Var₀ (∑ f_q)`,
`0 < c`, `∑ f_q` `(c, K)`-spread for `chirpMean m h`, any `K`; no hypothesis on the chirp):
* `dsum_chirp_chi2_le`: if the letters of `A q` have times in `S q` and `|S q| ≤ L`, then at every label
  `dsumChi2 A (chirpMean m h θ) ≤ Q (exp(L h²/m³) - 1)`.
* `dsum_chirp_spread_times`: segments of at most `L` sample times each: `c² ≤ Q (exp(L h²/m³) - 1)`.
* `dsum_chirp_spread_letters`: segments of at most `L` letters each: `c² ≤ Q (exp(L h²/m³) - 1)`.
In words: a stack of `Q` short segments needs `Q (e^(L h²/n) - 1) ≥ c²`: the semi-coherent sensitivity law
(for `Q = 1` this is `wch_chirp_spread_times`: `ln(1 + c²) ≤ L h²/n`).

Proof plan.
1. `dsum_chirp_chi2_le`: `unfold dsumChi2`; the right side is `∑ q ∈ univ, (exp(L h²/m³) - 1)` (`Finset.sum_const`, `card_univ`,
   `nsmul_eq_mul`); `Finset.sum_le_sum`: for each `q`, `chirp_blockChi2_le m hm h θ (A q) (S q) (hAS q)` (unfold `blockChi2`) and
   `Real.exp_le_exp.mpr`: `h² |S q| / m³ ≤ L h²/m³` from `(hL q)` cast (`Nat.cast_le`), `mul_le_mul_of_nonneg_left (sq_nonneg h)`,
   `div_le_div_of_nonneg_right _ (by positivity)` (`(m:ℝ)^3 > 0` from `hm`), and `ring_nf`/`mul_comm` to match `L * h^2`.
2. `dsum_chirp_spread_times`: `by_contra hlt; rw [not_le] at hlt` (`Q (e - 1) < c²`). Write `σ = nullVar (dsumF f) > 0`.
   For every `θ`: `shift² ≤ dsumChi2 · σ ≤ Q(e - 1) σ < c² σ` (`dsum_window_chi2`, step 1, `mul_le_mul_of_nonneg_right`,
   `mul_lt_mul_of_pos_right`), hence `shift θ ≤ |shift θ| = √(shift²) < √(c² σ) = c √σ`
   (`Real.sqrt_lt_sqrt`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul (sq_nonneg c)`, `Real.sqrt_sq hc.le`, `le_abs_self`).
   Then `gap = eθ (shift ·) < c √σ` by `wch_eθ_lt (by positivity) _` (WchSpread), contradicting `hsp.1 : c √σ ≤ gap`.
3. `dsum_chirp_spread_letters`: step 2 with `S q = (A q).image Prod.fst` (`Finset.mem_image_of_mem`),
   `|S q| ≤ |A q| ≤ L` (`Finset.card_image_le.trans (hL q)`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Chirp: the sum of the segments' window chi-squares is at most `Q (exp(L h²/m³) - 1)`. -/
theorem dsum_chirp_chi2_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) {A : κ → Finset (CIdx m)}
    {S : κ → Finset (Fin (m ^ 3))} (hAS : ∀ q, ∀ i ∈ A q, i.1 ∈ S q) {L : ℕ} (hL : ∀ q, (S q).card ≤ L) :
    dsumChi2 A (chirpMean m h θ) ≤ (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hterm : ∀ q, ∏ i ∈ A q, (1 + chirpMean m h θ i ^ 2) - 1 ≤ Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1 := by
    intro q
    have hc : ((S q).card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (hL q)
    have hLh : h ^ 2 * ((S q).card : ℝ) ≤ (L : ℝ) * h ^ 2 := by
      rw [mul_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_left hc (sq_nonneg h)
    have hdiv : h ^ 2 * ((S q).card : ℝ) / (m : ℝ) ^ 3 ≤ (L : ℝ) * h ^ 2 / (m : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hLh hn.le
    have h1 := chirp_blockChi2_le m hm h θ (A q) (S q) (hAS q)
    have h2 := Real.exp_le_exp.mpr hdiv
    unfold blockChi2 at h1
    linarith
  unfold dsumChi2
  calc ∑ q, (∏ i ∈ A q, (1 + chirpMean m h θ i ^ 2) - 1)
      ≤ ∑ _q : κ, (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) :=
        sum_le_sum (fun q _ => hterm q)
    _ = (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- Semi-coherent sensitivity law, segments of at most `L` sample times. -/
theorem dsum_chirp_spread_times (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A : κ → Finset (CIdx m)} (hA : DsumDisj A)
    {S : κ → Finset (Fin (m ^ 3))} (hAS : ∀ q, ∀ i ∈ A q, i.1 ∈ S q) {L : ℕ} (hL : ∀ q, (S q).card ≤ L)
    {f : κ → (CIdx m → Bool) → ℝ} (hf : ∀ q, DepOn (A q) (f q)) (hσ : 0 < nullVar (dsumF f))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (dsumF f) c K) :
    c ^ 2 ≤ (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
  by_contra hlt
  rw [not_le] at hlt
  -- every label: the shift is below c √σ, contradicting the spread condition on the gap
  have hcσ : 0 < c * Real.sqrt (nullVar (dsumF f)) := mul_pos hc (Real.sqrt_pos.mpr hσ)
  have hsq : Real.sqrt (nullVar (dsumF f)) ^ 2 = nullVar (dsumF f) := Real.sq_sqrt hσ.le
  have hsmall : ∀ θ : Label m,
      shift (chirpMean m h) (dsumF f) θ ^ 2 < c ^ 2 * nullVar (dsumF f) := by
    intro θ
    calc shift (chirpMean m h) (dsumF f) θ ^ 2
        ≤ dsumChi2 A (chirpMean m h θ) * nullVar (dsumF f) :=
          dsum_window_chi2 (chirpMean m h) hA hf θ
      _ ≤ ((Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1)) * nullVar (dsumF f) :=
          mul_le_mul_of_nonneg_right (dsum_chirp_chi2_le m hm h θ hAS hL) hσ.le
      _ < c ^ 2 * nullVar (dsumF f) := mul_lt_mul_of_pos_right hlt hσ
  have hlt' : ∀ θ : Label m, shift (chirpMean m h) (dsumF f) θ < c * Real.sqrt (nullVar (dsumF f)) := by
    intro θ
    have h3 : shift (chirpMean m h) (dsumF f) θ ^ 2 < (c * Real.sqrt (nullVar (dsumF f))) ^ 2 := by
      rw [mul_pow, hsq]
      exact hsmall θ
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 hcσ.le)
  have hgap : gap (chirpMean m h) (dsumF f) < c * Real.sqrt (nullVar (dsumF f)) :=
    wch_eθ_lt hcσ hlt'
  linarith [hsp.1]

/-- Semi-coherent sensitivity law, segments of at most `L` letters: a stack of `Q` short segments needs
`Q (e^(L h²/n) - 1) ≥ c²`. -/
theorem dsum_chirp_spread_letters (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A : κ → Finset (CIdx m)} (hA : DsumDisj A)
    {L : ℕ} (hL : ∀ q, (A q).card ≤ L)
    {f : κ → (CIdx m → Bool) → ℝ} (hf : ∀ q, DepOn (A q) (f q)) (hσ : 0 < nullVar (dsumF f))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (dsumF f) c K) :
    c ^ 2 ≤ (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
  exact dsum_chirp_spread_times m hm h hA (S := fun q => (A q).image Prod.fst)
    (fun q i hi => Finset.mem_image_of_mem Prod.fst hi) (L := L)
    (fun q => le_trans Finset.card_image_le (hL q)) hf hσ hc hsp

end GwExponent.Algebra

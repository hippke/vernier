-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinAdv
import GwExponent.Algebra.WinSumSize
import GwExponent.Algebra.ProdMain

/-!
# Products over disjoint intervals at any position: headline theorems (package `WinMain`)

Headline results of part `Win` (proved in the packages, listed here):
* `int_boxCount` (WinBox): torus box count `Cbox8 ρ² n⁶` for 8-tuples from any interval window, uniformly in its
  position (FACTORS Lemma 1.1 (c), box-count form).
* `window_frame_interval` (WinFrame): FACTORS Lemma 1.1 (c), `Fr_k(A) ≤ 729 Cbox8 (ρh²)^k / (ρ⁶ m⁶)` for every
  interval window `A = [a, a + nA)` and `k ≥ 8`: the hypothesis `hfr` of `prod_window_size_gen` (ProdMain).
* `l1Adv_chirp_interval` (WinAdv): FACTORS (3.0) on any interval window.
This file restates the `Prod` size theorems for factors on arbitrary disjoint intervals, each with its own
`N_A = ρ_t⁶ n²` and energy `ρ_t h²`, and no hypothesis on the chirp (FACTORS Cor 3.1' (b), Thm 3.1, Thm 3.2 for
intervals, finite form):
* `prod_interval_size`: `(c/K^{k-1})² ≤ ∏_t (advB_t N')² (s_t + 1)`, `advB_t = advB (729 Cbox8) (nA_t h²/m³)
  (nA_t⁶/m¹²) ρ J1_t` (`prod_window_size_gen` with `hfr` discharged; `prod_chirp_size` is the full-frame form);
* `sumprod_interval_size`: sums of `R` products of two separately computed interval factors (Thm 3.2, k = 2):
  `2c ≤ K N ∑_r ((advB_{a_r} N')² (s_{a_r} + 1) + (advB_{b_r} N')² (s_{b_r} + 1))`.
Disjointness of the letter sets of two windows follows from disjointness of the index ranges (`intSet_disjoint`).

Proof plan (assembly only).
1. `prod_interval_size`: `prod_window_size_gen (chirpMean m h) s hs (fun t => intSet m (a t) (nA t)) hdisj q hq hσ
   (fun _ => 729 * Cbox8) (fun t => nA t * h²/m³) (fun t => nA t⁶/m¹²)` with `hC0`, `hH`, `hD` by `positivity`
   (`hD` uses `hnA t ht`, `1 ≤ m`) and `hfr := fun t ht k hk => window_frame_interval hm (hnA t ht) (hwin t ht) h k hk`;
   all other arguments are passed through. Tested by the designer (compiles against the frozen statements):
   `
   have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
   exact prod_window_size_gen (chirpMean m h) s hs (fun t => intSet m (a t) (nA t)) hdisj q hq hσ
     (fun _ => 729 * (Cbox8 : ℝ)) (fun t => (nA t : ℝ) * h ^ 2 / (m : ℝ) ^ 3)
     (fun t => (nA t : ℝ) ^ 6 / (m : ℝ) ^ 12) (fun _ _ => by positivity) (fun _ _ => by positivity)
     (fun t ht => by have := hnA t ht; have h1 : (0:ℝ) < nA t := by exact_mod_cast this
                     positivity)
     (fun t ht k hk => window_frame_interval hm (hnA t ht) (hwin t ht) h k hk) J1 hFL ρ R sz hsz hR hdec hc hsp
   `
2. `sumprod_interval_size`: `sumprod_l1Adv (chirpMean m h) (fun r => intSet m (aA r) (nAA r))
   (fun r => intSet m (aB r) (nAB r)) hAB a b ha hb hσa hσb t hσT hNP hc hsp` gives `c ≤ K N ∑ γa γb`;
   per factor `l1Adv_chirp_interval` (with `hnAA r`, `hwinA r`, `ha r`, …) gives `γ ≤ (advB · N') √(s + 1)`
   (reassociate `advB * N' * √ = (advB * N') * √` by `mul_assoc`/`ring`); `γ ≥ 0` (`l1Adv`: `eθ |·| ≥ 0`
   (`Finset.sum_nonneg`, `div_nonneg`), `√ ≥ 0`); `K ≥ 0`: from `hsp.1` and `hc`, `hσT`, `gap > 0`, then
   `0 ≤ eθ (shift²) ≤ K gap²` (`hsp.2`) with `gap² > 0` (`nonneg_of_mul_nonneg_left` or `by_contra` + `nlinarith`);
   `N ≥ 0`: the left side of `hNP` is `≥ 0` (`Finset.sum_nonneg`, `abs_nonneg`, `Real.sqrt_nonneg`) and
   `√(nullVar T) > 0` (`Real.sqrt_pos.2 hσT`), so `0 ≤ N` (`nonneg_of_mul_nonneg_left`… or `by_contra`+`nlinarith`);
   conclude with `sumprod_size_var`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `l1Adv` is nonnegative: an average of absolute values divided by a square root. -/
private lemma wm_l1Adv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) : 0 ≤ l1Adv μ f := by
  unfold l1Adv eθ
  exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _)

variable {κ : Type*} [DecidableEq κ]

theorem prod_interval_size (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s : Finset κ) (hs : s.Nonempty) (a nA : κ → ℕ)
    (hnA : ∀ t ∈ s, 1 ≤ nA t) (hwin : ∀ t ∈ s, a t + nA t ≤ m ^ 3)
    (hdisj : (s : Set κ).PairwiseDisjoint (fun t => intSet m (a t) (nA t)))
    (q : κ → (CIdx m → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (intSet m (a t) (nA t)) (q t))
    (hσ : ∀ t ∈ s, 0 < nullVar (q t)) (J1 : κ → ℕ)
    (hFL : ∀ t ∈ s, ∀ S : Finset (CIdx m), walsh (q t) S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1 t))
    (ρ : ℕ → ℝ) (R : κ → ℕ → ℕ) (sz : κ → ℝ) (hsz : ∀ t ∈ s, 0 ≤ sz t) {N' : ℝ}
    (hR : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), (R t j : ℝ) ≤ ρ j * (sz t + 1))
    (hdec : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), ∀ χ : CIdx m → Fin j, ∃ (K : ℕ)
        (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R t j) (colTensor (q t) χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N' * Real.sqrt (nullVar (q t)))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    (c / K ^ (s.card - 1)) ^ 2 ≤
      ∏ t ∈ s, ((advB (729 * (Cbox8 : ℝ)) ((nA t : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nA t : ℝ) ^ 6 / (m : ℝ) ^ 12)
        ρ (J1 t) * N') ^ 2 * (sz t + 1)) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC : (0:ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  exact prod_window_size_gen (chirpMean m h) s hs (fun t => intSet m (a t) (nA t)) hdisj q hq hσ
    (fun _ => 729 * (Cbox8 : ℝ)) (fun t => (nA t : ℝ) * h ^ 2 / (m : ℝ) ^ 3)
    (fun t => (nA t : ℝ) ^ 6 / (m : ℝ) ^ 12) (fun _ _ => hC) (fun t _ => by positivity)
    (fun t ht => by
      have h1 : (0:ℝ) < (nA t : ℝ) := by exact_mod_cast (hnA t ht)
      exact div_pos (pow_pos h1 6) (pow_pos hm0 12))
    (fun t ht k hk => window_frame_interval hm (hnA t ht) (hwin t ht) h k hk) J1 hFL ρ R sz hsz hR hdec
    hc hsp

theorem sumprod_interval_size (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {Rn : ℕ} (aA nAA aB nAB : Fin Rn → ℕ)
    (hnAA : ∀ r, 1 ≤ nAA r) (hnAB : ∀ r, 1 ≤ nAB r) (hwinA : ∀ r, aA r + nAA r ≤ m ^ 3)
    (hwinB : ∀ r, aB r + nAB r ≤ m ^ 3)
    (hAB : ∀ r, Disjoint (intSet m (aA r) (nAA r)) (intSet m (aB r) (nAB r)))
    (a b : Fin Rn → (CIdx m → Bool) → ℝ) (ha : ∀ r, DepOn (intSet m (aA r) (nAA r)) (a r))
    (hb : ∀ r, DepOn (intSet m (aB r) (nAB r)) (b r)) (hσa : ∀ r, 0 < nullVar (a r))
    (hσb : ∀ r, 0 < nullVar (b r)) (t : Fin Rn → ℝ) {J1 : ℕ}
    (hFLa : ∀ r, ∀ S : Finset (CIdx m), walsh (a r) S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (hFLb : ∀ r, ∀ S : Finset (CIdx m), walsh (b r) S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (Ra Rb : Fin Rn → ℕ → ℕ) (sa sb : Fin Rn → ℝ) (hsa : ∀ r, 0 ≤ sa r) (hsb : ∀ r, 0 ≤ sb r)
    {N' N c K : ℝ}
    (hRa : ∀ r, ∀ j ∈ Icc 24 J1, (Ra r j : ℝ) ≤ ρ j * (sa r + 1))
    (hRb : ∀ r, ∀ j ∈ Icc 24 J1, (Rb r j : ℝ) ≤ ρ j * (sb r + 1))
    (hdeca : ∀ r, ∀ j ∈ Icc 24 J1, ∀ χ : CIdx m → Fin j, ∃ (K : ℕ)
        (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
        IsCutDecomp (Ra r j) (colTensor (a r) χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N' * Real.sqrt (nullVar (a r)))
    (hdecb : ∀ r, ∀ j ∈ Icc 24 J1, ∀ χ : CIdx m → Fin j, ∃ (K : ℕ)
        (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
        IsCutDecomp (Rb r j) (colTensor (b r) χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N' * Real.sqrt (nullVar (b r)))
    (hσT : 0 < nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)))
    (hNP : ∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)) ≤
      N * Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))))
    (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) c K) :
    2 * c ≤ K * N * ∑ r,
      ((advB (729 * (Cbox8 : ℝ)) ((nAA r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAA r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N') ^ 2
          * (sa r + 1) +
        (advB (729 * (Cbox8 : ℝ)) ((nAB r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAB r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N') ^ 2
          * (sb r + 1)) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt : 0 < Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))) :=
    Real.sqrt_pos.mpr hσT
  have hgap : 0 < gap (chirpMean m h) (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) :=
    lt_of_lt_of_le (mul_pos hc hsqrt) hsp.1
  -- the spread constant is nonnegative
  have hK : 0 ≤ K := by
    by_contra hK
    have hK' := not_le.mp hK
    have h1 : K * gap (chirpMean m h) (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hK' (pow_pos hgap 2)
    have h2 : 0 ≤ eθ (fun θ => shift (chirpMean m h)
        (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x)) θ ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    linarith [hsp.2]
  -- the norming constant is nonnegative
  have hN : 0 ≤ N := by
    by_contra hN
    have hN' := not_le.mp hN
    have h1 : N * Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))) < 0 :=
      mul_neg_of_neg_of_pos hN' hsqrt
    have h2 : 0 ≤ ∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)) :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  -- the cross term is controlled by the product of the two l1 advantages
  have hmain := sumprod_l1Adv (chirpMean m h) (fun r => intSet m (aA r) (nAA r))
    (fun r => intSet m (aB r) (nAB r)) hAB a b ha hb hσa hσb t hσT hNP hc hsp
  -- each factor, from its interval window
  have hA : ∀ r, l1Adv (chirpMean m h) (a r) ≤
      advB (729 * (Cbox8 : ℝ)) ((nAA r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAA r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N'
        * Real.sqrt (sa r + 1) := fun r =>
    l1Adv_chirp_interval hm (hnAA r) (hwinA r) h (a r) (ha r) (hσa r) (hFLa r) ρ (Ra r) (hsa r)
      (hRa r) (hdeca r)
  have hB : ∀ r, l1Adv (chirpMean m h) (b r) ≤
      advB (729 * (Cbox8 : ℝ)) ((nAB r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAB r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N'
        * Real.sqrt (sb r + 1) := fun r =>
    l1Adv_chirp_interval hm (hnAB r) (hwinB r) h (b r) (hb r) (hσb r) (hFLb r) ρ (Rb r) (hsb r)
      (hRb r) (hdecb r)
  exact sumprod_size_var (fun r => l1Adv (chirpMean m h) (a r)) (fun r => l1Adv (chirpMean m h) (b r))
    (fun r => advB (729 * (Cbox8 : ℝ)) ((nAA r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAA r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N')
    (fun r => advB (729 * (Cbox8 : ℝ)) ((nAB r : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nAB r : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 * N')
    sa sb (fun r => wm_l1Adv_nonneg _ _) (fun r => wm_l1Adv_nonneg _ _) hsa hsb hK hN hA hB hmain

end GwExponent.Algebra

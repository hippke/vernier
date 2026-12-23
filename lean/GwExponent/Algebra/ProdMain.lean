-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdBlockCor
import GwExponent.Algebra.ProdThm22
import GwExponent.Algebra.ProdThm32
import GwExponent.Algebra.ProdSize
import GwExponent.Algebra.ProdAdvChirp

/-!
# Detectors built as products over disjoint blocks: headline theorems (package `ProdMain`)

Headline results of part `Prod` (proved in the packages, listed here):
* `block_bound`, `block_shift_bound` (ProdBlock): ATTACK2 Prop 1.1, generic. `chirp_block_bound`,
  `chirp_block_short`, `chirp_block_adv`, `chirp_sumprod_bound` (ProdBlockCor): Cor 1.2 for the chirp.
* `qNorm_prod_le`, `qNorm_mono`, `qMass_sum_le`, `delta_le_qNorm`: FACTORS Lemma 2.1 (a)-(d).
* `prod_l1Adv_ge` (ProdThm22): FACTORS Thm 2.2; `sumprod_l1Adv` (ProdThm32): Thm 3.2 (3.2) for `k = 2`.
* `win_frame` (ProdWinFrame): FACTORS Lemma 1.1 (b); `frameBound_zeroOut` (ProdZeroOut): Lemma 1.1 (a).
* `degree_bound_gen` (ProdDegGen): Thm 1.2 for any mean family with a geometric frame.
This file: size bounds (Thm 3.1, Thm 3.2 size form) with the factor hypotheses in the form of the `Cut` headline
lemmas (H2_j as a cut decomposition of every colour-coded tensor, ranks `R_j ≤ ρ_j (s + 1)`), so that `Circ` can
instantiate them with `ρ_j = 2^{c_H j}` (hamilton Lemma 3.3).
* `prod_chirp_size`: centred product of `k ≥ 1` factors on disjoint blocks (any letter sets; full frame,
  Lemma 1.1 (a)), `(c, K)`-spread with `c > 0`: `(c/K^{k-1})² ≤ ∏_t (advB_t N')² (s_t + 1)`.
* `prod_window_size_gen`: the same for any mean family, with a window frame for each factor's block as a hypothesis
  (`hfr`; for off-centre intervals this is FACTORS Lemma 1.1 (c), NOT proved: named hypothesis).
* `sumprod_chirp_size`: sums of `R` products of two separately computed factors (Thm 3.2, k = 2):
  `2 c ≤ K N (advB N')² ∑_r (s_{a_r} + s_{b_r} + 2)`, i.e. `S + 2R ≥ 2c / (K N (advB N')²)`.

Proof plan (assembly only).
1. `prod_window_size_gen`: for each `t`, `l1Adv μ (q t) = l1Adv (zeroOut (B t) μ) (q t)` (`l1Adv_zeroOut`) and
   `l1Adv_le_advB` (with `hfr t`) gives `γ_t ≤ (advB_t N') √(s_t + 1)`. `prod_l1Adv_ge` gives
   `c / K^{k-1} ≤ ∏ γ_t`; `K ≥ 0` (from `IsSpread.2` and `gap ≥ c σ_T > 0`, `σ_T = ∏ σ_t` by
   `prod_centre_nullVar`), so `G = c/K^{k-1} ≥ 0`; `γ_t ≥ 0` (`l1Adv`: `eθ |·| ≥ 0`, `√ ≥ 0`); `prod_size`.
2. `prod_chirp_size`: as step 1 with `l1Adv_chirp_full` in place of the window bound (no `zeroOut` needed).
3. `sumprod_chirp_size`: `sumprod_l1Adv`, `l1Adv_chirp_full` for every `a_r`, `b_r`, `sumprod_size`
   (`K ≥ 0` as in step 1, `N ≥ 0` from (NP) and `σ_T > 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [DecidableEq κ]

/-- `l1Adv` is nonnegative: a mean absolute shift divided by a square root. -/
private lemma pm_l1Adv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) : 0 ≤ l1Adv μ f := by
  unfold l1Adv
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  unfold eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- A `(c, K)`-spread detector with `c > 0` and positive null variance has `K ≥ 0`:
the mean shift is positive, and `E shift² ≤ K gap²` with `E shift² ≥ 0`. -/
private lemma pm_spread_K_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar f)
    (hsp : IsSpread μ f c K) : 0 ≤ K := by
  obtain ⟨h1, h2⟩ := hsp
  have hpos : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.mpr hσ)) h1
  have hnn : 0 ≤ eθ (fun θ => shift μ f θ ^ 2) := by
    unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun θ _ => sq_nonneg _) (Nat.cast_nonneg _)
  by_contra hK
  push_neg at hK
  have hneg : K * gap μ f ^ 2 < 0 := mul_neg_of_neg_of_pos hK (pow_pos hpos 2)
  linarith

/-- Core of the product bound: `(c / K^{k-1})² ≤ ∏_t b_t² (s_t + 1)` once every factor satisfies
`γ₁(q_t) ≤ b_t √(s_t + 1)`. Uses `prod_l1Adv_ge` (FACTORS Thm 2.2 (ii)) and `prod_size` (Thm 3.1). -/
private lemma pm_prod_size_core {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t))
    (hσ : ∀ t ∈ s, 0 < nullVar (q t)) (b sz : κ → ℝ) (hsz : ∀ t ∈ s, 0 ≤ sz t)
    (hb : ∀ t ∈ s, l1Adv μ (q t) ≤ b t * Real.sqrt (sz t + 1))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread μ (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    (c / K ^ (s.card - 1)) ^ 2 ≤ ∏ t ∈ s, (b t ^ 2 * (sz t + 1)) := by
  have hnull : nullVar (fun x => ∏ t ∈ s, centre (q t) x) = ∏ t ∈ s, nullVar (q t) :=
    prod_centre_nullVar s hs B hdisj q hq
  have hnullpos : 0 < nullVar (fun x => ∏ t ∈ s, centre (q t) x) := by
    rw [hnull]
    exact Finset.prod_pos hσ
  have hK : 0 ≤ K := pm_spread_K_nonneg μ _ hc hnullpos hsp
  have hG : 0 ≤ c / K ^ (s.card - 1) := div_nonneg hc.le (pow_nonneg hK _)
  have hlow : c / K ^ (s.card - 1) ≤ ∏ t ∈ s, l1Adv μ (q t) :=
    prod_l1Adv_ge μ s hs B hdisj q hq hσ hc hsp
  exact prod_size s (fun t => l1Adv μ (q t)) b sz (fun t _ => pm_l1Adv_nonneg μ (q t)) hsz hb hG hlow

theorem prod_window_size_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t))
    (hσ : ∀ t ∈ s, 0 < nullVar (q t)) (C0 H Dn : κ → ℝ) (hC0 : ∀ t ∈ s, 0 ≤ C0 t) (hH : ∀ t ∈ s, 0 ≤ H t)
    (hD : ∀ t ∈ s, 0 < Dn t)
    (hfr : ∀ t ∈ s, ∀ k, 8 ≤ k → FrameBound (zeroOut (B t) μ) k (C0 t * H t ^ k / Dn t))
    (J1 : κ → ℕ)
    (hFL : ∀ t ∈ s, ∀ S : Finset ι, walsh (q t) S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1 t))
    (ρ : ℕ → ℝ) (R : κ → ℕ → ℕ) (sz : κ → ℝ) (hsz : ∀ t ∈ s, 0 ≤ sz t) {N' : ℝ}
    (hR : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), (R t j : ℝ) ≤ ρ j * (sz t + 1))
    (hdec : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), ∀ χ : ι → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → ι) → ℝ)
        (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R t j) (colTensor (q t) χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N' * Real.sqrt (nullVar (q t)))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread μ (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    (c / K ^ (s.card - 1)) ^ 2 ≤ ∏ t ∈ s, ((advB (C0 t) (H t) (Dn t) ρ (J1 t) * N') ^ 2 * (sz t + 1)) := by
  have hb : ∀ t ∈ s, l1Adv μ (q t) ≤ advB (C0 t) (H t) (Dn t) ρ (J1 t) * N' * Real.sqrt (sz t + 1) := by
    intro t ht
    rw [← l1Adv_zeroOut μ (hq t ht)]
    exact l1Adv_le_advB (zeroOut (B t) μ) (hC0 t ht) (hH t ht) (hD t ht) (hfr t ht) (q t) (hσ t ht)
      (hFL t ht) ρ (R t) (hsz t ht) (hR t ht) (hdec t ht)
  exact pm_prod_size_core μ s hs B hdisj q hq hσ (fun t => advB (C0 t) (H t) (Dn t) ρ (J1 t) * N') sz hsz hb
    hc hsp

theorem prod_chirp_size (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s : Finset κ) (hs : s.Nonempty)
    (B : κ → Finset (CIdx m)) (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (CIdx m → Bool) → ℝ)
    (hq : ∀ t ∈ s, DepOn (B t) (q t)) (hσ : ∀ t ∈ s, 0 < nullVar (q t)) (J1 : κ → ℕ)
    (hFL : ∀ t ∈ s, ∀ S : Finset (CIdx m), walsh (q t) S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1 t))
    (ρ : ℕ → ℝ) (R : κ → ℕ → ℕ) (sz : κ → ℝ) (hsz : ∀ t ∈ s, 0 ≤ sz t) {N' : ℝ}
    (hR : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), (R t j : ℝ) ≤ ρ j * (sz t + 1))
    (hdec : ∀ t ∈ s, ∀ j ∈ Icc 24 (J1 t), ∀ χ : CIdx m → Fin j, ∃ (K : ℕ)
        (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R t j) (colTensor (q t) χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N' * Real.sqrt (nullVar (q t)))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (fun x => ∏ t ∈ s, centre (q t) x) c K) :
    (c / K ^ (s.card - 1)) ^ 2 ≤
      ∏ t ∈ s, ((advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ (J1 t) * N') ^ 2 * (sz t + 1)) := by
  refine pm_prod_size_core (chirpMean m h) s hs B hdisj q hq hσ
    (fun t => advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ (J1 t) * N') sz hsz ?_ hc hsp
  intro t ht
  exact l1Adv_chirp_full m hm h (q t) (hσ t ht) (hFL t ht) ρ (R t) (hsz t ht) (hR t ht) (hdec t ht)

theorem sumprod_chirp_size (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {Rn : ℕ} (A B : Fin Rn → Finset (CIdx m))
    (hAB : ∀ r, Disjoint (A r) (B r)) (a b : Fin Rn → (CIdx m → Bool) → ℝ) (ha : ∀ r, DepOn (A r) (a r))
    (hb : ∀ r, DepOn (B r) (b r)) (hσa : ∀ r, 0 < nullVar (a r)) (hσb : ∀ r, 0 < nullVar (b r))
    (t : Fin Rn → ℝ) {J1 : ℕ}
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
    2 * c ≤ K * N * (advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ J1 * N') ^ 2 *
      ∑ r, (sa r + sb r + 2) := by
  have hK : 0 ≤ K := pm_spread_K_nonneg (chirpMean m h) _ hc hσT hsp
  have hsqrt : 0 < Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))) :=
    Real.sqrt_pos.mpr hσT
  have hN : 0 ≤ N := by
    have hsum : 0 ≤ ∑ r, |t r| * Real.sqrt (nullVar (a r)) * Real.sqrt (nullVar (b r)) :=
      Finset.sum_nonneg fun r _ => by positivity
    by_contra hneg
    push_neg at hneg
    have : N * Real.sqrt (nullVar (fun x => ∑ r, t r * (centre (a r) x * centre (b r) x))) < 0 :=
      mul_neg_of_neg_of_pos hneg hsqrt
    linarith
  have hL := sumprod_l1Adv (chirpMean m h) A B hAB a b ha hb hσa hσb t hσT hNP hc hsp
  have hba : ∀ r, l1Adv (chirpMean m h) (a r) ≤
      advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ J1 * N' * Real.sqrt (sa r + 1) := fun r =>
    l1Adv_chirp_full m hm h (a r) (hσa r) (hFLa r) ρ (Ra r) (hsa r) (hRa r) (hdeca r)
  have hbb : ∀ r, l1Adv (chirpMean m h) (b r) ≤
      advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ J1 * N' * Real.sqrt (sb r + 1) := fun r =>
    l1Adv_chirp_full m hm h (b r) (hσb r) (hFLb r) ρ (Rb r) (hsb r) (hRb r) (hdecb r)
  exact sumprod_size (fun r => l1Adv (chirpMean m h) (a r)) (fun r => l1Adv (chirpMean m h) (b r)) sa sb
    (fun r => pm_l1Adv_nonneg _ _) (fun r => pm_l1Adv_nonneg _ _) hsa hsb
    (b := advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ J1 * N') hK hN hba hbb hL

end GwExponent.Algebra

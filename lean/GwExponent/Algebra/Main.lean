-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.MeanShiftLR
import GwExponent.Algebra.SpreadCriteria
import GwExponent.Algebra.DegreeWindow
import GwExponent.Algebra.OrderedLiftChirp
import GwExponent.Algebra.ChirpAsymp
import GwExponent.Algebra.SortedLift
import GwExponent.Algebra.ROABPRank

/-!
# Polynomial detectors for the Boolean chirp: headline theorems (part A)

Source: `LOWER.md` sect. 1-2.

* `roabp_spread_bound` (Cor. 2.2, generic mean family): a well-formed ROABP in **any** variable order, with
  arbitrary univariate polynomial edge labels, computing a `(c, K)`-spread detector (`σ > 0`) has
  `η² ≤ 4 K K₈ (#vertices + 1)` whenever the explicit error condition holds.
  Proof: `ordered_lift_spread` with `g = sortedLift P.pos P.cubeFun`, `k₀ = 1`, `G₁ = 1`
  (`sortedLift_supported`, `sortedLift_isLift`, `sortedLift_normSq`, `pos_injective`; `scaleLen 1 g = g`),
  and `ROABP.hankelRank_le`.
* `roabp_chirp_bound`: the chirp instance (`K₈ = 729 C h¹⁶/m⁶` from `chirp_frame`, `K_j = 260 h^{2j}/m`,
  `H = h²`, `η = 1/2`): `m⁶ ≤ 16 · 729 · C · K · h¹⁶ · (#vertices + 1)`, i.e. `#vertices ≥ n²/(C' K h¹⁶)`.
* `roabp_chirp_asymp`: the same with `h = (log n)^a` and the error condition discharged for `m ≥ N₀(a, c)`
  (`roabp_params`).
* `ordered_lift_chirp_asymp` (Thm 2.1): lifts with `‖g^{(j)}‖ ≤ n^B k₀^j σ`, length `≤ n^B`, `k₀ ≤ n^κ`:
  `n^{2-16κ} ≤ 4 · 729 · C · K · L^{2b+16a} · r` for `m ≥ N₀(a, B, κ, c)`, with `b = b(a, B, κ)`.
  Proof: `lift_params`, `scaled_norm_le`, `ordered_lift_chirp` with `η = L^{-b}`, `k₀¹⁶ ≤ n^{16κ}`
  (`Real.rpow_natCast`, `Real.rpow_mul`).
All chirp theorems assume the box count `ChirpBoxCount8 C` (ORDERED.md sect. 1), the only analytic input left.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- A `(c, K)`-spread detector with `σ > 0` and `c > 0` has `K ≥ 0`: the gap is positive and
`E_θ ΔF² ≥ 0`, so `0 ≤ K · gap²` with `gap² > 0`. -/
private lemma spread_K_nonneg {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    {μ : Θ → ι → ℝ} {f : (ι → Bool) → ℝ} {c K : ℝ}
    (hσ : 0 < nullVar f) (hc : 0 < c) (h : IsSpread μ f c K) : 0 ≤ K := by
  have hsq : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hgap : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc hsq) h.1
  have hnn : 0 ≤ eθ (fun θ => shift μ f θ ^ 2) := by
    unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun θ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ K * gap μ f ^ 2 := le_trans hnn h.2
  by_contra hK
  rw [not_le] at hK
  have : K * gap μ f ^ 2 < 0 := mul_neg_of_neg_of_pos hK (pow_pos hgap 2)
  linarith

theorem roabp_spread_bound {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) (P : ROABP ι V) (hP : P.WF) {H K8 η c K : ℝ}
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hσ : 0 < nullVar P.cubeFun) (hc : 0 < c)
    (hspread : IsSpread μ P.cubeFun c K) (s : ℕ) (Klow : ℕ → ℝ)
    (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j))
    (herr : ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) +
        16 * (max 1 (1 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * 1 ≤ c / 2) :
    η ^ 2 ≤ 4 * K * K8 * ((Fintype.card V : ℝ) + 1) := by
  have hK : 0 ≤ K := spread_K_nonneg hσ hc hspread
  have hpos := ROABP.pos_injective P hP
  -- the sorted lift is its own rescaling at `k₀ = 1`, with `‖g‖² = σ²`
  have hnorm : Real.sqrt (normSqUpTo (scaleLen 1 (sortedLift P.pos P.cubeFun)) (Fintype.card ι)) ≤
      1 * Real.sqrt (nullVar P.cubeFun) := by
    have h1 : scaleLen 1 (sortedLift P.pos P.cubeFun) = sortedLift P.pos P.cubeFun := by
      funext I
      simp [scaleLen]
    rw [h1, sortedLift_normSq P.pos hpos, one_mul]
  have key := ordered_lift_spread μ P.cubeFun (sortedLift P.pos P.cubeFun) (Fintype.card ι)
    (sortedLift_supported P.pos P.cubeFun) (sortedLift_isLift P.pos hpos P.cubeFun)
    (k0 := 1) (by norm_num) hH hH0 hK8 hF8 hη0 hη hσ hc hspread hnorm s Klow hlow herr
  have hr : ((hankelRank (sortedLift P.pos P.cubeFun) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
    exact_mod_cast ROABP.hankelRank_le P hP
  have h4 : 0 ≤ 4 * K * K8 := mul_nonneg (mul_nonneg (by norm_num) hK) hK8
  calc η ^ 2 ≤ 4 * K * 1 ^ 16 * K8 * ((hankelRank (sortedLift P.pos P.cubeFun) : ℕ) : ℝ) := key
    _ = (4 * K * K8) * ((hankelRank (sortedLift P.pos P.cubeFun) : ℕ) : ℝ) := by ring
    _ ≤ (4 * K * K8) * ((Fintype.card V : ℝ) + 1) := mul_le_mul_of_nonneg_left hr h4

theorem roabp_chirp_bound {C : ℝ} (hC0 : 0 ≤ C) (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ}
    (hh : 1 ≤ h) {V : Type*} [Fintype V] [DecidableEq V] (P : ROABP (CIdx m) V) (hP : P.WF) {c K : ℝ}
    (hσ : 0 < nullVar P.cubeFun) (hc : 0 < c) (hspread : IsSpread (chirpMean m h) P.cubeFun c K)
    (s : ℕ)
    (herr : ∑ j ∈ Ico 1 s, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
        16 * (max 1 (1 * h)) ^ 7 * (1 / 2 : ℝ) ^ (s / 8) * 1 ≤ c / 2) :
    (m : ℝ) ^ 6 ≤ 16 * 729 * C * K * h ^ 16 * ((Fintype.card V : ℝ) + 1) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have hK8 : 0 ≤ 729 * C * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (pow_nonneg hh0 _)) (pow_nonneg hmR.le _)
  -- degree-`j` frame constants `260 h^{2j}/m` from `chirp_oneSlot` and `frame_of_oneSlot`
  have hlow : ∀ j, 1 ≤ j → j < s → FrameBound (chirpMean m h) j (260 * h ^ (2 * j) / (m : ℝ)) := by
    intro j hj _
    have hF := frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
      (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj
    have e : 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1) = 260 * h ^ (2 * j) / (m : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [show k + 1 - 1 = k by omega]
      ring
    rw [e] at hF
    exact hF
  have hH : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  have hsq : Real.sqrt (h ^ 2) = h := Real.sqrt_sq hh0
  have herr' : ∑ j ∈ Ico 1 s, Real.sqrt ((fun j : ℕ => 260 * h ^ (2 * j) / (m : ℝ)) j / (j.factorial : ℝ)) +
      16 * (max 1 (1 * Real.sqrt (h ^ 2))) ^ 7 * (1 / 2 : ℝ) ^ (s / 8) * 1 ≤ c / 2 := by
    rw [hsq]
    simpa only [div_div] using herr
  have key := roabp_spread_bound (chirpMean m h) P hP hH (by positivity) hK8
    (chirp_frame hC m hm h 8 le_rfl) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hσ hc hspread s
    (fun j : ℕ => 260 * h ^ (2 * j) / (m : ℝ)) hlow herr'
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have e : 4 * K * (729 * C * h ^ (2 * 8) / (m : ℝ) ^ 6) * ((Fintype.card V : ℝ) + 1) * (m : ℝ) ^ 6
      = 4 * 729 * C * K * h ^ 16 * ((Fintype.card V : ℝ) + 1) := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_right key hm6.le
  linarith [h2, e]

theorem roabp_chirp_asymp {C : ℝ} (hC0 : 0 ≤ C) (hC : ChirpBoxCount8 C) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : ROABP (CIdx m) V), P.WF → ∀ K : ℝ,
        0 < nullVar P.cubeFun →
        IsSpread (chirpMean m (Real.log ((m : ℝ) ^ 3) ^ a)) P.cubeFun c K →
        (m : ℝ) ^ 6 ≤
          16 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * ((Fintype.card V : ℝ) + 1) := by
  obtain ⟨N0, hN0⟩ := roabp_params ha hc
  refine ⟨max N0 1, ?_⟩
  intro m hm V _ _ P hP K hσ hspread
  obtain ⟨hL, s, hs⟩ := hN0 m (le_trans (le_max_left _ _) hm)
  exact roabp_chirp_bound hC0 hC m (le_trans (le_max_right _ _) hm) hL P hP hσ hc hspread s hs

theorem ordered_lift_chirp_asymp {C : ℝ} (hC0 : 0 ≤ C) (hC : ChirpBoxCount8 C) {a B κ c : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc : 0 < c) :
    ∃ b N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ (f : (CIdx m → Bool) → ℝ) (g : List (CIdx m) → ℝ) (D : ℕ) (k0 K : ℝ),
        SupportedLen g D → (D : ℝ) ≤ ((m : ℝ) ^ 3) ^ B → IsLift f g →
        0 < k0 → k0 ≤ ((m : ℝ) ^ 3) ^ κ → 0 < nullVar f →
        IsSpread (chirpMean m (Real.log ((m : ℝ) ^ 3) ^ a)) f c K →
        (∀ j, lenNormSq g j ≤ (((m : ℝ) ^ 3) ^ B * k0 ^ j) ^ 2 * nullVar f) →
        ((m : ℝ) ^ 3) ^ (2 - 16 * κ) ≤
          4 * 729 * C * K * Real.log ((m : ℝ) ^ 3) ^ (2 * b + 16 * a) * hankelRank g := by
  obtain ⟨b, N0, hN0⟩ := lift_params ha hB hκ hc
  refine ⟨b, max N0 2, ?_⟩
  intro m hm f g D k0 K hsupp hD hlift hk0 hkk hσ hspread hg
  have hm2 : (2 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hL, hηle, hs⟩ := hN0 m (le_trans (le_max_left _ _) hm)
  obtain ⟨s, hs'⟩ := hs k0 hk0 hkk
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hlog : (1 : ℝ) < (m : ℝ) ^ 3 := by
    have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hmR 3
    norm_num at h8
    linarith
  have hL0 : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hlog
  have hLb : 0 < Real.log ((m : ℝ) ^ 3) ^ b := pow_pos hL0 b
  have hη0 : 0 < (Real.log ((m : ℝ) ^ 3) ^ b)⁻¹ := inv_pos.mpr hLb
  have hA0 : 0 ≤ Real.log ((m : ℝ) ^ 3) ^ a := by linarith
  have hK : 0 ≤ K := spread_K_nonneg hσ hc hspread
  have hG := scaled_norm_le g D hn1 hB hk0 hσ.le hD hg
  have key := ordered_lift_chirp hC0 hC m (by omega) hL f g D hsupp hlift hk0 hη0 hηle hσ hc
    hspread hG s hs'
  -- `η² · m⁶ ≤ 4·729·C·K·k₀¹⁶·h¹⁶·r` with `η = (L^b)⁻¹`, `h = L^a`, `m⁶ = n²`, `n = m³`
  have hinv : ((Real.log ((m : ℝ) ^ 3) ^ b)⁻¹) ^ 2 * (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_pos hLb 2).ne']
  have h2 := mul_le_mul_of_nonneg_right key (pow_pos hLb 2).le
  have h3 : ((m : ℝ) ^ 3) ^ 2 =
      ((Real.log ((m : ℝ) ^ 3) ^ b)⁻¹) ^ 2 * (m : ℝ) ^ 6 * (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 := by
    linear_combination (-(m : ℝ) ^ 6) * hinv
  -- `k₀¹⁶ ≤ n^{16κ}`, and `n^{2-16κ} · n^{16κ} = n²`
  have hkpow : k0 ^ 16 ≤ (((m : ℝ) ^ 3) ^ κ) ^ 16 := pow_le_pow_left₀ hk0.le hkk 16
  have hNpos : 0 < (((m : ℝ) ^ 3) ^ κ) ^ 16 := pow_pos (Real.rpow_pos_of_pos hn0 κ) 16
  have hpow : ((m : ℝ) ^ 3) ^ (2 - 16 * κ) * (((m : ℝ) ^ 3) ^ κ) ^ 16 = ((m : ℝ) ^ 3) ^ 2 := by
    rw [← Real.rpow_natCast (((m : ℝ) ^ 3) ^ κ) 16, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
      show (2 - 16 * κ) + κ * ((16 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hQ : 0 ≤ 4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
      (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hK)
      (pow_nonneg hA0 16)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hle : ((m : ℝ) ^ 3) ^ 2 ≤
      (4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
        (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2) * (((m : ℝ) ^ 3) ^ κ) ^ 16 := by
    calc ((m : ℝ) ^ 3) ^ 2
        = ((Real.log ((m : ℝ) ^ 3) ^ b)⁻¹) ^ 2 * (m : ℝ) ^ 6 * (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 := h3
      _ ≤ 4 * 729 * C * K * k0 ^ 16 * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
          (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 := h2
      _ = (4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
          (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2) * k0 ^ 16 := by ring
      _ ≤ (4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
          (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2) * (((m : ℝ) ^ 3) ^ κ) ^ 16 :=
        mul_le_mul_of_nonneg_left hkpow hQ
  have hfin : ((m : ℝ) ^ 3) ^ (2 - 16 * κ) * (((m : ℝ) ^ 3) ^ κ) ^ 16 ≤
      (4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
        (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2) * (((m : ℝ) ^ 3) ^ κ) ^ 16 := by
    rw [hpow]
    exact hle
  have hgoal := le_of_mul_le_mul_right hfin hNpos
  -- `L^{2b+16a} = (L^b)² (L^a)¹⁶`
  have hexp : Real.log ((m : ℝ) ^ 3) ^ (2 * (b : ℝ) + 16 * a) =
      (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 := by
    rw [Real.rpow_add hL0]
    congr 1
    · rw [show (2 : ℝ) * (b : ℝ) = ((2 * b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      ring
    · rw [← Real.rpow_natCast (Real.log ((m : ℝ) ^ 3) ^ a) 16, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
  rw [hexp]
  calc ((m : ℝ) ^ 3) ^ (2 - 16 * κ)
      ≤ 4 * 729 * C * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 * (hankelRank g : ℝ) *
          (Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 := hgoal
    _ = 4 * 729 * C * K * ((Real.log ((m : ℝ) ^ 3) ^ b) ^ 2 * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16) *
          (hankelRank g : ℝ) := by ring

end GwExponent.Algebra

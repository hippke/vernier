-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDegree
import GwExponent.Algebra.SQUnary
import GwExponent.Algebra.SQKwise
import GwExponent.Algebra.SQUpper
import GwExponent.Algebra.SQUnaryProd
import GwExponent.Algebra.SQChirp
import GwExponent.Algebra.SQChirpArith

/-!
# Statistical-query lower bounds for the Boolean chirp: headline theorems (package `SQMain`)

Source: `SQ.md` sect. 2-3. No hypothesis on the chirp: the frame bound is
`chirp_frame_uncond` (via `chirp_frame_sq`), `C₀ = sqC0 = 729 · Cbox8`, `n = m³`, `|Θ| = m⁶ = n²`.
Algorithms are arbitrary randomized adaptive SQ algorithms (`SQTree`, finite seeds, weights `ρ`); `α0` bounds the
probability of output `true` against the exact null oracle, `α1` the label-averaged probability of output `false`
against an arbitrary oracle family that answers the null value whenever the null value is a valid answer
(the lazy oracle; success against every valid oracle implies this).

Headline theorems.
* `sq_unary_chirp` (Cor 2.2): unary queries, VSTAT(t), `1 ≤ t`, `4h⁴t ≤ n²`:
  `(1 - α0 - α1) n^10 ≤ q · 2^32 C₀ h^16 t^8`.
* `sq_unary_chirp_n` (Cor 2.2 at `t = n`, `4h⁴ ≤ n`): `(1 - α0 - α1) n² ≤ q · 2^32 C₀ h^16`.
* `sq_kwise_chirp` (Cor 2.3): `k`-sample queries, VSTAT(t), `2kh² ≤ n`, `8kh²√t ≤ n`, `16h⁴kt ≤ n²`:
  `(1 - α0 - α1) n^10 ≤ q · 2^48 C₀ h^16 (kt)^8`.
* `sq_kwise_chirp_fg` (Cor 2.3 at `t = n/k`, `2kh² ≤ n`, `64kh⁴ ≤ n`): `(1 - α0 - α1) n² ≤ q · 2^48 C₀ h^16`.
* `sq_label_mass_chirp` (Thm 2): one degree-`k` query moves by more than `τ sd` on at most
  `n² · sqEps (C₀ h^{2 q_r r}/n²) k τ` labels.
* `sq_degree_chirp` (Cor 2.5, `8 ≤ k ≤ h²/2`, `h ≥ 1`):
  `(1 - α0 - α1) n² ≤ q C₀ (7 k^8 h^28 max(1, τ^-16) + 2k h^{2k}/(k! τ²))`.
* `sq_degree_chirp_small` (`1 ≤ k ≤ 7`, `h ≥ 1`): `(1 - α0 - α1) n² ≤ q C₀ 7 k^8 h^28 max(1, τ^-16)`.
* `sq_upper_chirp` (Thm 3 (U1)): for `0 < h ≤ 2√n`, `16n < h²t`, every valid VSTAT(t) null answer to every matched
  filter query is `≤ 1/2 + h/(8√n)` and every valid `D_θ` answer to the query of `θ` is `> 1/2 + h/(8√n)`.

Proof plan (assembly only; all inputs are lemmas of the packages).
* Unary/k-sample: `unary_lower`/`kwise_lower` with `μ = chirpMean m h`, `K = sqC0 h^16/m^6` (`chirp_frame_sq _ _ _ 8`,
  `2 * 8 = 16`), `B = h²/(2√(m³))` (`chirp_cross_le`, `B ≥ 0` by `positivity`), `|μ| ≤ 1` (`chirp_abs_le_one`;
  `h² ≤ m³` from the hypotheses: unary `4h⁴ ≤ 4h⁴t ≤ m⁶`, k-sample `2h² ≤ 2kh² ≤ m³`), `X = 2h²/m³` (`chirp_gsq_le`),
  conditions from `SQChirpArith` with `N = m³` (`Fintype.card_fin`, `Nat.cast_pow`, `(m³)² = m⁶`), instances
  `label_nonempty`, `time_nonempty` (`haveI`). Then multiply the conclusion by `m^30 > 0`
  (`2^32 K t^8 / (m³)^8 · m^30 = 2^32 sqC0 h^16 t^8`: `field_simp; ring`).
* `sq_unary_chirp_n`, `sq_kwise_chirp_fg`: specialise `t` (`t = m³` resp. `t = m³/k`, `fg_cond`) and divide by `m^24`
  (`(kt)^8 = m^24`).
* `sq_label_mass_chirp`: `label_mass` with `K r = sqC0 h^{2 q_r r}/m^6`, `chirp_frame_sq` at `q_r r ≥ 8`
  (`le_qExp_mul`), `card_label`.
* `sq_degree_chirp(_small)`: `degree_lower(_small)` with `C = sqC0`, `N = m^6`, `chirp_frame_sq`; multiply by `m^6`.
* `sq_upper_chirp`: `upper_null`, `upper_planted` with `β = h/√(m³)` (`chirp_time_sq`), `upper_cond` with `N = m³`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {R : Type*} [Fintype R]

/-- The chirp index type `Fin (m³)` has cardinality `m³` as a real number. -/
private lemma sqm_card_real (m : ℕ) : (Fintype.card (Fin (m ^ 3)) : ℝ) = (m : ℝ) ^ 3 := by
  rw [Fintype.card_fin, Nat.cast_pow]

/-- From `4 h⁴ t ≤ m⁶` and `1 ≤ t` we get `h² ≤ m³`. -/
private lemma sqm_h2_le {m : ℕ} {h t : ℝ} (ht : 1 ≤ t) (hc : 4 * h ^ 4 * t ≤ (m : ℝ) ^ 6) :
    h ^ 2 ≤ (m : ℝ) ^ 3 := by
  have h1 : 4 * h ^ 4 ≤ 4 * h ^ 4 * t := le_mul_of_one_le_right (by positivity) ht
  have h2 : (h ^ 2) ^ 2 ≤ ((m : ℝ) ^ 3) ^ 2 := by
    have e : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    nlinarith [pow_nonneg (sq_nonneg h) 2]
  have h3 : 0 ≤ (m : ℝ) ^ 3 := by positivity
  nlinarith [sq_nonneg h]

/-- `q · (C / N · Y) · N = q · (C · Y)` for `N ≠ 0`. -/
private lemma sqm_mul_div_cancel (q C N Y : ℝ) (hN : N ≠ 0) :
    q * (C / N * Y) * N = q * (C * Y) := by
  field_simp

/-- SQ.md Corollary 2.2 for the chirp: unary queries at VSTAT(t). -/
theorem sq_unary_chirp (m : ℕ) (hm : 1 ≤ m) {h t : ℝ} (ht : 1 ≤ t) (hc : 4 * h ^ 4 * t ≤ (m : ℝ) ^ 6)
    (a : Label m → UQuery (Fin (m ^ 3)) → ℝ)
    (hlazy : ∀ θ φ, |uMean 0 φ.1 - uMean (chirpMean m h θ) φ.1| ≤ vstatTol t (uMean (chirpMean m h θ) φ.1) →
      a θ φ = uMean 0 φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (UQuery (Fin (m ^ 3)))) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => uMean 0 φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 30 ≤ q * (2 ^ 32 * sqC0 * h ^ 16 * t ^ 8) := by
  have : Nonempty (Label m) := label_nonempty m hm
  have : Nonempty (Fin (m ^ 3)) := time_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have ht0 : 0 < t := by linarith
  have hh2 : h ^ 2 ≤ (m : ℝ) ^ 3 := sqm_h2_le ht hc
  have hc' : 4 * h ^ 4 * t ≤ ((m : ℝ) ^ 3) ^ 2 := by
    have e : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    rw [e]
    exact hc
  have hK0 : 0 ≤ sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_nonneg (mul_nonneg sqC0_nonneg ((even_two_mul _).pow_nonneg h)) (by positivity)
  have hB0 : 0 ≤ h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3)) := by positivity
  have htB : 2 * (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ≤
      Real.sqrt ((Fintype.card (Fin (m ^ 3)) : ℝ) / t) / 2 := by
    rw [sqm_card_real]
    exact unary_cond hN ht0 hc'
  have key := unary_lower (chirpMean m h) (K := sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6)
    (B := h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) (t := t) (chirp_frame_sq m hm h 8 le_rfl) hK0 hB0
    (fun θ => chirp_cross_le m hm h θ) (fun θ i => chirp_abs_le_one m hm hh2 θ i) ht0 htB a hlazy
    ρ hρ0 hρ1 A hA hα0 hα1
  rw [sqm_card_real] at key
  have h2 := mul_le_mul_of_nonneg_right key (pow_pos hmR 30).le
  refine le_trans h2 (le_of_eq ?_)
  field_simp

/-- SQ.md Corollary 2.2 at `t = n`: `q ≥ (1 - α0 - α1) n² / (2^32 C₀ h^16)`. -/
theorem sq_unary_chirp_n (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hc : 4 * h ^ 4 ≤ (m : ℝ) ^ 3)
    (a : Label m → UQuery (Fin (m ^ 3)) → ℝ)
    (hlazy : ∀ θ φ, |uMean 0 φ.1 - uMean (chirpMean m h θ) φ.1| ≤
      vstatTol ((m : ℝ) ^ 3) (uMean (chirpMean m h θ) φ.1) → a θ φ = uMean 0 φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (UQuery (Fin (m ^ 3)))) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => uMean 0 φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 6 ≤ q * (2 ^ 32 * sqC0 * h ^ 16) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hm)
  have hc' : 4 * h ^ 4 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    have e : (m : ℝ) ^ 6 = (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hc hN.le
  have key := sq_unary_chirp m hm h1 hc' a hlazy ρ hρ0 hρ1 A hA hα0 hα1
  have hp : (0 : ℝ) < (m : ℝ) ^ 24 := pow_pos hmR 24
  refine le_of_mul_le_mul_right ?_ hp
  calc (1 - α0 - α1) * (m : ℝ) ^ 6 * (m : ℝ) ^ 24 = (1 - α0 - α1) * (m : ℝ) ^ 30 := by ring
    _ ≤ q * (2 ^ 32 * sqC0 * h ^ 16 * ((m : ℝ) ^ 3) ^ 8) := key
    _ = q * (2 ^ 32 * sqC0 * h ^ 16) * (m : ℝ) ^ 24 := by ring

/-- SQ.md Corollary 2.3 for the chirp: `k`-sample queries at VSTAT(t). -/
theorem sq_kwise_chirp (m : ℕ) (hm : 1 ≤ m) {h t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : 0 < t)
    (hc1 : 2 * (k : ℝ) * h ^ 2 ≤ (m : ℝ) ^ 3) (hc2 : 8 * (k : ℝ) * h ^ 2 * Real.sqrt t ≤ (m : ℝ) ^ 3)
    (hc3 : 16 * h ^ 4 * ((k : ℝ) * t) ≤ (m : ℝ) ^ 6)
    (a : Label m → KQuery (Fin (m ^ 3)) k → ℝ)
    (hlazy : ∀ θ φ, |eθ φ.1 - kMean (chirpMean m h θ) k φ.1| ≤ vstatTol t (kMean (chirpMean m h θ) k φ.1) →
      a θ φ = eθ φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (KQuery (Fin (m ^ 3)) k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => eθ φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 30 ≤ q * (2 ^ 48 * sqC0 * h ^ 16 * ((k : ℝ) * t) ^ 8) := by
  have : Nonempty (Label m) := label_nonempty m hm
  have : Nonempty (Fin (m ^ 3)) := time_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hh0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2 : h ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hh0]
  have hh4 : h ^ 2 ≤ 4 * (m : ℝ) ^ 3 := by linarith
  have hkt : 0 < (k : ℝ) * t := mul_pos hk0 ht
  have hc3' : 16 * h ^ 4 * ((k : ℝ) * t) ≤ ((m : ℝ) ^ 3) ^ 2 := by
    have e : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    rw [e]
    exact hc3
  have hK0 : 0 ≤ sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_nonneg (mul_nonneg sqC0_nonneg ((even_two_mul _).pow_nonneg h)) (by positivity)
  have hB0 : 0 ≤ h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3)) := by positivity
  have hX0 : 0 ≤ 2 * h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have htB : 2 * (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ≤
      Real.sqrt ((Fintype.card (Fin (m ^ 3)) : ℝ) / ((k : ℝ) * t)) / 4 := by
    rw [sqm_card_real]
    exact kwise_cond hN hkt hc3'
  have key := kwise_lower (chirpMean m h) (K := sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6)
    (B := h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) (X := 2 * h ^ 2 / (m : ℝ) ^ 3) (t := t) (k := k)
    hk (chirp_frame_sq m hm h 8 le_rfl) hK0 hB0 (fun θ => chirp_cross_le m hm h θ)
    (fun θ i => chirp_abs_le_one m hm hh2 θ i) hX0 (fun θ => chirp_gsq_le m hm hh4 θ)
    (kwise_X_cond hN hc1) ht (kwise_Xt_cond hN hc2) htB a hlazy ρ hρ0 hρ1 A hA hα0 hα1
  rw [sqm_card_real] at key
  have h2 := mul_le_mul_of_nonneg_right key (pow_pos hmR 30).le
  refine le_trans h2 (le_of_eq ?_)
  field_simp

/-- SQ.md Corollary 2.3 at the Feldman-Ghazi calibration `t = n/k`: `q ≥ (1 - α0 - α1) n² / (2^48 C₀ h^16)`. -/
theorem sq_kwise_chirp_fg (m : ℕ) (hm : 1 ≤ m) {h : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hc1 : 2 * (k : ℝ) * h ^ 2 ≤ (m : ℝ) ^ 3) (hc2 : 64 * (k : ℝ) * h ^ 4 ≤ (m : ℝ) ^ 3)
    (a : Label m → KQuery (Fin (m ^ 3)) k → ℝ)
    (hlazy : ∀ θ φ, |eθ φ.1 - kMean (chirpMean m h θ) k φ.1| ≤
      vstatTol ((m : ℝ) ^ 3 / k) (kMean (chirpMean m h θ) k φ.1) → a θ φ = eθ φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (KQuery (Fin (m ^ 3)) k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => eθ φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 6 ≤ q * (2 ^ 48 * sqC0 * h ^ 16) := by
  have : Nonempty (Label m) := label_nonempty m hm
  have : Nonempty (Fin (m ^ 3)) := time_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hh0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2 : h ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hh0]
  have hh4 : h ^ 2 ≤ 4 * (m : ℝ) ^ 3 := by linarith
  have hkN : (k : ℝ) * ((m : ℝ) ^ 3 / k) = (m : ℝ) ^ 3 := by
    field_simp
  have ht : 0 < (m : ℝ) ^ 3 / k := div_pos hN hk0
  have hkt : 0 < (k : ℝ) * ((m : ℝ) ^ 3 / k) := by
    rw [hkN]
    exact hN
  have hfg := fg_cond hN hk1 hc2
  have hK0 : 0 ≤ sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_nonneg (mul_nonneg sqC0_nonneg ((even_two_mul _).pow_nonneg h)) (by positivity)
  have hB0 : 0 ≤ h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3)) := by positivity
  have hX0 : 0 ≤ 2 * h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have htB : 2 * (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ≤
      Real.sqrt ((Fintype.card (Fin (m ^ 3)) : ℝ) / ((k : ℝ) * ((m : ℝ) ^ 3 / k))) / 4 := by
    rw [sqm_card_real]
    exact kwise_cond hN hkt hfg.2
  have key := kwise_lower (chirpMean m h) (K := sqC0 * h ^ (2 * 8) / (m : ℝ) ^ 6)
    (B := h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) (X := 2 * h ^ 2 / (m : ℝ) ^ 3)
    (t := (m : ℝ) ^ 3 / k) (k := k)
    hk (chirp_frame_sq m hm h 8 le_rfl) hK0 hB0 (fun θ => chirp_cross_le m hm h θ)
    (fun θ i => chirp_abs_le_one m hm hh2 θ i) hX0 (fun θ => chirp_gsq_le m hm hh4 θ)
    (kwise_X_cond hN hc1) ht (kwise_Xt_cond hN hfg.1) htB a hlazy ρ hρ0 hρ1 A hA hα0 hα1
  rw [sqm_card_real, hkN] at key
  have h2 := mul_le_mul_of_nonneg_right key (pow_pos hmR 6).le
  refine le_trans h2 (le_of_eq ?_)
  field_simp

/-- SQ.md Theorem 2 for the chirp: label mass of one degree-`k` query. -/
theorem sq_label_mass_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {k : ℕ} (P : DegQuery (CIdx m) k) {τ : ℝ}
    (hτ : 0 < τ) :
    ((degBad (chirpMean m h) τ P.1).card : ℝ) ≤
      (m : ℝ) ^ 6 * sqEps (fun r => sqC0 * h ^ (2 * (qExp r * r)) / (m : ℝ) ^ 6) k τ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hK0 : ∀ r ∈ Icc 1 k, 0 ≤ sqC0 * h ^ (2 * (qExp r * r)) / (m : ℝ) ^ 6 := fun r _ =>
    div_nonneg (mul_nonneg sqC0_nonneg ((even_two_mul _).pow_nonneg h)) (by positivity)
  have hK : ∀ r ∈ Icc 1 k, FrameBound (chirpMean m h) (qExp r * r)
      (sqC0 * h ^ (2 * (qExp r * r)) / (m : ℝ) ^ 6) := fun r hr =>
    chirp_frame_sq m hm h _ (le_qExp_mul (mem_Icc.1 hr).1)
  have hlm := label_mass (chirpMean m h) P.1 P.2 hτ
    (fun r => sqC0 * h ^ (2 * (qExp r * r)) / (m : ℝ) ^ 6) hK0 hK
  rw [card_label, Nat.cast_pow] at hlm
  exact hlm

/-- SQ.md Corollary 2.5 for the chirp (`8 ≤ k ≤ h²/2`). -/
theorem sq_degree_chirp (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) {k : ℕ} (hk8 : 8 ≤ k)
    (hkh : 2 * (k : ℝ) ≤ h ^ 2) {τ : ℝ} (hτ : 0 < τ)
    (a : Label m → DegQuery (CIdx m) k → ℝ)
    (hlazy : ∀ θ P, |shift (chirpMean m h) P.1 θ| ≤ τ * Real.sqrt (nullVar P.1) → a θ P = mlExt P.1 0)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (DegQuery (CIdx m) k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun P => mlExt P.1 0) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 6 ≤
      q * (sqC0 * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
        2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2))) := by
  have : Nonempty (Label m) := label_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have key := degree_lower (chirpMean m h) (C := sqC0) (N := (m : ℝ) ^ 6) sqC0_nonneg hN hh
    (fun j hj => chirp_frame_sq m hm h j hj) hk8 hkh hτ a hlazy ρ hρ0 hρ1 A hA hα0 hα1
  refine le_trans (mul_le_mul_of_nonneg_right key hN.le) (le_of_eq ?_)
  exact sqm_mul_div_cancel _ _ _ _ hN.ne'

/-- Degree-`k` queries for the chirp, `1 ≤ k ≤ 7`. -/
theorem sq_degree_chirp_small (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) {k : ℕ} (hk1 : 1 ≤ k)
    (hk7 : k ≤ 7) {τ : ℝ} (hτ : 0 < τ)
    (a : Label m → DegQuery (CIdx m) k → ℝ)
    (hlazy : ∀ θ P, |shift (chirpMean m h) P.1 θ| ≤ τ * Real.sqrt (nullVar P.1) → a θ P = mlExt P.1 0)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (DegQuery (CIdx m) k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun P => mlExt P.1 0) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    (1 - α0 - α1) * (m : ℝ) ^ 6 ≤ q * (sqC0 * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) := by
  have : Nonempty (Label m) := label_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have key := degree_lower_small (chirpMean m h) (C := sqC0) (N := (m : ℝ) ^ 6) sqC0_nonneg hN hh
    (fun j hj => chirp_frame_sq m hm h j hj) hk1 hk7 hτ a hlazy ρ hρ0 hρ1 A hA hα0 hα1
  refine le_trans (mul_le_mul_of_nonneg_right key hN.le) (le_of_eq ?_)
  exact sqm_mul_div_cancel _ _ _ _ hN.ne'

/-- SQ.md Theorem 3 (U1) for the chirp: the `n²` matched-filter queries decide correctly against every valid
VSTAT(t) oracle once `16 n < h² t` and `h ≤ 2√n`. -/
theorem sq_upper_chirp (m : ℕ) (hm : 1 ≤ m) {h t : ℝ} (hh : 0 < h) (hh2 : h ^ 2 ≤ 4 * (m : ℝ) ^ 3)
    (ht : 16 * (m : ℝ) ^ 3 < h ^ 2 * t) :
    (∀ θ' : Label m, ∀ v : ℝ,
      |v - uMean 0 (mfQuery (chirpMean m h) (h / Real.sqrt ((m : ℝ) ^ 3)) θ')| ≤
        vstatTol t (uMean 0 (mfQuery (chirpMean m h) (h / Real.sqrt ((m : ℝ) ^ 3)) θ')) →
      v ≤ 1 / 2 + h / Real.sqrt ((m : ℝ) ^ 3) / 8) ∧
    (∀ θ : Label m, ∀ v : ℝ,
      |v - uMean (chirpMean m h θ) (mfQuery (chirpMean m h) (h / Real.sqrt ((m : ℝ) ^ 3)) θ)| ≤
        vstatTol t (uMean (chirpMean m h θ) (mfQuery (chirpMean m h) (h / Real.sqrt ((m : ℝ) ^ 3)) θ)) →
      1 / 2 + h / Real.sqrt ((m : ℝ) ^ 3) / 8 < v) := by
  have : Nonempty (Fin (m ^ 3)) := time_nonempty m hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hβ : 0 < h / Real.sqrt ((m : ℝ) ^ 3) := div_pos hh (Real.sqrt_pos.2 hN)
  have ht0 : 0 < t := by
    by_contra hcon
    have hle : t ≤ 0 := not_lt.mp hcon
    nlinarith [mul_nonneg (sq_nonneg h) (neg_nonneg.mpr hle)]
  have htol := upper_cond hN hh hh2 ht
  constructor
  · intro θ' v hv
    exact upper_null (chirpMean m h) ht0 htol θ' v hv
  · intro θ v hv
    exact upper_planted (chirpMean m h) hβ (fun θ l => chirp_time_sq m h θ l) ht0 htol θ v hv

end GwExponent.Algebra

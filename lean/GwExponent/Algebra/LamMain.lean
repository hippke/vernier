-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamThm
import GwExponent.Algebra.CutMain

/-!
# Laminar cut families: headline theorems (part Lam)

Source: QCANCEL.md sect. 2, Thm L and Cor 2.2.

* `lam_decomp_norm'` (**Thm L**, restated): a cut decomposition on pairwise non-crossing cuts (terms of arbitrary norms) can be
  replaced by one on the same cuts, at the same rank `R`, with `∑ ‖Tₖ‖ ≤ √K ‖T‖`.
* `degree_bound_chirp_laminar` (**Cor 2.2**, plugged into `CutMain.degree_bound_chirp`): if for every colouring `χ` the
  colour-coded tensor `colTensor f χ` has a cut decomposition at rank `R` on `K ≤ Kmax` pairwise non-crossing balanced cuts
  (no norm hypothesis, i.e. no (H2)), then
  `E_θ|F_j(μ_θ)| ≤ e^j · 729 Cbox8 √(2^j) √(R λ_j)/m³ · √Kmax σ`.
* `degree_bound_chirp_laminar_distinct`: the same with distinct cuts (`A` injective) and `√Kmax` replaced by `√(2^j)`.

Proof plan.
* `lam_decomp_norm'`: `exact lam_decomp_norm Ts A hdec hnc`.
* `degree_bound_chirp_laminar`: `degree_bound_chirp m hm h f hj (N := √Kmax)`; for each `χ` take the decomposition from
  `hdec χ`, replace it by `lam_decomp_norm`, and bound `√K ‖colTensor f χ‖ ≤ √Kmax σ` (`Real.sqrt_le_sqrt` of `K ≤ Kmax`
  cast, `tNorm_colTensor_le (by omega : 1 ≤ j)`, `mul_le_mul` with `Real.sqrt_nonneg`).
* `degree_bound_chirp_laminar_distinct`: `degree_bound_chirp_laminar` with `Kmax = 2^j`, `card_le_of_injective_cuts`
  (`Fintype.card_fin`); `((2^j : ℕ) : ℝ) = 2^j` by `push_cast`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lam_decomp_norm' {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R K : ℕ} {T : (κ → ι) → ℝ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ)
    (hdec : IsCutDecomp R T Ts A) (hnc : ∀ k l, ¬ Crosses (A k) (A l)) :
    ∃ Ts' : Fin K → (κ → ι) → ℝ, IsCutDecomp R T Ts' A ∧
      ∑ k, tNorm (Ts' k) ≤ Real.sqrt K * tNorm T := by
  exact lam_decomp_norm Ts A hdec hnc

/-- **QCANCEL Cor 2.2**: the degree bound without (H2) for laminar decompositions. -/
theorem degree_bound_chirp_laminar (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ}
    (hj : 24 ≤ j) {R Kmax : ℕ}
    (hdec : ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
      (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ (∀ k l, ¬ Crosses (A k) (A l)) ∧ K ≤ Kmax) :
    eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3) *
        (Real.sqrt Kmax * Real.sqrt (nullVar f)) := by
  refine degree_bound_chirp m hm h f hj (N := Real.sqrt Kmax) ?_
  intro χ
  obtain ⟨K, Ts, A, hd, hnc, hK⟩ := hdec χ
  obtain ⟨Ts', hd', hsum⟩ := lam_decomp_norm' Ts A hd hnc
  refine ⟨K, Ts', A, hd', ?_⟩
  have hK' : Real.sqrt (K : ℝ) ≤ Real.sqrt (Kmax : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have ht : tNorm (colTensor f χ) ≤ Real.sqrt (nullVar f) := tNorm_colTensor_le (by omega) f χ
  have hn : 0 ≤ tNorm (colTensor f χ) := Real.sqrt_nonneg _
  calc ∑ k, tNorm (Ts' k) ≤ Real.sqrt K * tNorm (colTensor f χ) := hsum
    _ ≤ Real.sqrt Kmax * Real.sqrt (nullVar f) :=
      mul_le_mul hK' ht hn (Real.sqrt_nonneg _)

theorem degree_bound_chirp_laminar_distinct (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ)
    {j : ℕ} (hj : 24 ≤ j) {R : ℕ}
    (hdec : ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
      (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ (∀ k l, ¬ Crosses (A k) (A l)) ∧ Function.Injective A) :
    eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3) *
        (Real.sqrt (2 ^ j) * Real.sqrt (nullVar f)) := by
  have key := degree_bound_chirp_laminar m hm h f hj (R := R) (Kmax := 2 ^ j) ?_
  · push_cast at key
    exact key
  intro χ
  obtain ⟨K, Ts, A, hd, hnc, hinj⟩ := hdec χ
  refine ⟨K, Ts, A, hd, hnc, ?_⟩
  have hc := card_le_of_injective_cuts A hinj
  rw [Fintype.card_fin] at hc
  exact hc

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutNu
import GwExponent.Algebra.CutColTensor
import GwExponent.Algebra.CutColAvg
import GwExponent.Algebra.CutSize
import GwExponent.Algebra.CutLemmaA
import GwExponent.Algebra.CutXChirp
import GwExponent.Algebra.CutProduct

/-!
# Cut lemmas for circuits with reuse: headline theorems (package `CutMain`)

Headline results of part `Cut` (all for the Boolean chirp, no hypothesis on the chirp):
* `cut_transfer_chirp` (CutChirp): LOWER Lemma 3.1.
* `colour_bound_exp` (CutColAvg): colour coding, `E|F_j| ≤ e^j max_χ E|F_j^χ|` (generic).
* `resp_le_of_decomp_chirp` (CutDecomp), `resp_le_nuR_chirp` (CutNu): CANCEL Prop 1.1 (iv) / Thm 1.2.
* `lemmaA` (CutLemmaA), `degPart_mul_graded` (CutGraded), `lemmaX_chirp` (CutXChirp): CANCEL Lemma A, Lemma X.
* `product_spread` (CutProduct): DEGREE Lemma 2.1.
* This file: `degree_bound_chirp` (DEGREE Thm 3.3 / LOWER Thm 3.2, first line of the proof, with the
  decomposition as a hypothesis for every colouring), its variants with a term count and with `ν_R`, and
  `size_bound_chirp` (the rearranged inequality `s + 1 ≥ n² (E|F_j|/σ)² / (C_1^{2j} λ_j N²)` once the `Circ`
  part instantiates `R = 2^{c_H j}(s + 1)`).

Proof plan (assembly only).
1. `degree_bound_chirp`: `colour_bound_exp` with `B = c · (N σ)`, `c = 729 Cbox8 √(2^j) √(R λ_j) / m³`;
   for each `χ`: `tEval_colTensor` turns `colPart` into `tEval (colTensor f χ)`, so the `χ`-term is
   `resp (chirpMean m h) (colTensor f χ)`; `resp_le_of_decomp_chirp` (with `setML_colTensor`) and the norm
   hypothesis (`mul_le_mul_of_nonneg_left`, `c ≥ 0` by `positivity`).
2. `degree_bound_chirp_terms`: `∑ₖ ‖Tₖ‖ ≤ K N σ ≤ Kmax N σ` (`Finset.sum_le_card_nsmul`), then step 1 with
   `N := Kmax N`.
3. `degree_bound_nu_chirp`: as step 1 with `resp_le_nuR_chirp`.
4. `size_bound_chirp`: `N ≥ 0` from `hdec` at `χ = fun _ => ⟨0, _⟩` (a sum of norms is `≥ 0`, `σ > 0`);
   `size_of_bound` with `c = e^j · 729 Cbox8 √(2^j) √(λ_j) / m³` and `R`; then multiply by `m⁶`
   (`Real.sq_sqrt`, `div_pow`, `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The colourful response of the chirp, as the response of its set-multilinear tensor. -/
private lemma colPart_eq_resp (m : ℕ) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ} (χ : CIdx m → Fin j) :
    eθ (fun θ => |colPart f χ (chirpMean m h θ)|) = resp (chirpMean m h) (colTensor f χ) := by
  unfold resp
  simp only [tEval_colTensor]

/-- Nonnegativity of the coefficient of the square-root constant `λ_j`. -/
private lemma lamJ_nonneg' (m : ℕ) (h : ℝ) (j : ℕ) : 0 ≤ lamJ m h j := by
  unfold lamJ
  rw [pow_mul]
  positivity

theorem degree_bound_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ}
    (hj : 24 ≤ j) {R : ℕ} {N : ℝ}
    (hdec : ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
      (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3) *
        (N * Real.sqrt (nullVar f)) := by
  have hc : 0 ≤ 729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 := by
    positivity
  have hB : ∀ χ : CIdx m → Fin j,
      eθ (fun θ => |colPart f χ (chirpMean m h θ)|) ≤
        729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
          (N * Real.sqrt (nullVar f)) := by
    intro χ
    obtain ⟨K, Ts, A, hd, hsum⟩ := hdec χ
    rw [colPart_eq_resp m h f χ]
    exact (resp_le_of_decomp_chirp m hm h hj χ (colTensor f χ) (setML_colTensor f χ) Ts A hd).trans
      (mul_le_mul_of_nonneg_left hsum hc)
  exact (colour_bound_exp (chirpMean m h) f (by omega : 1 ≤ j) hB).trans_eq (by ring)

theorem degree_bound_chirp_terms (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ}
    (hj : 24 ≤ j) {R Kmax : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hdec : ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
      (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ K ≤ Kmax ∧
          ∀ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3) *
        (Kmax * N * Real.sqrt (nullVar f)) := by
  have hσ0 : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  refine degree_bound_chirp m hm h f hj (R := R) (N := (Kmax : ℝ) * N) ?_
  intro χ
  obtain ⟨K, Ts, A, hd, hK, hT⟩ := hdec χ
  refine ⟨K, Ts, A, hd, ?_⟩
  calc ∑ k, tNorm (Ts k) ≤ ∑ _k : Fin K, (N * Real.sqrt (nullVar f)) :=
        Finset.sum_le_sum fun k _ => hT k
    _ = (K : ℝ) * (N * Real.sqrt (nullVar f)) := by simp
    _ ≤ (Kmax : ℝ) * (N * Real.sqrt (nullVar f)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (mul_nonneg hN hσ0)
    _ = (Kmax : ℝ) * N * Real.sqrt (nullVar f) := by ring

theorem degree_bound_nu_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ}
    (hj : 24 ≤ j) {R : ℕ} (hR : 1 ≤ R) {N : ℝ}
    (hν : ∀ χ : CIdx m → Fin j, nuR R (colTensor f χ) ≤ N * Real.sqrt (nullVar f)) :
    eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3) *
        (N * Real.sqrt (nullVar f)) := by
  have hc : 0 ≤ 729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 := by
    positivity
  have hB : ∀ χ : CIdx m → Fin j,
      eθ (fun θ => |colPart f χ (chirpMean m h θ)|) ≤
        729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 *
          (N * Real.sqrt (nullVar f)) := by
    intro χ
    rw [colPart_eq_resp m h f χ]
    exact (resp_le_nuR_chirp m hm h hj χ hR (colTensor f χ) (setML_colTensor f χ)).trans
      (mul_le_mul_of_nonneg_left (hν χ) hc)
  exact (colour_bound_exp (chirpMean m h) f (by omega : 1 ≤ j) hB).trans_eq (by ring)

theorem size_bound_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) {j : ℕ}
    (hj : 24 ≤ j) {R : ℕ} {N : ℝ} (hσ : 0 < nullVar f)
    (hdec : ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
      (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    (eθ (fun θ => |degPart f j (chirpMean m h θ)|) / Real.sqrt (nullVar f)) ^ 2 * (m : ℝ) ^ 6 ≤
      (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * R := by
  have hj1 : 1 ≤ j := by omega
  have hσ' : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  -- `N ≥ 0`: the decomposition at the constant colouring has nonnegative norm sum and `σ > 0`
  obtain ⟨K, Ts, A, _, hsum0⟩ := hdec (fun _ => ⟨0, by omega⟩)
  have hN : 0 ≤ N := by
    have h0 : 0 ≤ ∑ k, tNorm (Ts k) := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have h1 : 0 ≤ N * Real.sqrt (nullVar f) := h0.trans hsum0
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hσ'
    linarith
  have hbound := degree_bound_chirp m hm h f hj hdec
  -- the constant of DEGREE Thm 3.3 in the form `c √R (N σ)`
  have hE0 : 0 ≤ eθ (fun θ => |degPart f j (chirpMean m h θ)|) := by
    unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have hc : 0 ≤ Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) := by
    positivity
  have hsplit : Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt ((R : ℝ) * lamJ m h j) /
      (m : ℝ) ^ 3) * (N * Real.sqrt (nullVar f)) =
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (R : ℝ) * (N * Real.sqrt (nullVar f)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg R)]
    ring
  have hh := hbound.trans (le_of_eq hsplit)
  have hkey := size_of_bound hE0 hσ' hc hN (Nat.cast_nonneg R) hh
  -- multiply by m⁶ and identify the constant
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact this.ne'
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have hsq1 : Real.sqrt (2 ^ j) ^ 2 = (2 : ℝ) ^ j := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (lamJ m h j) ^ 2 = lamJ m h j := Real.sq_sqrt (lamJ_nonneg' m h j)
  have hid : (Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3)) ^ 2 *
      (m : ℝ) ^ 6 = (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j := by
    have e : (Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3)) ^ 2 *
        (m : ℝ) ^ 6 = (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * (Real.sqrt (2 ^ j)) ^ 2 *
          (Real.sqrt (lamJ m h j)) ^ 2 := by
      field_simp
    rw [e, hsq1, hsq2]
  calc (eθ (fun θ => |degPart f j (chirpMean m h θ)|) / Real.sqrt (nullVar f)) ^ 2 * (m : ℝ) ^ 6
      ≤ (Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3)) ^ 2 *
          N ^ 2 * R * (m : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hkey hm6
    _ = (Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3)) ^ 2 *
          (m : ℝ) ^ 6 * N ^ 2 * R := by ring
    _ = (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * R := by rw [hid]

end GwExponent.Algebra

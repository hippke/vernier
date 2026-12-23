-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdRows
import GwExponent.Algebra.ShdRowOp

/-!
# cofactor profiles (Thm D (a)): `|det(M0 + E) - det M0| ≤ ∑_j β_j ‖E‖^j`

Statements.
* `profB_mono`: `B(s) = ∑_{j=1}^{d} β_j s^j` is monotone on `[0, ∞)` when `β ≥ 0`.
* `profB_delta`: for `β = δ_d` and `d ≥ 1`, `B(s) = s^d`.
* `detProfile_zero`: `DetProfile 0 δ_d` for `d ≥ 1` (homogeneous determinants, Cor D1).
* `detProfile_had`: `DetProfile M0 (hadBeta M0)` for every `M0`, with the explicit Hadamard profile
  `β_j = ∑_{|S| = j} ∏_{i ∉ S} |row_i M0|`.

Deviation: the notes' profile is `β_j = σ^j ‖C_j‖_{S1} / sd_0` (Schatten-1 norm of the complementary-minor matrix of `M0`,
via Hölder on `Λ^j`). Exterior powers and Schatten norms are not available; the Hadamard profile is explicit and needs
only `ShdHadamard`. It is larger than the notes' profile in general but equal to it in the homogeneous case `M0 = 0`.

Proof plan (about 150 lines).
* `profB_mono`: `Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left (pow_le_pow_left h0 hst j) (hβ j)`.
* `profB_delta`: `Finset.sum_eq_single d` (`Finset.mem_Icc`, `if_neg` off `d`), `one_mul`.
* `detProfile_zero`: `β ≥ 0` by `split_ifs`; `det 0 = 0` (`Matrix.det_zero` with `Nonempty (Fin d)`), `zero_add`;
  `abs_det_le_specNorm_pow`; `profB_delta`.
* `detProfile_had`: `β ≥ 0` (`Finset.sum_nonneg`, `Finset.prod_nonneg`, `rowNormR_nonneg`). Bound: `det_sub_rows`,
  `Finset.abs_sum_le_sum_abs`; for each `S`: `abs_det_le_prod_rowNormR (rowPiece M0 E S)`;
  `rowNormR (rowPiece M0 E S) i` is `rowNormR E i` on `S` and `rowNormR M0 i` off `S` (`rowPiece`, `if_pos`/`if_neg`);
  split `∏_i` with `Finset.prod_mul_prod_compl`/`Finset.prod_filter`-style into `∏_{i∈S} ∏_{i∉S}`;
  `∏_{i∈S} rowNormR E i ≤ ‖E‖^{|S|}` (`Finset.prod_le_pow_card`, `rowNormR_le_specNorm`).
  Group the nonempty `S` by `j = S.card ∈ Icc 1 d`: `Finset.sum_fiberwise_of_maps_to` (`S ↦ S.card`, maps to `Icc 1 d` by
  `Finset.card_pos`, `Finset.card_le_univ`) and `Finset.powersetCard_eq_filter`; then `Finset.sum_mul` and `profB`.
-/

open Finset Matrix

namespace GwExponent.Algebra

theorem profB_mono {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) (d : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    profB β d s ≤ profB β d t := by
  unfold profB
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hst j) (hβ j)

theorem profB_delta {d : ℕ} (hd : 1 ≤ d) (s : ℝ) : profB (fun j => if j = d then 1 else 0) d s = s ^ d := by
  unfold profB
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hjd
    simp [hjd]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨hd, le_refl d⟩) h

theorem detProfile_zero {d : ℕ} (hd : 1 ≤ d) :
    DetProfile (0 : Matrix (Fin d) (Fin d) ℝ) (fun j => if j = d then 1 else 0) := by
  refine ⟨fun j => by show (0 : ℝ) ≤ if j = d then 1 else 0; split_ifs <;> norm_num, fun E => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [zero_add, Matrix.det_zero, sub_zero, profB_delta hd]
  exact abs_det_le_specNorm_pow E

theorem hadBeta_nonneg {d : ℕ} (M0 : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) : 0 ≤ hadBeta M0 j := by
  unfold hadBeta
  exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => rowNormR_nonneg M0 i

/-- The row norms of `rowPiece M0 E S`: those of `E` on `S`, those of `M0` off `S`. -/
private lemma rowNormR_rowPiece {d : ℕ} (M0 E : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (i : Fin d) :
    rowNormR (rowPiece M0 E S) i = if i ∈ S then rowNormR E i else rowNormR M0 i := by
  unfold rowNormR rowPiece
  by_cases h : i ∈ S <;> simp [h]

/-- The product of the row norms of `rowPiece M0 E S` splits into the `E` part on `S` and the `M0` part off `S`. -/
private lemma prod_rowNormR_rowPiece {d : ℕ} (M0 E : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) :
    ∏ i, rowNormR (rowPiece M0 E S) i = (∏ i ∈ S, rowNormR E i) * ∏ i ∈ univ \ S, rowNormR M0 i := by
  have h1 : ∏ i ∈ univ \ S, rowNormR (rowPiece M0 E S) i = ∏ i ∈ univ \ S, rowNormR M0 i :=
    Finset.prod_congr rfl fun i hi => by
      rw [rowNormR_rowPiece, if_neg (Finset.mem_sdiff.1 hi).2]
  have h2 : ∏ i ∈ S, rowNormR (rowPiece M0 E S) i = ∏ i ∈ S, rowNormR E i :=
    Finset.prod_congr rfl fun i hi => by
      rw [rowNormR_rowPiece, if_pos hi]
  rw [← Finset.prod_sdiff (Finset.subset_univ S), h1, h2, mul_comm]

/-- Term bound: `|det (rowPiece M0 E S)| ≤ ‖E‖^{|S|} ∏_{i ∉ S} |row_i M0|`. -/
private lemma abs_det_rowPiece_le {d : ℕ} (M0 E : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) :
    |(rowPiece M0 E S).det| ≤ specNorm (cmat E) ^ S.card * ∏ i ∈ univ \ S, rowNormR M0 i := by
  calc |(rowPiece M0 E S).det| ≤ ∏ i, rowNormR (rowPiece M0 E S) i := abs_det_le_prod_rowNormR _
    _ = (∏ i ∈ S, rowNormR E i) * ∏ i ∈ univ \ S, rowNormR M0 i := prod_rowNormR_rowPiece M0 E S
    _ ≤ specNorm (cmat E) ^ S.card * ∏ i ∈ univ \ S, rowNormR M0 i := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => rowNormR_nonneg M0 i)
        calc ∏ i ∈ S, rowNormR E i ≤ ∏ i ∈ S, specNorm (cmat E) :=
              Finset.prod_le_prod₀ (fun i _ => rowNormR_nonneg E i) fun i _ => rowNormR_le_specNorm E i
          _ = specNorm (cmat E) ^ S.card := Finset.prod_const _

/-- Regrouping: the sum over nonempty row sets, grouped by cardinality, is the profile `profB (hadBeta M0)`. -/
private lemma sum_nonempty_eq_profB {d : ℕ} (M0 : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    ∑ S ∈ (univ : Finset (Finset (Fin d))).filter (fun S => S.Nonempty),
        σ ^ S.card * ∏ i ∈ univ \ S, rowNormR M0 i = profB (hadBeta M0) d σ := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin d))).filter (fun S => S.Nonempty),
      S.card ∈ Finset.Icc 1 d := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.2 hS.2, by simpa using Finset.card_le_univ S⟩
  unfold profB hadBeta
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hfilt : ((univ : Finset (Finset (Fin d))).filter (fun S => S.Nonempty)).filter
      (fun S => S.card = j) = (univ : Finset (Fin d)).powersetCard j := by
    ext S
    constructor
    · intro h
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 h).2⟩
    · intro h
      have hc : S.card = j := (Finset.mem_powersetCard.1 h).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pos.1 (by omega)⟩, hc⟩
  rw [hfilt, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.1 hS).2, mul_comm]

theorem detProfile_had {d : ℕ} (M0 : Matrix (Fin d) (Fin d) ℝ) : DetProfile M0 (hadBeta M0) := by
  refine ⟨hadBeta_nonneg M0, fun E => ?_⟩
  rw [det_sub_rows]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun S _ => abs_det_rowPiece_le M0 E S).trans (le_of_eq ?_)
  exact sum_nonempty_eq_profB M0 (specNorm (cmat E))

end GwExponent.Algebra

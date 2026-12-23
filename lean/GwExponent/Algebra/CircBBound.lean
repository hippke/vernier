-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBCube
import GwExponent.Algebra.CircBTransfer

/-!
# Degree-`j` response of a circuit without multilinear output (package `CircBBound`)

For any circuit `C` on the chirp variables with `s` gates and formal degree `≤ D_max`, and any degree `j` with
`2 D_max + 54 ≤ 3 j` and `D_max² ≤ n = m³`:
`E_θ |F_j(μ_θ)| ≤ (1 + C_0) 12^{D_max} (D_max + 1) √(s + 2 n D_max) (√λ_j / n) · h2Sum C j D_max`,
`C_0 = 729 Cbox8`, `h2Sum` = the H2' quantity (CircBDefs) over `j ≤ D ≤ D_max`. The variable set `CIdx m` has
`2n` elements, so the copy circuit has `2 n D + s` gates (CANCEL: `R_D = 2^{c_H D}(s + 2nD + 1)`; the rank of the
Circ decomposition is the plain gate count).
The gap condition `2 D_max + 54 ≤ 3 j` is CANCEL's `j ≥ 2D/3 + 18` for all `D ≤ D_max` (both sides of a balanced cut
of `Fin D` have `≤ 2D/3` rows).
Source: CANCEL.md sect. 3, Thm B proof (the displayed bound for `E|F_j|`).

Proof plan.
1. `degPart_cubeFn_polar` (CircBCube; `Nonempty (CIdx m)` from `m ≥ 1`; `j ≥ 18 ≥ 2` from `hwin`); `eθ_abs_sum_le`
   twice (CircBPair), `|c x| = c |x|` for `c = 1/D! ≥ 0` (`abs_mul`, unfold `eθ`, `Finset.mul_sum`).
2. For `D ∈ Icc j D_max` and `A ∈ balList D` (`mem_balList`): the canonical term has
   `CutRankLE A (polar D C).size` (`cutRankLE_of_inSpan` with `canonTerm_inSpan` and `compI_val_rowsDep`, as in
   `canon_decomp`, `D ≥ j ≥ 3`); `walsh2_lowRank` (CircBDiag) gives `a`, `b` with supports `|A|`, `|Aᶜ|`;
   the diagonal is `∑_{S,S'} walsh2 … χ_S χ_{S'}` (`walsh2_inversion` at `x' = x`, `funext`);
   `diag_transfer_chirp` (CircBTransfer) with `d_A = |A|`, `d_B = |Aᶜ|`: `|A| + |Aᶜ| = D` (`Finset.card_compl`,
   `Fintype.card_fin`), `3 |A| ≤ 2D` from `Balanced` (and symmetric), so `|A| + 18 ≤ j` by `hwin` and `D ≤ D_max`
   (`omega`); `D² ≤ D_max² ≤ m³`.
3. Uniform constants: `12^D ≤ 12^{D_max}`; `√((|A|+1)(|Aᶜ|+1)) ≤ D + 1 ≤ D_max + 1` (AM-GM: `(a+1)(b+1) ≤ (a+b+1)²`,
   `Real.sqrt_le_sqrt`, `Real.sqrt_sq`); `(polar D C).size = 2 m³ D + s ≤ s + 2 m³ D_max` (`polar_size`,
   `Fintype.card_prod`, `Fintype.card_fin`); `hsNormSq = ∑ walsh2²` by definition. Sum up and recognise `h2Sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The uniform expectation of `|c φ|` for `c ≥ 0` is `c` times that of `|φ|`. -/
private lemma eθ_const_mul_abs {Θ : Type*} [Fintype Θ] (c : ℝ) (hc : 0 ≤ c) (φ : Θ → ℝ) :
    eθ (fun θ => |c * φ θ|) = c * eθ (fun θ => |φ θ|) := by
  unfold eθ
  simp only [abs_mul, abs_of_nonneg hc]
  rw [← Finset.mul_sum]
  ring

/-- `eθ` is monotone for pointwise domination. -/
private lemma eθ_mono' {Θ : Type*} [Fintype Θ] {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) :
    eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- One cut `A` of the copy-level canonical term: its degree-`j` diagonal part has the
transfer bound of `diag_transfer_chirp`, with the rank `|C_polar| = 2 m³ D + s` and the
window `|A| + 18 ≤ j`, `|Aᶜ| + 18 ≤ j` from the balance of `A` and `2 Dmax + 54 ≤ 3 j`. -/
private lemma cbb_term (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) {j Dmax D : ℕ}
    (hwin : 2 * Dmax + 54 ≤ 3 * j) (hjD : j ≤ D) (hDmax : D ≤ Dmax)
    (hn : (Dmax : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) {A : Finset (Fin D)} (hA : A ∈ balList D) :
    eθ (fun θ => |degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
        Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (hsNormSq (diagB Prod.fst A (polarTerm C D A))) := by
  obtain ⟨hb1, hb2⟩ := mem_balList.mp hA
  rw [Fintype.card_fin] at hb1 hb2
  have hcard : A.card + Aᶜ.card = D := by
    have h1 := Finset.card_le_univ A
    rw [Fintype.card_fin] at h1
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hA18 : A.card + 18 ≤ j := by omega
  have hB18 : Aᶜ.card + 18 ≤ j := by omega
  have hD3 : 3 ≤ D := by omega
  have hspan := canonTerm_inSpan (polar D C) Prod.snd hD3 A
  have hT : CutRankLE A (polar D C).size (polarTerm C D A) :=
    cutRankLE_of_inSpan (U := cval (polar D C) Prod.snd)
      (fun r => compI_val_rowsDep Prod.snd (polar D C).gates r A) hspan
  obtain ⟨a, b, ha, hb', hM⟩ := walsh2_lowRank Prod.fst A hT
  have hfun : (fun x : CIdx m → Bool => diagB Prod.fst A (polarTerm C D A) x x) =
      fun x => ∑ S : Finset (CIdx m), ∑ S' : Finset (CIdx m),
        walsh2 (diagB Prod.fst A (polarTerm C D A)) S S' * chi S x * chi S' x :=
    funext fun x => walsh2_inversion _ x x
  have hn' : ((A.card + Aᶜ.card : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    rw [hcard]
    have hDD : (D : ℝ) ≤ Dmax := by exact_mod_cast hDmax
    have h0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    exact le_trans (pow_le_pow_left₀ h0 hDD 2) hn
  have key := diag_transfer_chirp m hm h (walsh2 (diagB Prod.fst A (polarTerm C D A))) a b ha hb' hM
    hA18 hB18 hn'
  rw [hfun]
  refine le_trans key ?_
  unfold hsNormSq
  have h12 : (12 : ℝ) ^ (A.card + Aᶜ.card) ≤ 12 ^ Dmax := by
    apply pow_le_pow_right₀ (by norm_num)
    rw [hcard]
    exact hDmax
  have hsq : Real.sqrt (((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1)) ≤ (Dmax : ℝ) + 1 := by
    have hDr : (A.card : ℝ) + (Aᶜ.card : ℝ) + 1 ≤ (Dmax : ℝ) + 1 := by
      have : ((A.card + Aᶜ.card : ℕ) : ℝ) ≤ Dmax := by
        rw [hcard]; exact_mod_cast hDmax
      push_cast at this
      linarith
    have ha0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ Aᶜ.card := Nat.cast_nonneg _
    have hprod : ((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1) ≤ ((Dmax : ℝ) + 1) ^ 2 := by
      have h1 : ((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1) ≤ ((A.card : ℝ) + (Aᶜ.card : ℝ) + 1) ^ 2 := by
        nlinarith [mul_nonneg ha0 hb0, sq_nonneg (A.card : ℝ), sq_nonneg (Aᶜ.card : ℝ)]
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hDr 2)
    calc Real.sqrt (((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1))
        ≤ Real.sqrt (((Dmax : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (Dmax : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hR : Real.sqrt (((polar D C).size : ℕ) : ℝ) ≤
      Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) := by
    apply Real.sqrt_le_sqrt
    have hDD : (D : ℝ) ≤ Dmax := by exact_mod_cast hDmax
    have hmul := mul_le_mul_of_nonneg_left hDD (show (0 : ℝ) ≤ 2 * (m : ℝ) ^ 3 by positivity)
    rw [polar_size]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [hmul]
  have hK : 0 ≤ (1 + 729 * (Cbox8 : ℝ)) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
      Real.sqrt (∑ S : Finset (CIdx m), ∑ S' : Finset (CIdx m),
        walsh2 (diagB Prod.fst A (polarTerm C D A)) S S' ^ 2) := by
    positivity
  calc (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (A.card + Aᶜ.card) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1)) *
        Real.sqrt (((polar D C).size : ℕ) : ℝ) *
        Real.sqrt (∑ S : Finset (CIdx m), ∑ S' : Finset (CIdx m),
          walsh2 (diagB Prod.fst A (polarTerm C D A)) S S' ^ 2)
      = ((1 + 729 * (Cbox8 : ℝ)) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (∑ S : Finset (CIdx m), ∑ S' : Finset (CIdx m),
            walsh2 (diagB Prod.fst A (polarTerm C D A)) S S' ^ 2)) *
          (12 ^ (A.card + Aᶜ.card) * Real.sqrt (((A.card : ℝ) + 1) * ((Aᶜ.card : ℝ) + 1)) *
            Real.sqrt (((polar D C).size : ℕ) : ℝ)) := by ring
    _ ≤ ((1 + 729 * (Cbox8 : ℝ)) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (∑ S : Finset (CIdx m), ∑ S' : Finset (CIdx m),
            walsh2 (diagB Prod.fst A (polarTerm C D A)) S S' ^ 2)) *
          (12 ^ Dmax * ((Dmax : ℝ) + 1) *
            Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact mul_le_mul (mul_le_mul h12 hsq (by positivity) (by positivity)) hR
          (by positivity) (by positivity)
    _ = _ := by ring

theorem circB_degree_bound (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) {j Dmax : ℕ}
    (hdeg : (toPoly C).totalDegree ≤ Dmax) (hwin : 2 * Dmax + 54 ≤ 3 * j)
    (hn : (Dmax : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) :
    eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
        Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          h2Sum C j Dmax := by
  have hm0 : 0 < m := hm
  have hne : Nonempty (CIdx m) := ⟨(⟨0, pow_pos hm0 3⟩, 0)⟩
  have hj2 : 2 ≤ j := by omega
  have hstep : eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      ∑ D ∈ Icc j Dmax, eθ (fun θ => |(1 / (D.factorial : ℝ)) *
        ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
          (chirpMean m h θ)|) := by
    have hfun : (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) =
        fun θ => |∑ D ∈ Icc j Dmax, (1 / (D.factorial : ℝ)) *
          ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
            (chirpMean m h θ)| := by
      funext θ
      rw [degPart_cubeFn_polar hne C hj2 hdeg]
    rw [hfun]
    exact eθ_abs_sum_le (Icc j Dmax) (fun D θ => (1 / (D.factorial : ℝ)) *
        ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
          (chirpMean m h θ))
  have hterm : ∀ D ∈ Icc j Dmax, eθ (fun θ => |(1 / (D.factorial : ℝ)) *
        ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
          (chirpMean m h θ)|) ≤
      (1 / (D.factorial : ℝ)) * ∑ A ∈ balList D,
        (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
          Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) *
            (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
              Real.sqrt (hsNormSq (diagB Prod.fst A (polarTerm C D A))) := by
    intro D hD
    rw [Finset.mem_Icc] at hD
    have hc : (0 : ℝ) ≤ 1 / (D.factorial : ℝ) := by positivity
    calc eθ (fun θ => |(1 / (D.factorial : ℝ)) *
            ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
              (chirpMean m h θ)|)
        = (1 / (D.factorial : ℝ)) * eθ (fun θ => |∑ A ∈ balList D,
            degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j (chirpMean m h θ)|) :=
          eθ_const_mul_abs _ hc _
      _ ≤ (1 / (D.factorial : ℝ)) * ∑ A ∈ balList D,
          (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
            Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) *
              (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
                Real.sqrt (hsNormSq (diagB Prod.fst A (polarTerm C D A))) := by
          apply mul_le_mul_of_nonneg_left _ hc
          refine le_trans (eθ_abs_sum_le (balList D)
            (fun A θ => degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j (chirpMean m h θ))) ?_
          exact Finset.sum_le_sum fun A hA => cbb_term m hm h C hwin hD.1 hD.2 hn hA
  calc eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|)
      ≤ ∑ D ∈ Icc j Dmax, eθ (fun θ => |(1 / (D.factorial : ℝ)) *
          ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j
            (chirpMean m h θ)|) := hstep
    _ ≤ ∑ D ∈ Icc j Dmax, (1 / (D.factorial : ℝ)) * ∑ A ∈ balList D,
          (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
            Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) *
              (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
                Real.sqrt (hsNormSq (diagB Prod.fst A (polarTerm C D A))) :=
          Finset.sum_le_sum hterm
    _ = (1 + 729 * (Cbox8 : ℝ)) * 12 ^ Dmax * ((Dmax : ℝ) + 1) *
          Real.sqrt ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * Dmax) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
            h2Sum C j Dmax := by
          unfold h2Sum
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun A _ => ?_
          ring

end GwExponent.Algebra

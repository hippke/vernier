-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import GwExponent.Algebra.DegreeWindow
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.ChirpFrame
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.Box8Main

/-!
# Both degree tails for an arbitrary cube function, chirp labels (package `SpXTails`)

Source: SPINE2.md Cor 3.2, proof of (L) and (U) ("(L) and (U) hold for every p, because they use only
`‖f_j‖ ≤ σ`"), i.e. LOWER Lemma 1.5 in its corrected form, here as the two tail bounds separately (part A's
`chirp_degree_window` only bounds `gap`; the spine argument needs `E_θ ∑_{tail} |f_j|`).
- low tail: `E_θ ∑_{1 ≤ j < j0} |f_j(μ_θ)| ≤ σ · winErr m h j0` (CircB's `winErr`: one-slot bound below 8,
  box-8 frame bound `729 Cbox8 h^{2j}/m^6` from 8 on);
- high tail: `E_θ ∑_{j1 < j ≤ |ι|} |f_j(μ_θ)| ≤ σ ∑_{j1 < j ≤ |ι|} √(h^{2j}/j!)` (pointwise Cauchy-Schwarz).
No hypothesis on `f` (any polynomial, any circuit); `σ = √(nullVar f)`.

Proof plan. Copy the per-degree steps of `degree_window` (DegreeWindow.lean, proof): for `j ≥ 1`,
`E|f_j| ≤ √(E f_j²) ≤ √(K_j ‖f_j‖²)` with the frame bound `FrameBound μ j K_j` applied to the coefficient tensor of
`f_j` (the tensor `w ↦ [w injective] f̂(image w)/j!`, as in `degree_window`), `‖f_j‖² = degNormSq f j ≤ nullVar f`;
frame constants as in `chirp_degree_window` (`dw_frame_of_oneSlot` with `chirp_oneSlot` below 8, `chirp_frame
chirpBoxCount8_explicit` from 8 on, `chirp_normSq`); split at 8 as `dw_sum_split`. High tail: `|f_j(μ)| ≤
‖f_j‖ (∑_{|S| = j} μ^{2S})^{1/2} ≤ σ √(h^{2j}/j!)` (Cauchy-Schwarz over `powersetCard j`, then
`∑_{|S|=j} ∏ μ_i² ≤ (∑ μ_i²)^j / j!`, the elementary-symmetric bound used in `degree_window`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `eθ` of a finite sum is the sum of the `eθ`s. -/
private lemma spx_eθ_sum {κ : Type*} (s : Finset κ) (g : κ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, g j θ) = ∑ j ∈ s, eθ (g j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- `eθ` commutes with scalar multiplication. -/
private lemma spx_eθ_const_mul (a : ℝ) (f : Θ → ℝ) : eθ (fun θ => a * f θ) = a * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

/-- `eθ` is monotone. -/
private lemma spx_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- A pointwise bound by a nonnegative constant passes to `eθ`. -/
private lemma spx_eθ_le_const {φ : Θ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ θ, φ θ ≤ c) : eθ φ ≤ c := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0, hc]
  · have hn : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.2 hpos
    rw [div_le_iff₀ hn]
    calc ∑ θ, φ θ ≤ ∑ _θ : Θ, c := Finset.sum_le_sum fun θ _ => h θ
      _ = c * (Fintype.card Θ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [DecidableEq ι] [Fintype Θ] in
/-- Splitting off the first letter of a word of length `k + 1`. -/
private lemma spx_split_first (μ : Θ → ι → ℝ) (k : ℕ) (c : (Fin (k + 1) → ι) → ℝ) (θ : Θ) :
    ∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)
      = ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) * ∑ i, μ θ i * c (Fin.cons i w') := by
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

omit [DecidableEq ι] [Fintype Θ] in
/-- `∑_{w'} ∏ₜ μ_{w' t}² = (∑ᵢ μᵢ²)^k`. -/
private lemma spx_sum_prod_sq (μ : Θ → ι → ℝ) (k : ℕ) (θ : Θ) :
    ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) ^ 2 = (∑ i, μ θ i ^ 2) ^ k := by
  classical
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) i => μ θ i ^ 2), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

omit [DecidableEq ι] in
/-- Frame bound at word length `j ≥ 1` from the one-slot bound, for `0 ≤ H` (same argument as
`DegreeWindow.dw_frame_of_oneSlot`, which is private there). -/
private lemma spx_frame_of_oneSlot (μ : Θ → ι → ℝ) {A H : ℝ} (hA : OneSlot μ A)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (j : ℕ) (hj : 1 ≤ j) :
    FrameBound μ j (A * H ^ (j - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro c
  simp only [Nat.add_sub_cancel]
  set u : (Fin k → ι) → Θ → ℝ := fun w' θ => ∑ i, μ θ i * c (Fin.cons i w') with hu
  have hpt : ∀ θ, (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2
      ≤ H ^ k * ∑ w', u w' θ ^ 2 := by
    intro θ
    rw [spx_split_first]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [spx_sum_prod_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) (hH θ) k)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc eθ (fun θ => (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2)
      ≤ eθ (fun θ => H ^ k * ∑ w', u w' θ ^ 2) := spx_eθ_mono hpt
    _ = H ^ k * ∑ w', eθ (fun θ => u w' θ ^ 2) := by
        rw [spx_eθ_const_mul, spx_eθ_sum Finset.univ (fun w' θ => u w' θ ^ 2)]
    _ ≤ H ^ k * ∑ w' : Fin k → ι, A * ∑ i, c (Fin.cons i w') ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' _ => hA _) (pow_nonneg hH0 k)
    _ = A * H ^ k * ∑ w, c w ^ 2 := by
        rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
          ← Finset.mul_sum]
        simp only [Fin.consEquiv_apply]
        ring

/-- The per-degree frame constant of the chirp, as in `chirp_degree_window`: one-slot below `8`,
box-8 frame from `8` on. -/
private noncomputable def spxK (m : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  if j < 8 then 260 * h ^ (2 * j) / (m : ℝ) else 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6

end Generic

/-- Per-degree frame bound of the chirp for every word length `j ≥ 1`. -/
private lemma spx_frame (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    FrameBound (chirpMean m h) j (spxK m h j) := by
  unfold spxK
  split_ifs with hj8
  · have hA := spx_frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
      (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj
    have e : 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1) = 260 * h ^ (2 * j) / (m : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ← pow_mul]
      ring
    rw [e] at hA
    exact hA
  · exact chirp_frame chirpBoxCount8_explicit m hm h j (by omega)

/-- The frame constants `√(spxK/j!)` sum to `winErr` over `[1, j0)`. -/
private lemma spx_sum_eq (m : ℕ) (h : ℝ) (j0 : ℕ) :
    ∑ j ∈ Ico 1 j0, Real.sqrt (spxK m h j / (j.factorial : ℝ)) = winErr m h j0 := by
  unfold winErr
  rcases le_total j0 8 with h1 | h1
  · rw [min_eq_right h1, Finset.Ico_eq_empty_of_le h1, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < 8 := by have := (Finset.mem_Ico.1 hj).2; omega
    simp only [spxK, hlt, ↓reduceIte, div_div]
  · rw [min_eq_left h1, ← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 8) h1]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < 8 := by have := (Finset.mem_Ico.1 hj).2; omega
      simp only [spxK, hlt, ↓reduceIte, div_div]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hge : ¬ j < 8 := by have := (Finset.mem_Ico.1 hj).1; omega
      simp only [spxK, hge, ↓reduceIte, div_div]

/-- Low tail: `E_θ ∑_{1 ≤ j < j0} |f_j(μ_θ)| ≤ σ · winErr m h j0`. -/
theorem spx_low_tail (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) (j0 : ℕ) :
    eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (chirpMean m h θ)|) ≤ Real.sqrt (nullVar f) * winErr m h j0 := by
  have hdeg : ∀ j ∈ Ico 1 j0,
      eθ (fun θ => |degPart f j (chirpMean m h θ)|) ≤ Real.sqrt (spxK m h j / (j.factorial : ℝ)) * Real.sqrt (nullVar f) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
    calc eθ (fun θ => |degPart f j (chirpMean m h θ)|)
        ≤ Real.sqrt (spxK m h j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) :=
          degPart_frame (chirpMean m h) f (spx_frame m hm h j hj1)
      _ ≤ Real.sqrt (spxK m h j / (j.factorial : ℝ)) * Real.sqrt (nullVar f) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (degNormSq_le_nullVar f hj1)) (Real.sqrt_nonneg _)
  calc eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (chirpMean m h θ)|)
      = ∑ j ∈ Ico 1 j0, eθ (fun θ => |degPart f j (chirpMean m h θ)|) :=
        spx_eθ_sum (Ico 1 j0) (fun j θ => |degPart f j (chirpMean m h θ)|)
    _ ≤ ∑ j ∈ Ico 1 j0, Real.sqrt (spxK m h j / (j.factorial : ℝ)) * Real.sqrt (nullVar f) :=
        Finset.sum_le_sum hdeg
    _ = (∑ j ∈ Ico 1 j0, Real.sqrt (spxK m h j / (j.factorial : ℝ))) * Real.sqrt (nullVar f) :=
        (Finset.sum_mul _ _ _).symm
    _ = Real.sqrt (nullVar f) * winErr m h j0 := by
        rw [spx_sum_eq]
        ring

/-- High tail: `E_θ ∑_{j1 < j ≤ |ι|} |f_j(μ_θ)| ≤ σ ∑_{j1 < j ≤ |ι|} √(h^{2j}/j!)`. -/
theorem spx_high_tail (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) (j1 : ℕ) :
    eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), |degPart f j (chirpMean m h θ)|) ≤
      Real.sqrt (nullVar f) * ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) := by
  have hc : 0 ≤ Real.sqrt (nullVar f) *
      ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  refine spx_eθ_le_const hc fun θ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
  calc |degPart f j (chirpMean m h θ)|
      ≤ Real.sqrt (degNormSq f j) * Real.sqrt ((∑ i, chirpMean m h θ i ^ 2) ^ j / (j.factorial : ℝ)) :=
        degPart_abs_le f j (chirpMean m h θ)
    _ = Real.sqrt (degNormSq f j) * Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) := by
        rw [chirp_normSq m hm h θ, pow_mul]
    _ ≤ Real.sqrt (nullVar f) * Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (degNormSq_le_nullVar f hj1)) (Real.sqrt_nonneg _)

end GwExponent.Algebra

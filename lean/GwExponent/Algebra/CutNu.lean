-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDecomp

/-!
# The atomic cut norm `ν_R` (package `CutNu`)

CANCEL.md Prop 1.1 (iii), (iv) and Thm 1.2 with the infimum: `ν_R(T) ≤ ‖T‖` for an atom (one term of rank
`≤ R` on a balanced cut), every tensor has a cut decomposition when `|κ| ≥ 2` and `R ≥ 1` (so the infimum is
over a nonempty set), and `E_θ |T(μ_θ)| ≤ (Lemma-3.1 constant) · ν_R(T)` for set-multilinear `T`, `|κ| ≥ 24`.
Prop 1.1 (i) (norm axioms) and (ii) (duality) are not formalised.

Proof plan.
1. `nuR_nonneg`: `Real.sInf_nonneg` (every element is a sum of square roots).
2. `nuR_le_sum`: `csInf_le` with `BddBelow` from step 1's argument (`⟨0, …⟩`).
3. `nuR_le_tNorm_of_atom`: `nuR_le_sum` with `K = 1`, `Ts = fun _ => T` (`Fin.sum_univ_one`).
4. `exists_cutDecomp`: a balanced cut exists (`Finset.exists_subset_card_eq` with `A.card = |κ| / 2`;
   `Finset.card_compl`; `omega`). Decompose `T = ∑_{w₀} T w₀ · δ_{w₀}`, indexed by
   `Fintype.equivFin (κ → ι)`; `δ_{w₀} w = [∀ c ∈ A, w c = w₀ c] · [∀ c ∈ Aᶜ, w c = w₀ c]` has
   `CutRankLE A 1`, hence `CutRankLE A R` for `R ≥ 1` (pad with zero factors: `u r = 0` for `r ≠ 0`).
   Pointwise `T w = ∑_{w₀} T w₀ δ_{w₀} w` by `Finset.sum_ite_eq`.
5. `resp_le_nuR`: with `c` the constant, `resp μ T ≤ c · x` for every element `x` of the set
   (`resp_le_of_decomp`); the set is nonempty (step 4, `|κ| ≥ 24 ≥ 2`); if `c = 0` done, else
   `le_csInf` applied to `resp/c`. `resp_le_nuR_chirp`: same with `resp_le_of_decomp_chirp`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If the rows in `B` of `w` and `w'` agree, the indicator "the rows in `B` agree with `w₀`" agrees too. -/
private theorem agree_ind_eq (B : Finset κ) (w₀ w w' : κ → ι) (h : ∀ c ∈ B, w c = w' c) :
    (if ∀ c ∈ B, w c = w₀ c then (1 : ℝ) else 0) = (if ∀ c ∈ B, w' c = w₀ c then (1 : ℝ) else 0) := by
  have key : (∀ c ∈ B, w c = w₀ c) ↔ (∀ c ∈ B, w' c = w₀ c) :=
    ⟨fun h1 c hc => by rw [← h c hc]; exact h1 c hc, fun h1 c hc => by rw [h c hc]; exact h1 c hc⟩
  by_cases hw : ∀ c ∈ B, w c = w₀ c
  · rw [if_pos hw, if_pos (key.1 hw)]
  · rw [if_neg hw, if_neg (fun h' => hw (key.2 h'))]

/-- The indicator "the rows in `B` agree with `w₀`" depends only on the rows in `B`. -/
private theorem rowsDep_agree (B : Finset κ) (w₀ : κ → ι) :
    RowsDep B (fun w => if ∀ c ∈ B, w c = w₀ c then (1 : ℝ) else 0) :=
  fun w w' hww' => agree_ind_eq B w₀ w w' hww'

/-- A single word `w₀` with coefficient `t` has cut rank at most `R` on any cut, for every `R ≥ 1`:
`[w = w₀]` is the product of the indicator of "agree on `A`" and of "agree on `Aᶜ`", and the other
`R - 1` rank slots are zero. -/
private theorem cutRankLE_point (A : Finset κ) {R : ℕ} (hR : 1 ≤ R) (w₀ : κ → ι) (t : ℝ) :
    CutRankLE A R (fun w => if w = w₀ then t else 0) := by
  refine ⟨fun r w => if (r : ℕ) = 0 then t * (if ∀ c ∈ A, w c = w₀ c then (1 : ℝ) else 0) else 0,
    fun r w => if (r : ℕ) = 0 then (if ∀ c ∈ Aᶜ, w c = w₀ c then (1 : ℝ) else 0) else 0,
    ?_, ?_, ?_⟩
  · intro r w w' hww'
    by_cases h : (r : ℕ) = 0
    · simp only [h, ↓reduceIte]
      rw [agree_ind_eq A w₀ w w' hww']
    · simp only [h, ↓reduceIte]
  · intro r w w' hww'
    by_cases h : (r : ℕ) = 0
    · simp only [h, ↓reduceIte]
      rw [agree_ind_eq Aᶜ w₀ w w' hww']
    · simp only [h, ↓reduceIte]
  · intro w
    rw [Finset.sum_eq_single (⟨0, hR⟩ : Fin R)]
    · simp only [↓reduceIte]
      by_cases hw : w = w₀
      · subst hw
        simp
      · have hnot : ¬ ((∀ c ∈ A, w c = w₀ c) ∧ (∀ c ∈ Aᶜ, w c = w₀ c)) := by
          rintro ⟨h1, h2⟩
          apply hw
          funext c
          by_cases hc : c ∈ A
          · exact h1 c hc
          · exact h2 c (Finset.mem_compl.mpr hc)
        rw [if_neg hw]
        by_cases h1 : ∀ c ∈ A, w c = w₀ c
        · have h2 : ¬ ∀ c ∈ Aᶜ, w c = w₀ c := fun h2 => hnot ⟨h1, h2⟩
          rw [if_pos h1, if_neg h2]
          ring
        · rw [if_neg h1]
          ring
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp only [hb0, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Step 2 of the plan: any element of the decomposition set is `≥ 0`. -/
private theorem tNorm_nonneg' (S : (κ → ι) → ℝ) : 0 ≤ tNorm S :=
  Real.sqrt_nonneg _

theorem nuR_nonneg (R : ℕ) (T : (κ → ι) → ℝ) : 0 ≤ nuR R T := by
  unfold nuR
  apply Real.sInf_nonneg
  rintro x ⟨K, Ts, A, -, rfl⟩
  exact Finset.sum_nonneg fun k _ => tNorm_nonneg' (Ts k)

theorem nuR_le_sum {R : ℕ} {T : (κ → ι) → ℝ} {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ)
    (hdec : IsCutDecomp R T Ts A) : nuR R T ≤ ∑ k, tNorm (Ts k) := by
  unfold nuR
  refine csInf_le ⟨0, ?_⟩ ⟨K, Ts, A, hdec, rfl⟩
  rintro x ⟨K', Ts', A', -, rfl⟩
  exact Finset.sum_nonneg fun k _ => tNorm_nonneg' (Ts' k)

theorem nuR_le_tNorm_of_atom {R : ℕ} {T : (κ → ι) → ℝ} (A : Finset κ) (hA : Balanced A)
    (hR : CutRankLE A R T) : nuR R T ≤ tNorm T := by
  have hdec : IsCutDecomp R T (fun _ : Fin 1 => T) (fun _ : Fin 1 => A) := by
    unfold IsCutDecomp
    exact ⟨by simp, fun _ => ⟨hA, hR⟩⟩
  refine (nuR_le_sum _ _ hdec).trans (le_of_eq ?_)
  simp

theorem exists_cutDecomp (hκ : 2 ≤ Fintype.card κ) {R : ℕ} (hR : 1 ≤ R) (T : (κ → ι) → ℝ) :
    ∃ (K : ℕ) (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ), IsCutDecomp R T Ts A := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset κ))
    (n := Fintype.card κ / 2) (by rw [Finset.card_univ]; exact Nat.div_le_self _ _)
  have hbal : Balanced A := by
    unfold Balanced
    rw [Finset.card_compl, hA]
    omega
  refine ⟨Fintype.card (κ → ι),
    fun k w => if w = (Fintype.equivFin (κ → ι)).symm k then T ((Fintype.equivFin (κ → ι)).symm k) else 0,
    fun _ => A, ?_⟩
  unfold IsCutDecomp
  refine ⟨?_, fun k => ⟨hbal, cutRankLE_point A hR _ _⟩⟩
  funext w
  rw [Finset.sum_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (κ → ι)).symm (fun w' => if w = w' then T w' else 0)]
  simp

/-- Common finishing step: `r ≤ P · x` for all `x` in a nonempty set `S`, `P ≥ 0`, gives
`r ≤ P · sInf S`. -/
private theorem le_mul_csInf_of_forall {P r : ℝ} {S : Set ℝ} (hP : 0 ≤ P) (hS : S.Nonempty)
    (h : ∀ x ∈ S, r ≤ P * x) : r ≤ P * sInf S := by
  rcases hP.eq_or_lt with h0 | hpos
  · obtain ⟨x, hx⟩ := hS
    have hx' := h x hx
    rw [← h0, zero_mul] at hx' ⊢
    exact hx'
  · have hle : r / P ≤ sInf S :=
      le_csInf hS fun x hx => (div_le_iff₀ hpos).2 (by rw [mul_comm]; exact h x hx)
    rw [mul_comm]
    exact (div_le_iff₀ hpos).1 hle

theorem resp_le_nuR (μ : Θ → ι → ℝ) {C0 H D : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < D)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / D)) (χ : ι → κ) (hκ : 24 ≤ Fintype.card κ)
    {R : ℕ} (hR : 1 ≤ R) (T : (κ → ι) → ℝ) (hT : SetML χ T) :
    resp μ T ≤
      C0 * Real.sqrt (2 ^ Fintype.card κ) *
        Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D * nuR R T := by
  obtain ⟨K, Ts, A, hdec⟩ := exists_cutDecomp (by omega : 2 ≤ Fintype.card κ) hR T
  have hne : {x : ℝ | ∃ (K : ℕ) (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ),
      IsCutDecomp R T Ts A ∧ ∑ k, tNorm (Ts k) = x}.Nonempty :=
    ⟨_, K, Ts, A, hdec, rfl⟩
  unfold nuR
  refine le_mul_csInf_of_forall ?_ hne ?_
  · exact div_nonneg (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hD.le
  · rintro x ⟨K', Ts', A', hdec', rfl⟩
    exact resp_le_of_decomp μ hC0 hH hD hfr χ hκ T hT Ts' A' hdec'

theorem resp_le_nuR_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (hj : 24 ≤ j) (χ : CIdx m → Fin j)
    {R : ℕ} (hR : 1 ≤ R) (T : (Fin j → CIdx m) → ℝ) (hT : SetML χ T) :
    resp (chirpMean m h) T ≤
      729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 * nuR R T := by
  have hκ2 : 2 ≤ Fintype.card (Fin j) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨K, Ts, A, hdec⟩ := exists_cutDecomp hκ2 hR T
  have hne : {x : ℝ | ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
      IsCutDecomp R T Ts A ∧ ∑ k, tNorm (Ts k) = x}.Nonempty :=
    ⟨_, K, Ts, A, hdec, rfl⟩
  unfold nuR
  refine le_mul_csInf_of_forall ?_ hne ?_
  · positivity
  · rintro x ⟨K', Ts', A', hdec', rfl⟩
    exact resp_le_of_decomp_chirp m hm h hj χ T hT Ts' A' hdec'

end GwExponent.Algebra

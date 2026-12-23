-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValTensorPow
import GwExponent.Algebra.SymWords

/-!
# Lemma 4 of VALIANT.md: low-degree capacity, generic form (package `ValLowDeg`)

Statement. Let `f` have Walsh degree `≤ J` (`J ≥ 1`), let `V > 0` with `Var₀ f ≤ V`, `δ > 0`, and let `K_j ≥ 0`
be frame constants at word length `q_j · j` (`q_j = qExp j = ⌈8/j⌉`) for `1 ≤ j ≤ J`. Then
  `#{θ : |E_θ f - E₀ f| ≥ δ √V} ≤ card Θ · ∑_{j=1}^J K_j (J/δ)^{2 q_j}  ( = card Θ · lCount K J δ )`.
For the chirp, `card Θ = n²` and `K_j = 729 C h^{2 j q_j} n^{-2}`, which is VALIANT.md's
`L_J(δ) = ∑_j C h^{2 j q_j} (J/δ)^{2 q_j}` (see `ValChirpLowDeg`).

Deviation from VALIANT.md: the threshold is `δ √V` for any `V ≥ Var₀ f`, `V > 0` (VALIANT.md: `V = Var₀ f > 0`).
This is what Theorem 5 needs (it applies the lemma to `T^small` with `V = Var₀ T`), and it avoids the case
`Var₀ T^small = 0`.

Source: VALIANT.md 3.2, Lemma 4.

Proof plan.
1. `markov_count`: for `θ` in the filter `a^{2q} ≤ |X θ|^{2q} = X θ^{2q}` (`pow_le_pow_left₀`, `pow_mul`,
   `sq_abs`); sum over the filter, `Finset.sum_le_sum_of_subset_of_nonneg` (terms `X^{2q} = (X^q)² ≥ 0`),
   `Finset.card_nsmul_le_sum`-style; `eθ` unfolds to `(∑ θ, …)/card Θ`; if `card Θ = 0` both sides are `0`
   (`Finset.univ_eq_empty`), else `mul_div_cancel₀`.
2. `degPart_eq_zero_of_deg`: unfold `degPart`; every `S ∈ powersetCard j univ` has `|S| = j > J`
   (`Finset.mem_powersetCard`), so `walsh f S = 0` (`Finset.sum_eq_zero`).
3. `shift_eq_sum_low`: `shift_eq_sum_degPart` (Walsh.lean) sums over `Icc 1 |ι|`; terms with `j > J` vanish
   (step 2), terms with `j > |ι|` vanish (`degPart_eq_zero_of_gt`). Compare both sums with
   `∑_{j ∈ Icc 1 (max J |ι|)}` (`Finset.sum_subset`).
4. `lowdeg_count`: put `a = δ √V / J > 0`. If `δ√V ≤ |∑_{j=1}^J F_j|` then some `j ∈ Icc 1 J` has `a ≤ |F_j|`
   (otherwise `|∑ F_j| ≤ ∑ |F_j| < J a = δ √V`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_lt_sum_of_nonempty`,
   `Finset.card_Icc`). So the filter is inside `⋃_j filter (a ≤ |F_j(μ_θ)|)`; `Finset.card_biUnion_le`.
   For each `j`: `F_j = ∑_w symCoef f j w ∏ μ_{w t}` (`degPart_eq_symWords`, SymWords.lean),
   `markov_count` with `q = qExp j`, then `frame_pow` (ValTensorPow) with `c = symCoef f j`:
   `E F_j^{2q} ≤ K_j (‖f_j‖²/j!)^q ≤ K_j V^q` (`symCoef_normSq`, `degNormSq_le_nullVar`, `Nat.factorial_pos`,
   `div_le_self`, `pow_le_pow_left₀`, `K_j ≥ 0`). Hence `card ≤ card Θ · K_j V^q / a^{2q} = card Θ · K_j (J/δ)^{2q}`
   (`a^{2q} = (δ²V/J²)^q`, `Real.sq_sqrt`, `div_pow`, `field_simp`). Sum over `j` gives `lCount`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem markov_count (X : Θ → ℝ) {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ((univ.filter (fun θ => a ≤ |X θ|)).card : ℝ) * a ^ (2 * q) ≤
      Fintype.card Θ * eθ (fun θ => X θ ^ (2 * q)) := by
  have hsum : (Fintype.card Θ : ℝ) * eθ (fun θ => X θ ^ (2 * q)) = ∑ θ, X θ ^ (2 * q) := by
    unfold eθ
    rcases eq_or_ne (Fintype.card Θ) 0 with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      simp
    · have hn : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      field_simp
  have h1 : ((univ.filter (fun θ => a ≤ |X θ|)).card : ℝ) * a ^ (2 * q)
      = ∑ θ ∈ univ.filter (fun θ => a ≤ |X θ|), a ^ (2 * q) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∀ θ ∈ univ.filter (fun θ => a ≤ |X θ|), a ^ (2 * q) ≤ X θ ^ (2 * q) := by
    intro θ hθ
    have hθ' : a ≤ |X θ| := (Finset.mem_filter.1 hθ).2
    calc a ^ (2 * q) ≤ |X θ| ^ (2 * q) := pow_le_pow_left₀ ha.le hθ' _
      _ = X θ ^ (2 * q) := by rw [pow_mul, pow_mul, sq_abs]
  have h3 : ∑ θ ∈ univ.filter (fun θ => a ≤ |X θ|), X θ ^ (2 * q) ≤ ∑ θ, X θ ^ (2 * q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun θ _ _ => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) q
  calc ((univ.filter (fun θ => a ≤ |X θ|)).card : ℝ) * a ^ (2 * q)
      = ∑ θ ∈ univ.filter (fun θ => a ≤ |X θ|), a ^ (2 * q) := h1
    _ ≤ ∑ θ ∈ univ.filter (fun θ => a ≤ |X θ|), X θ ^ (2 * q) := Finset.sum_le_sum h2
    _ ≤ ∑ θ, X θ ^ (2 * q) := h3
    _ = (Fintype.card Θ : ℝ) * eθ (fun θ => X θ ^ (2 * q)) := hsum.symm

theorem degPart_eq_zero_of_deg (f : (ι → Bool) → ℝ) {J : ℕ}
    (hdeg : ∀ S : Finset ι, J < S.card → walsh f S = 0) {j : ℕ} (hj : J < j) (y : ι → ℝ) :
    degPart f j y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card = j := (Finset.mem_powersetCard.1 hS).2
  rw [hdeg S (by rw [hcard]; exact hj), zero_mul]

theorem shift_eq_sum_low (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {J : ℕ}
    (hdeg : ∀ S : Finset ι, J < S.card → walsh f S = 0) (θ : Θ) :
    shift μ f θ = ∑ j ∈ Icc 1 J, degPart f j (μ θ) := by
  rw [shift_eq_sum_degPart]
  have hM1 : Icc 1 J ⊆ Icc 1 (max J (Fintype.card ι)) :=
    Finset.Icc_subset_Icc le_rfl (le_max_left _ _)
  have hM2 : Icc 1 (Fintype.card ι) ⊆ Icc 1 (max J (Fintype.card ι)) :=
    Finset.Icc_subset_Icc le_rfl (le_max_right _ _)
  have e1 : ∑ j ∈ Icc 1 J, degPart f j (μ θ) = ∑ j ∈ Icc 1 (max J (Fintype.card ι)), degPart f j (μ θ) :=
    Finset.sum_subset hM1 fun j hj hj' => by
      have hJ : J < j := by
        by_contra h
        exact hj' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, not_lt.1 h⟩)
      exact degPart_eq_zero_of_deg f hdeg hJ _
  have e2 : ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ)
      = ∑ j ∈ Icc 1 (max J (Fintype.card ι)), degPart f j (μ θ) :=
    Finset.sum_subset hM2 fun j hj hj' => by
      have hc : Fintype.card ι < j := by
        by_contra h
        exact hj' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, not_lt.1 h⟩)
      exact degPart_eq_zero_of_gt f hc _
  rw [e2, e1]

/-- **VALIANT.md Lemma 4** (generic): a statistic of Walsh degree `≤ J` detects at most
`card Θ · lCount K J δ` labels at level `δ √V`. -/
theorem lowdeg_count (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {J : ℕ} (hJ : 1 ≤ J)
    (hdeg : ∀ S : Finset ι, J < S.card → walsh f S = 0)
    {V δ : ℝ} (hV : 0 < V) (hfV : nullVar f ≤ V) (hδ : 0 < δ)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 J, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 J, FrameBound μ (qExp j * j) (K j)) :
    ((univ.filter (fun θ => δ * Real.sqrt V ≤ |shift μ f θ|)).card : ℝ) ≤
      Fintype.card Θ * lCount K J δ := by
  classical
  have hsqrt : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
  have hJpos : (0 : ℝ) < J := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hJ0)
  have hδ0 : δ ≠ 0 := hδ.ne'
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = δ * Real.sqrt V / J := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact div_pos (mul_pos hδ hsqrt) hJpos
  -- every detected label has some degree-`j` part at least `a` in absolute value
  have hcover : univ.filter (fun θ => δ * Real.sqrt V ≤ |shift μ f θ|)
      ⊆ (Icc 1 J).biUnion (fun j => univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)) := by
    intro θ hθ
    obtain ⟨-, hθ2⟩ := Finset.mem_filter.1 hθ
    rw [shift_eq_sum_low μ f hdeg θ] at hθ2
    rw [Finset.mem_biUnion]
    by_contra hcon
    have hlt : ∀ j ∈ Icc 1 J, |degPart f j (μ θ)| < a := by
      intro j hj
      by_contra h
      exact hcon ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩⟩
    have habs : |∑ j ∈ Icc 1 J, degPart f j (μ θ)| ≤ ∑ j ∈ Icc 1 J, |degPart f j (μ θ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hlt_sum : ∑ j ∈ Icc 1 J, |degPart f j (μ θ)| < ∑ j ∈ Icc 1 J, a :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩ hlt
    have hconst : ∑ j ∈ Icc 1 J, a = δ * Real.sqrt V := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ha_def]
      have hJc : J + 1 - 1 = J := by omega
      rw [hJc]
      field_simp
    linarith
  -- Markov and frame bound for each degree j
  have hj_bound : ∀ j ∈ Icc 1 J,
      ((univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)).card : ℝ)
        ≤ Fintype.card Θ * (K j * ((J : ℝ) / δ) ^ (2 * qExp j)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hM := markov_count (fun θ => degPart f j (μ θ)) ha (qExp j)
    have hE : eθ (fun θ => degPart f j (μ θ) ^ (2 * qExp j))
        ≤ K j * V ^ qExp j := by
      have hEq : eθ (fun θ => degPart f j (μ θ) ^ (2 * qExp j))
          = eθ (fun θ => (∑ w : Fin j → ι, symCoef f j w * ∏ t, μ θ (w t)) ^ (2 * qExp j)) := by
        unfold eθ
        simp only [degPart_eq_symWords]
      rw [hEq]
      refine (frame_pow μ (hK j hj) (symCoef f j)).trans ?_
      rw [symCoef_normSq]
      refine mul_le_mul_of_nonneg_left ?_ (hK0 j hj)
      refine pow_le_pow_left₀ (div_nonneg (degNormSq_nonneg f j) (Nat.cast_nonneg _)) ?_ _
      calc degNormSq f j / (j.factorial : ℝ) ≤ degNormSq f j :=
            div_le_self (degNormSq_nonneg f j) (Nat.one_le_cast.2 (Nat.factorial_pos j))
        _ ≤ nullVar f := degNormSq_le_nullVar f hj1
        _ ≤ V := hfV
    have hVq : V ^ qExp j = a ^ (2 * qExp j) * ((J : ℝ) / δ) ^ (2 * qExp j) := by
      have hprod : a * ((J : ℝ) / δ) = Real.sqrt V := by
        rw [ha_def]
        field_simp
      rw [← mul_pow, hprod, pow_mul, Real.sq_sqrt hV.le]
    have hmain : ((univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)).card : ℝ) * a ^ (2 * qExp j)
        ≤ Fintype.card Θ * (K j * V ^ qExp j) :=
      le_trans (markov_count (fun θ => degPart f j (μ θ)) ha (qExp j))
        (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
    refine le_of_mul_le_mul_right ?_ (pow_pos ha (2 * qExp j))
    calc ((univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)).card : ℝ) * a ^ (2 * qExp j)
        ≤ Fintype.card Θ * (K j * V ^ qExp j) := hmain
      _ = (Fintype.card Θ * (K j * ((J : ℝ) / δ) ^ (2 * qExp j))) * a ^ (2 * qExp j) := by
        rw [hVq]
        ring
  -- sum over the degrees
  calc ((univ.filter (fun θ => δ * Real.sqrt V ≤ |shift μ f θ|)).card : ℝ)
      ≤ (((Icc 1 J).biUnion (fun j => univ.filter (fun θ => a ≤ |degPart f j (μ θ)|))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcover
    _ ≤ ((∑ j ∈ Icc 1 J, (univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ Icc 1 J, ((univ.filter (fun θ => a ≤ |degPart f j (μ θ)|)).card : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ j ∈ Icc 1 J, Fintype.card Θ * (K j * ((J : ℝ) / δ) ^ (2 * qExp j)) :=
        Finset.sum_le_sum hj_bound
    _ = Fintype.card Θ * lCount K J δ := by
        unfold lCount
        rw [Finset.mul_sum]

end GwExponent.Algebra

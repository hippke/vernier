-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.ESym
import GwExponent.Algebra.LowOrder
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.ChirpFrame

/-!
# Lemma 1.5 (degree window), finite and corrected form (package `DegreeWindow`)

Generic: for any `j₀ ≤ j₁` (no relation needed), frame constants `K_j` for `1 ≤ j < j₀` and `‖μ_θ‖² ≤ H`,
  `Δ ≤ σ (∑_{1≤j<j₀} √(K_j/j!) + ∑_{j₁<j≤|ι|} √(H^j/j!)) + ∑_{j₀≤j≤j₁} E_θ|F_j(μ_θ)|`.

Chirp instance with `K_j = 260 h^{2j}/m` (`j < 8`) and `729 C h^{2j}/m⁶` (`j ≥ 8`), and the geometric
bound `lambda_tail_geom` for the middle range.

**Correction to LOWER.md.** LOWER.md claims the window can start at `J_crit = min{j : λ_j ≥ 1}` with an
`o(σ)` remainder, because `∑_{8≤j<J_crit} √(C₀ λ_j) = O(√ρ)`. That is false for the top term:
`λ_{J_crit - 1} ∈ [J_crit/h², 1)` can be arbitrarily close to `1`, so the sum is only `≤ √C₀/(1 - √ρ)`,
not `o(1)`. `lambda_tail_geom` shows what is true: the sum up to `j₀ - 1` is controlled by its top term
`√λ_{j₀-1}`. Starting the window at `J_crit - 1` gives the `O(√ρ)` remainder
(`λ_{J_crit - 2} ≤ ρ λ_{J_crit - 1} < ρ`).

Source: LOWER.md sect. 1.4, Lemma 1.5.

Proof plan.
`degree_window`: `gap = E_θ ∑_{1≤j≤|ι|} F_j(μ_θ)` (`shift_eq_sum_degPart`), `|E X| ≤ E|X|`, triangle inequality,
split `Icc 1 |ι| ⊆ Ico 1 j₀ ∪ Icc j₀ j₁ ∪ Ioc j₁ |ι|` (all terms `≥ 0`, overlaps allowed);
low range `degPart_frame` + `degNormSq_le_nullVar`; high range `degPart_abs_le` pointwise with `(∑ μ²)^j ≤ H^j`.
`lambda_tail_geom`: `a_{j-1} ≤ ρ a_j` for `a_j = h^{2j}/j!`, `j ≤ j₀ - 1` (`Nat.factorial_succ`); induction
downward; geometric series `∑ ρ^{k/2} ≤ 1/(1 - √ρ)` (`geom_sum_le`-type, `Real.sqrt_lt_one`).
`chirp_degree_window`: `degree_window` with `frame_of_oneSlot` (`chirp_oneSlot`, `chirp_normSq`) for `j < 8`
and `chirp_frame` for `8 ≤ j < j₀`; `H = h²`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `eθ` of a finite sum is the sum of the `eθ`s. -/
private lemma dw_eθ_sum {κ : Type*} (s : Finset κ) (g : κ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, g j θ) = ∑ j ∈ s, eθ (g j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- `eθ` is monotone. -/
private lemma dw_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` is additive on three summands. -/
private lemma dw_eθ_add3 (f g k : Θ → ℝ) :
    eθ (fun θ => f θ + g θ + k θ) = eθ f + eθ g + eθ k := by
  unfold eθ
  simp only [Finset.sum_add_distrib, add_div]

/-- A pointwise bound by a nonnegative constant passes to `eθ`. -/
private lemma dw_eθ_le_const {φ : Θ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ θ, φ θ ≤ c) : eθ φ ≤ c := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0, hc]
  · have hn : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.2 hpos
    rw [div_le_iff₀ hn]
    calc ∑ θ, φ θ ≤ ∑ _θ : Θ, c := Finset.sum_le_sum fun θ _ => h θ
      _ = c * (Fintype.card Θ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Union bound for a sum of nonnegative terms over two finsets. -/
private lemma dw_sum_union_le (s t : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ s ∪ t, g j ≤ ∑ j ∈ s, g j + ∑ j ∈ t, g j := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have h2 : 0 ≤ ∑ j ∈ s ∩ t, g j := Finset.sum_nonneg fun j _ => hg j
  linarith

/-- `eθ` commutes with scalar multiplication. -/
private lemma dw_eθ_const_mul (a : ℝ) (f : Θ → ℝ) : eθ (fun θ => a * f θ) = a * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Splitting off the first letter of a word of length `k + 1`. -/
private lemma dw_split_first (μ : Θ → ι → ℝ) (k : ℕ) (c : (Fin (k + 1) → ι) → ℝ) (θ : Θ) :
    ∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)
      = ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) * ∑ i, μ θ i * c (Fin.cons i w') := by
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- `∑_{w'} ∏ₜ μ_{w' t}² = (∑ᵢ μᵢ²)^k`. -/
private lemma dw_sum_prod_sq (μ : Θ → ι → ℝ) (k : ℕ) (θ : Θ) :
    ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) ^ 2 = (∑ i, μ θ i ^ 2) ^ k := by
  classical
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) i => μ θ i ^ 2), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Frame bound at word length `j ≥ 1` from the one-slot bound, for `0 ≤ H` (the same argument as
`LowOrder.frame_of_oneSlot_of_nonneg`, inlined because the compiled `LowOrder` is older than its source). -/
private lemma dw_frame_of_oneSlot (μ : Θ → ι → ℝ) {A H : ℝ} (hA : OneSlot μ A)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (j : ℕ) (hj : 1 ≤ j) :
    FrameBound μ j (A * H ^ (j - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro c
  simp only [Nat.add_sub_cancel]
  set u : (Fin k → ι) → Θ → ℝ := fun w' θ => ∑ i, μ θ i * c (Fin.cons i w') with hu
  have hpt : ∀ θ, (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2
      ≤ H ^ k * ∑ w', u w' θ ^ 2 := by
    intro θ
    rw [dw_split_first]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [dw_sum_prod_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) (hH θ) k)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc eθ (fun θ => (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2)
      ≤ eθ (fun θ => H ^ k * ∑ w', u w' θ ^ 2) := dw_eθ_mono hpt
    _ = H ^ k * ∑ w', eθ (fun θ => u w' θ ^ 2) := by
        rw [dw_eθ_const_mul, dw_eθ_sum Finset.univ (fun w' θ => u w' θ ^ 2)]
    _ ≤ H ^ k * ∑ w' : Fin k → ι, A * ∑ i, c (Fin.cons i w') ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' _ => hA _) (pow_nonneg hH0 k)
    _ = A * H ^ k * ∑ w, c w ^ 2 := by
        rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
          ← Finset.mul_sum]
        simp only [Fin.consEquiv_apply]
        ring

/-- One downward step of the factorial weights: `a_{j-1} ≤ (N/h²) a_j` for `1 ≤ j ≤ N`,
where `a_j = h^(2j)/j!`. -/
private lemma dw_step_decay {h : ℝ} (hh : h ≠ 0) (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    h ^ (2 * (j - 1)) / ((j - 1).factorial : ℝ) ≤ ((N : ℝ) / h ^ 2) * (h ^ (2 * j) / (j.factorial : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hNk : (k : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hpos : 0 ≤ h ^ (2 * k) / (k.factorial : ℝ) :=
    div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  have h1 : 1 ≤ (N : ℝ) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have key : (N : ℝ) / h ^ 2 * (h ^ (2 * (k + 1)) / (((k : ℝ) + 1) * (k.factorial : ℝ)))
      = (N : ℝ) / ((k : ℝ) + 1) * (h ^ (2 * k) / (k.factorial : ℝ)) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    field_simp
  calc h ^ (2 * k) / (k.factorial : ℝ) = 1 * (h ^ (2 * k) / (k.factorial : ℝ)) := (one_mul _).symm
    _ ≤ (N : ℝ) / ((k : ℝ) + 1) * (h ^ (2 * k) / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = _ := key.symm

/-- Split of the factorial-weighted square roots of the chirp frame constants at the threshold `8`. -/
private noncomputable def dwK (m : ℕ) (h C : ℝ) (j : ℕ) : ℝ :=
  if j < 8 then 260 * h ^ (2 * j) / (m : ℝ) else 729 * C * h ^ (2 * j) / (m : ℝ) ^ 6

/-- The chirp frame sum splits at `8` into the two closed forms of the statement. -/
private lemma dw_sum_split (m : ℕ) (h C : ℝ) (j0 : ℕ) :
    ∑ j ∈ Ico 1 j0, Real.sqrt (dwK m h C j / (j.factorial : ℝ))
      = ∑ j ∈ Ico 1 (min 8 j0), Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
        + ∑ j ∈ Ico 8 j0, Real.sqrt (729 * C * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))) := by
  rcases le_total j0 8 with h1 | h1
  · rw [min_eq_right h1, Finset.Ico_eq_empty_of_le h1, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < 8 := by have := (Finset.mem_Ico.1 hj).2; omega
    simp only [dwK, hlt, ↓reduceIte, div_div]
  · rw [min_eq_left h1, ← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 8) h1]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < 8 := by have := (Finset.mem_Ico.1 hj).2; omega
      simp only [dwK, hlt, ↓reduceIte, div_div]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hge : ¬ j < 8 := by have := (Finset.mem_Ico.1 hj).1; omega
      simp only [dwK, hge, ↓reduceIte, div_div]

/-- Lemma 1.5 (degree window), generic form. -/
theorem degree_window (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {H : ℝ} (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H)
    (Kf : ℕ → ℝ) (j0 j1 : ℕ) (hK : ∀ j, 1 ≤ j → j < j0 → FrameBound μ j (Kf j)) :
    gap μ f ≤
      Real.sqrt (nullVar f) *
          (∑ j ∈ Ico 1 j0, Real.sqrt (Kf j / (j.factorial : ℝ)) +
            ∑ j ∈ Ioc j1 (Fintype.card ι), Real.sqrt (H ^ j / (j.factorial : ℝ))) +
        ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart f j (μ θ)|) := by
  have hsplit : ∀ θ, ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ) ≤
      ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)| + ∑ j ∈ Icc j0 j1, |degPart f j (μ θ)|
        + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| := by
    intro θ
    have hcov : Icc 1 (Fintype.card ι) ⊆ (Ico 1 j0 ∪ Icc j0 j1) ∪ Ioc j1 (Fintype.card ι) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
      omega
    have hnn : ∀ j, 0 ≤ |degPart f j (μ θ)| := fun j => abs_nonneg _
    calc ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ)
        ≤ ∑ j ∈ Icc 1 (Fintype.card ι), |degPart f j (μ θ)| :=
          Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ j ∈ (Ico 1 j0 ∪ Icc j0 j1) ∪ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun j _ _ => hnn j
      _ ≤ ∑ j ∈ Ico 1 j0 ∪ Icc j0 j1, |degPart f j (μ θ)| + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| :=
          dw_sum_union_le _ _ _ hnn
      _ ≤ ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)| + ∑ j ∈ Icc j0 j1, |degPart f j (μ θ)|
            + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| := by
          have := dw_sum_union_le (Ico 1 j0) (Icc j0 j1) (fun j => |degPart f j (μ θ)|) hnn
          linarith
  have hgap : gap μ f = eθ (fun θ => ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ)) := by
    unfold gap
    congr 1
    funext θ
    exact shift_eq_sum_degPart μ f θ
  have hlow : ∑ j ∈ Ico 1 j0, eθ (fun θ => |degPart f j (μ θ)|)
      ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ico 1 j0, Real.sqrt (Kf j / (j.factorial : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_Ico.1 hj
    have h1 := degPart_frame μ f (hK j hj'.1 hj'.2)
    have h2 : Real.sqrt (degNormSq f j) ≤ Real.sqrt (nullVar f) :=
      Real.sqrt_le_sqrt (degNormSq_le_nullVar f hj'.1)
    calc eθ (fun θ => |degPart f j (μ θ)|)
        ≤ Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) := h1
      _ ≤ Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (nullVar f) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (nullVar f) * Real.sqrt (Kf j / (j.factorial : ℝ)) := mul_comm _ _
  have hhigh : eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|)
      ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ioc j1 (Fintype.card ι), Real.sqrt (H ^ j / (j.factorial : ℝ)) := by
    have hc : 0 ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ioc j1 (Fintype.card ι), Real.sqrt (H ^ j / (j.factorial : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
    refine dw_eθ_le_const hc fun θ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
    have h2 : Real.sqrt (degNormSq f j) ≤ Real.sqrt (nullVar f) :=
      Real.sqrt_le_sqrt (degNormSq_le_nullVar f hj1)
    have h3 : Real.sqrt ((∑ i, μ θ i ^ 2) ^ j / (j.factorial : ℝ))
        ≤ Real.sqrt (H ^ j / (j.factorial : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) (hH θ) j)
        (Nat.cast_nonneg _))
    calc |degPart f j (μ θ)|
        ≤ Real.sqrt (degNormSq f j) * Real.sqrt ((∑ i, μ θ i ^ 2) ^ j / (j.factorial : ℝ)) :=
          degPart_abs_le f j (μ θ)
      _ ≤ Real.sqrt (nullVar f) * Real.sqrt (H ^ j / (j.factorial : ℝ)) :=
          mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hgap]
  calc eθ (fun θ => ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ))
      ≤ eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)| + ∑ j ∈ Icc j0 j1, |degPart f j (μ θ)|
          + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) := dw_eθ_mono hsplit
    _ = eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|) + eθ (fun θ => ∑ j ∈ Icc j0 j1, |degPart f j (μ θ)|)
          + eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) :=
        dw_eθ_add3 (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|)
          (fun θ => ∑ j ∈ Icc j0 j1, |degPart f j (μ θ)|)
          (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|)
    _ = ∑ j ∈ Ico 1 j0, eθ (fun θ => |degPart f j (μ θ)|)
          + ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart f j (μ θ)|)
          + eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) := by
        rw [dw_eθ_sum (Ico 1 j0) (fun j θ => |degPart f j (μ θ)|),
          dw_eθ_sum (Icc j0 j1) (fun j θ => |degPart f j (μ θ)|)]
    _ ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ico 1 j0, Real.sqrt (Kf j / (j.factorial : ℝ))
          + ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart f j (μ θ)|)
          + Real.sqrt (nullVar f) * ∑ j ∈ Ioc j1 (Fintype.card ι), Real.sqrt (H ^ j / (j.factorial : ℝ)) := by
        linarith [hlow, hhigh]
    _ = Real.sqrt (nullVar f) *
          (∑ j ∈ Ico 1 j0, Real.sqrt (Kf j / (j.factorial : ℝ)) +
            ∑ j ∈ Ioc j1 (Fintype.card ι), Real.sqrt (H ^ j / (j.factorial : ℝ))) +
        ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart f j (μ θ)|) := by ring

theorem lambda_tail_geom {h : ℝ} (hh : 1 ≤ h) (j0 : ℕ) (h9 : 9 ≤ j0) (hρ : ((j0 : ℝ) - 1) < h ^ 2) :
    ∑ j ∈ Ico 8 j0, Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤
      Real.sqrt (h ^ (2 * (j0 - 1)) / ((j0 - 1).factorial : ℝ)) /
        (1 - Real.sqrt (((j0 : ℝ) - 1) / h ^ 2)) := by
  obtain ⟨N, rfl⟩ : ∃ N, j0 = N + 1 := ⟨j0 - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcast : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
  rw [hcast] at hρ ⊢
  have hh0 : h ≠ 0 := by positivity
  have hh2 : 0 < h ^ 2 := by positivity
  have hρ0 : 0 ≤ (N : ℝ) / h ^ 2 := by positivity
  have hρ1 : (N : ℝ) / h ^ 2 < 1 := by rw [div_lt_one hh2]; exact hρ
  have hr0 : 0 ≤ Real.sqrt ((N : ℝ) / h ^ 2) := Real.sqrt_nonneg _
  have hr1 : Real.sqrt ((N : ℝ) / h ^ 2) < 1 := by
    have := Real.sqrt_lt_sqrt hρ0 hρ1
    simpa using this
  -- the `k`-th term below the top is at most `r^k` times the top term
  have hA : ∀ k : ℕ, k < N → Real.sqrt (h ^ (2 * (N - k)) / ((N - k).factorial : ℝ))
      ≤ Real.sqrt ((N : ℝ) / h ^ 2) ^ k * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hj1 : 1 ≤ N - k := by omega
      have hjN : N - k ≤ N := by omega
      have e : N - (k + 1) = (N - k) - 1 := by omega
      have hstep := dw_step_decay hh0 N (N - k) hj1 hjN
      rw [e]
      calc Real.sqrt (h ^ (2 * ((N - k) - 1)) / (((N - k) - 1).factorial : ℝ))
          ≤ Real.sqrt ((N : ℝ) / h ^ 2 * (h ^ (2 * (N - k)) / ((N - k).factorial : ℝ))) :=
            Real.sqrt_le_sqrt hstep
        _ = Real.sqrt ((N : ℝ) / h ^ 2) * Real.sqrt (h ^ (2 * (N - k)) / ((N - k).factorial : ℝ)) :=
            Real.sqrt_mul hρ0 _
        _ ≤ Real.sqrt ((N : ℝ) / h ^ 2) * (Real.sqrt ((N : ℝ) / h ^ 2) ^ k
              * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hr0
        _ = Real.sqrt ((N : ℝ) / h ^ 2) ^ (k + 1) * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) := by
            ring
  -- reindex the sum from the top term downwards
  have hsum : ∑ j ∈ Ico 8 (N + 1), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ))
      = ∑ i ∈ range (N + 1 - 8), Real.sqrt (h ^ (2 * (N - i)) / ((N - i).factorial : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e : 8 + (N + 1 - 8 - 1 - i) = N - i := by omega
    simp only [e]
  rw [hsum]
  have hterm : ∀ i ∈ range (N + 1 - 8), Real.sqrt (h ^ (2 * (N - i)) / ((N - i).factorial : ℝ))
      ≤ Real.sqrt ((N : ℝ) / h ^ 2) ^ i * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    exact hA i (by omega)
  have hG : ∑ i ∈ range (N + 1 - 8), Real.sqrt ((N : ℝ) / h ^ 2) ^ i ≤ 1 / (1 - Real.sqrt ((N : ℝ) / h ^ 2)) := by
    have key := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1 - 8) hr0 hr1
    rw [Finset.range_eq_Ico]
    rw [pow_zero] at key
    exact key
  calc ∑ i ∈ range (N + 1 - 8), Real.sqrt (h ^ (2 * (N - i)) / ((N - i).factorial : ℝ))
      ≤ ∑ i ∈ range (N + 1 - 8), Real.sqrt ((N : ℝ) / h ^ 2) ^ i
          * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ range (N + 1 - 8), Real.sqrt ((N : ℝ) / h ^ 2) ^ i)
          * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (1 - Real.sqrt ((N : ℝ) / h ^ 2))) * Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
    _ = Real.sqrt (h ^ (2 * N) / (N.factorial : ℝ)) / (1 - Real.sqrt ((N : ℝ) / h ^ 2)) := by ring

theorem chirp_degree_window {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (f : (CIdx m → Bool) → ℝ) (j0 j1 : ℕ) :
    gap (chirpMean m h) f ≤
      Real.sqrt (nullVar f) *
          (∑ j ∈ Ico 1 (min 8 j0), Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
            ∑ j ∈ Ico 8 j0, Real.sqrt (729 * C * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))) +
            ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ))) +
        ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart f j (chirpMean m h θ)|) := by
  have hK : ∀ j, 1 ≤ j → j < j0 → FrameBound (chirpMean m h) j (dwK m h C j) := by
    intro j hj1 _
    unfold dwK
    split_ifs with hj8
    · have hA := dw_frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
        (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj1
      have e : 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1) = 260 * h ^ (2 * j) / (m : ℝ) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ← pow_mul]
        ring
      rw [e] at hA
      exact hA
    · exact chirp_frame hC m hm h j (by omega)
  have hd := degree_window (chirpMean m h) f (H := h ^ 2) (fun θ => (chirp_normSq m hm h θ).le)
    (dwK m h C) j0 j1 hK
  rw [dw_sum_split] at hd
  have hI : ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), Real.sqrt ((h ^ 2) ^ j / (j.factorial : ℝ))
      = ∑ j ∈ Ioc j1 (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) :=
    Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  rw [hI] at hd
  exact hd

end GwExponent.Algebra

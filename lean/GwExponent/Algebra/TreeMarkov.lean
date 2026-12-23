-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeHS
import GwExponent.Algebra.TreeProj
import GwExponent.Algebra.SpineMarkov

/-!
# One Markov set per leaf size and per case-1 class (package `TreeMarkov`, TREE Lemma 2.1 (i), Thm B)

* `markov_leaf`: `|{θ : betaSq ψ μ_θ > τ h^{2k}}| ≤ |Θ| s C0 / τ` (frame bound at length `k`, `‖ψ_a‖ ≤ 1`).
* `markov_node`: `|{θ : w1 · splitHS1 k f μ_θ (D1 k f) ψ > τ h^{2f}}| ≤ |Θ| s N_s² C0 / τ` for a case-1 class of a split
  system (frame bound at length `f ≥ 8`; the charge is `w1 ∑_a ‖D1 ψ_a‖² ≤ N_s² s` by (S): linear in `s`).
Both sets depend only on the size data `(k)` resp. `(k, f)` and the node space (TREE Lemma 2.1 (iii)).

Proof plan. `markov_card` (SpineMarkov) with `X θ = betaSq` resp. `w1 · splitHS1` (nonnegative), threshold
`τ h^{2k} > 0`; `betaSq_frame`; for the node `dif_pos (f ≤ k)`, `hs_frame` (frame `C0 h^{2f}`), `hs_budget` with the
norm part of `hS` applied to `ψ_a ∈ span G k`; then `div` algebra (`h^{2f}` cancels, `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Expectation of a constant multiple: `E_θ (c φ) = c E_θ φ`. -/
private lemma eθ_const_mul_tm (c : ℝ) (φ : Θ → ℝ) : eθ (fun θ => c * φ θ) = c * eθ φ := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Expectation is monotone in the integrand. -/
private lemma eθ_mono_tm {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The case-1 split charge at `(k, f)` is the `splitHS` at the size identity `f + (k - f) = k`
(when `f ≤ k`). -/
private lemma splitHS1_eq_tm {s k f : ℕ} (hfk : f ≤ k) (y : ι → ℝ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) (ψ : Fin s → (Fin k → ι) → ℝ) :
    splitHS1 k f y D ψ = splitHS (Nat.add_sub_of_le hfk) y D ψ := by
  unfold splitHS1
  rw [dif_pos hfk]

/-- Markov's inequality for the leaf charge `betaSq`, with the frame bound at length `k`
(TREE Lemma 2.1 (i), leaf case). -/
theorem markov_leaf (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C0) (hτ : 0 < τ) {k s : ℕ}
    (hF : FrameBound μ k (C0 * h ^ (2 * k))) {ψ : Fin s → (Fin k → ι) → ℝ} (hψ : IsONZ ψ) :
    ((univ.filter (fun θ => τ * h ^ (2 * k) < betaSq ψ (μ θ))).card : ℝ) ≤
      Fintype.card Θ * (s * C0 / τ) := by
  have hp : 0 < h ^ (2 * k) := pow_pos hh _
  have hpos : 0 < τ * h ^ (2 * k) := mul_pos hτ hp
  have hX : ∀ θ, 0 ≤ betaSq ψ (μ θ) := fun θ => betaSq_nonneg ψ (μ θ)
  have hmk := markov_card (fun θ => betaSq ψ (μ θ)) hX hpos
  have hE : eθ (fun θ => betaSq ψ (μ θ)) ≤ (C0 * h ^ (2 * k)) * s :=
    betaSq_frame μ (mul_nonneg hC0 hp.le) hF hψ
  have hbound : (Fintype.card Θ : ℝ) * eθ (fun θ => betaSq ψ (μ θ)) / (τ * h ^ (2 * k)) ≤
      Fintype.card Θ * (s * C0 / τ) := by
    calc (Fintype.card Θ : ℝ) * eθ (fun θ => betaSq ψ (μ θ)) / (τ * h ^ (2 * k))
        ≤ (Fintype.card Θ : ℝ) * ((C0 * h ^ (2 * k)) * s) / (τ * h ^ (2 * k)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)) hpos.le
      _ = Fintype.card Θ * (s * C0 / τ) := by
          field_simp
  exact hmk.trans hbound

/-- Markov's inequality for the case-1 charge `w1 · splitHS1` at class `(k, f)`, with the frame bound
at length `f` and the budget `(S)` (TREE Lemma 2.1 (i), node case). -/
theorem markov_node (μ : Θ → ι → ℝ) {h C0 τ Ns : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C0) (hτ : 0 < τ)
    {s b jhi k f : ℕ} {G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) (hk : kLeaf b ≤ k) (hkj : k ≤ jhi) (hf : f ∈ Icc b (b + 6))
    (hF : FrameBound μ f (C0 * h ^ (2 * f))) {ψ : Fin s → (Fin k → ι) → ℝ} (hψ : IsONZ ψ)
    (hψG : ∀ a, InSpanG (G k) (ψ a)) :
    ((univ.filter (fun θ => τ * h ^ (2 * f) < (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ)).card : ℝ) ≤
      Fintype.card Θ * (s * Ns ^ 2 * C0 / τ) := by
  -- size bookkeeping: `b ≤ f ≤ b + 6 ≤ 2b + 16 ≤ k`, so the case-1 class is nonempty
  obtain ⟨hf1, hf2⟩ := Finset.mem_Icc.mp hf
  have hfk : f ≤ k := by
    have hkl : kLeaf b = 2 * b + 16 := rfl
    omega
  have hp : 0 < h ^ (2 * f) := pow_pos hh _
  have hpos : 0 < τ * h ^ (2 * f) := mul_pos hτ hp
  -- the charge `w1 · splitHS1` is nonnegative
  have hX : ∀ θ, 0 ≤ (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ := fun θ =>
    mul_nonneg (Nat.cast_nonneg _) (by
      rw [splitHS1_eq_tm hfk]
      exact splitHS_nonneg _ _ _ _)
  have hmk := markov_card (fun θ => (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ) hX hpos
  -- frame bound on the expectation of the split charge (`hs_frame`)
  have hframe : eθ (fun θ => (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ) ≤
      (C0 * h ^ (2 * f)) * (w1 k f : ℝ) * ∑ a, tNormSq (D1 k f (ψ a)) := by
    rw [eθ_const_mul_tm]
    have hsplit : eθ (fun θ => splitHS1 k f (μ θ) (D1 k f) ψ) =
        eθ (fun θ => splitHS (Nat.add_sub_of_le hfk) (μ θ) (D1 k f) ψ) := by
      unfold eθ
      simp only [splitHS1_eq_tm hfk]
    have hsf := hs_frame μ (Nat.add_sub_of_le hfk) hF (D1 k f) ψ
    have hw : (0 : ℝ) ≤ w1 k f := Nat.cast_nonneg _
    rw [hsplit]
    calc (w1 k f : ℝ) * eθ (fun θ => splitHS (Nat.add_sub_of_le hfk) (μ θ) (D1 k f) ψ)
        ≤ (w1 k f : ℝ) * ((C0 * h ^ (2 * f)) * ∑ a, tNormSq (D1 k f (ψ a))) :=
          mul_le_mul_of_nonneg_left hsf hw
      _ = (C0 * h ^ (2 * f)) * (w1 k f : ℝ) * ∑ a, tNormSq (D1 k f (ψ a)) := by ring
  -- the budget `(S)` on the span: `w1 · ‖D1 ψ_a‖² ≤ Ns² ‖ψ_a‖²`, then `hs_budget`
  have hbud : (w1 k f : ℝ) * ∑ a, tNormSq (D1 k f (ψ a)) ≤ Ns ^ 2 * s := by
    refine hs_budget hψ (D1 k f) (fun a => ?_)
    exact ((hS k hk hkj (ψ a) (hψG a)).2.1 f hf).2
  have hE : eθ (fun θ => (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ) ≤
      (C0 * h ^ (2 * f)) * (Ns ^ 2 * s) := by
    refine hframe.trans ?_
    calc (C0 * h ^ (2 * f)) * (w1 k f : ℝ) * ∑ a, tNormSq (D1 k f (ψ a))
        = (C0 * h ^ (2 * f)) * ((w1 k f : ℝ) * ∑ a, tNormSq (D1 k f (ψ a))) := by ring
      _ ≤ (C0 * h ^ (2 * f)) * (Ns ^ 2 * s) :=
          mul_le_mul_of_nonneg_left hbud (mul_nonneg hC0 hp.le)
  have hbound : (Fintype.card Θ : ℝ) *
      eθ (fun θ => (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ) / (τ * h ^ (2 * f)) ≤
      Fintype.card Θ * (s * Ns ^ 2 * C0 / τ) := by
    calc (Fintype.card Θ : ℝ) *
          eθ (fun θ => (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) ψ) / (τ * h ^ (2 * f))
        ≤ (Fintype.card Θ : ℝ) * ((C0 * h ^ (2 * f)) * (Ns ^ 2 * s)) / (τ * h ^ (2 * f)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)) hpos.le
      _ = Fintype.card Θ * (s * Ns ^ 2 * C0 / τ) := by
          field_simp
  exact hmk.trans hbound

end GwExponent.Algebra

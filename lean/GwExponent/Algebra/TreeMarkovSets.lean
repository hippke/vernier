-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeMarkov

/-!
# The exceptional label set of Thm B (package `TreeMarkovSets`)

`E` = union of the leaf sets (`8 ≤ k < k_L`) and the case-1 class sets (`k_L ≤ k ≤ jhi`, `f ∈ [b, b+6]`):
at most `(k_L - 8) + 7 (jhi - k_L + 1) ≤ 7 jhi + k_L` sets, each of mass `≤ s N_s² C0 / τ`. Only `O(jhi)` sets: no
shape or type count (TREE Verdict 4).

Proof plan. `E := (Ico 8 (kLeaf b)).biUnion leafSet ∪ ((Icc (kLeaf b) jhi) ×ˢ (Icc b (b+6))).biUnion nodeSet`;
`Finset.card_union_le`, `card_biUnion_le_real` (SpineMarkov), `markov_leaf` (`N_s ≥ 1` so `s C0/τ ≤ s N_s² C0/τ`),
`markov_node` (frame at `f ≥ b ≥ 8`); card of the index sets `≤ kLeaf b` and `≤ 7 jhi` (`Nat.card_Icc`,
`Finset.card_product`); membership: `θ ∉ E` gives `¬ (τ … < X θ)`, i.e. `X θ ≤ τ …` (`not_lt`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The leaf exceptional set at size `k`: the `θ` whose leaf charge `betaSq` exceeds `τ h^{2k}`. -/
private noncomputable def tmLeafS {s : ℕ} (μ : Θ → ι → ℝ) (h τ : ℝ)
    (ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (k : ℕ) : Finset Θ :=
  univ.filter fun θ => τ * h ^ (2 * k) < betaSq (ψ k) (μ θ)

/-- The case-1 exceptional set at the class `p = (k, f)`: the `θ` whose charge `w1 · splitHS1`
exceeds `τ h^{2f}`. -/
private noncomputable def tmNodeS {s : ℕ} (μ : Θ → ι → ℝ) (h τ : ℝ)
    (D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)))
    (ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (p : ℕ × ℕ) : Finset Θ :=
  univ.filter fun θ =>
    τ * h ^ (2 * p.2) < (w1 p.1 p.2 : ℝ) * splitHS1 p.1 p.2 (μ θ) (D1 p.1 p.2) (ψ p.1)

theorem tree_markov_sets (μ : Θ → ι → ℝ) {h C0 τ Ns : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C0) (hτ : 0 < τ)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) {s b jhi : ℕ} (hb : 8 ≤ b) (hNs : 1 ≤ Ns)
    {G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) (ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (hψ : ∀ k, IsONZ (ψ k))
    (hψG : ∀ k a, InSpanG (G k) (ψ k a)) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ((7 * jhi + kLeaf b) * s * Ns ^ 2 * C0 / τ) ∧
      ∀ θ ∉ E, (∀ k, 8 ≤ k → k < kLeaf b → betaSq (ψ k) (μ θ) ≤ τ * h ^ (2 * k)) ∧
        (∀ k, kLeaf b ≤ k → k ≤ jhi → ∀ f ∈ Icc b (b + 6),
          (w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) (ψ k) ≤ τ * h ^ (2 * f)) := by
  -- the uniform per-class bound `B` (`Ns ≥ 1` absorbs the leaf constant `s C0 / τ`)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (Fintype.card Θ : ℝ) * (s * Ns ^ 2 * C0 / τ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hC0) hτ.le)
  have hkl : 1 ≤ kLeaf b := by unfold kLeaf; omega
  -- every leaf class has charge set of size at most `B`
  have hleafB : ∀ k ∈ Ico 8 (kLeaf b), ((tmLeafS μ h τ ψ k).card : ℝ) ≤ B := by
    intro k hk
    have hk8 : 8 ≤ k := (Finset.mem_Ico.mp hk).1
    have hmk := markov_leaf μ hh hC0 hτ (hF k hk8) (hψ k)
    refine le_trans hmk ?_
    rw [hBdef]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_right ?_ hτ.le
    have hsC : (0 : ℝ) ≤ s * C0 := mul_nonneg (Nat.cast_nonneg _) hC0
    have hs1 : (s : ℝ) * C0 * 1 ≤ s * C0 * Ns ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hsC
    nlinarith
  -- every case-1 class has charge set of size at most `B` (`markov_node`)
  have hnodeB : ∀ p ∈ Icc (kLeaf b) jhi ×ˢ Icc b (b + 6), ((tmNodeS μ h τ D1 ψ p).card : ℝ) ≤ B := by
    rintro ⟨k, f⟩ hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨hk1, hk2⟩, hf1, hf2⟩ := hp
    have hf : f ∈ Icc b (b + 6) := Finset.mem_Icc.mpr ⟨hf1, hf2⟩
    have hmk := markov_node μ hh hC0 hτ hS hk1 hk2 hf (hF f (by omega)) (hψ k) (fun a => hψG k a)
    rw [hBdef]
    exact hmk
  -- the index sets: `#Ico 8 k_L ≤ k_L` and `#(Icc k_L jhi ×ˢ Icc b (b+6)) ≤ 7 jhi`
  have hIco : (Ico 8 (kLeaf b)).card ≤ kLeaf b := by
    rw [Nat.card_Ico]; omega
  have hIdx : (Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)).card ≤ jhi * 7 := by
    have e1 : (Icc (kLeaf b) jhi).card ≤ jhi := by rw [Nat.card_Icc]; omega
    have e2 : (Icc b (b + 6)).card = 7 := by rw [Nat.card_Icc]; omega
    rw [Finset.card_product, e2]
    exact Nat.mul_le_mul e1 (le_refl 7)
  refine ⟨(Ico 8 (kLeaf b)).biUnion (tmLeafS μ h τ ψ) ∪
      (Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)).biUnion (tmNodeS μ h τ D1 ψ), ?_, ?_⟩
  · -- cardinality: union bound over the two index families
    have hU : (((Ico 8 (kLeaf b)).biUnion (tmLeafS μ h τ ψ) ∪
        (Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)).biUnion (tmNodeS μ h τ D1 ψ)).card : ℝ) ≤
        (((Ico 8 (kLeaf b)).biUnion (tmLeafS μ h τ ψ)).card : ℝ) +
          (((Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)).biUnion (tmNodeS μ h τ D1 ψ)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hA := card_biUnion_le_real (Ico 8 (kLeaf b)) (tmLeafS μ h τ ψ) (fun _ => B) hleafB
    have hC := card_biUnion_le_real (Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)) (tmNodeS μ h τ D1 ψ)
      (fun _ => B) hnodeB
    rw [Finset.sum_const, nsmul_eq_mul] at hA hC
    have hIco' : ((Ico 8 (kLeaf b)).card : ℝ) ≤ (kLeaf b : ℝ) := by exact_mod_cast hIco
    have hIdx' : ((Icc (kLeaf b) jhi ×ˢ Icc b (b + 6)).card : ℝ) ≤ ((jhi * 7 : ℕ) : ℝ) := by
      exact_mod_cast hIdx
    have hA' := hA.trans (mul_le_mul_of_nonneg_right hIco' hB0)
    have hC' := hC.trans (mul_le_mul_of_nonneg_right hIdx' hB0)
    calc _ ≤ _ := hU
      _ ≤ (kLeaf b : ℝ) * B + ((jhi * 7 : ℕ) : ℝ) * B := add_le_add hA' hC'
      _ = (Fintype.card Θ : ℝ) * ((7 * jhi + kLeaf b) * s * Ns ^ 2 * C0 / τ) := by
          rw [hBdef]; push_cast; ring
  · -- membership: `θ ∉ E` gives both charge bounds by `not_lt`
    intro θ hθ
    constructor
    · intro k hk8 hkL
      rcases le_or_gt (betaSq (ψ k) (μ θ)) (τ * h ^ (2 * k)) with hle | hgt
      · exact hle
      · exact absurd (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Ico.mpr ⟨hk8, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hgt⟩⟩)) hθ
    · intro k hk1 hk2 f hf
      rcases le_or_gt ((w1 k f : ℝ) * splitHS1 k f (μ θ) (D1 k f) (ψ k)) (τ * h ^ (2 * f)) with hle | hgt
      · exact hle
      · exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(k, f), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hf⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hgt⟩⟩)) hθ

end GwExponent.Algebra

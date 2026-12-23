-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeLemma
import GwExponent.Algebra.TreeMarkov
import GwExponent.Algebra.SpineONZ

/-!
# The tree lemma with its exceptional set (package `TreeLemmaLevel`, TREE Lemma 2.1 (i)-(iii))

Generic labels (`∑ μ² ≤ h²`, frame bound `C0 h^{2ℓ}` for `ℓ ≥ 8`), a binary tree shape `t` with nested node spaces of
dimension `≤ s`, `0 < τ ≤ 1`. There is `E` with `|E| ≤ |Θ| · charged(t) · s C0 / τ` such that off `E`, every `x` in the
root space has `|⟨x, μ_θ^{⊗rows}⟩| ≤ ‖x‖ h^{rows} τ^{charged/2}`. `E` is the union of one set per charged node,
`{θ : HS_θ > τ h^{2f}}` (leaves: `{betaSq > τ h^{2k}}`), each depending only on that node's space (part (iii)).

Proof plan. `choose` ONZ bases at every node (`onz_exists`, giving `TBasis V ψ t` by induction on `t`). Induction on
`t` building `E t` as the union of the node's own set (if charged) with the children's sets; masses by
`nodeHS_frame_one/two` / `betaSq_frame` and `markov_card`, summed by `card_union_le`. Off `E`: each charged node has
`min (√HS, h^f) ≤ √τ h^f`, each uncharged node `≤ h^f` (`min_le_right`); multiply up the recursion of `tGain`
(`TShape.rows`, `TShape.charged`, `pow_add`, `mul_le_mul` with nonnegativity) and apply `tree_lemma_pointwise`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `√(τ h^{2f}) = √τ · h^f` for `h ≥ 0`. -/
private lemma tlv_sqrt_tau {h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (f : ℕ) :
    Real.sqrt (τ * h ^ (2 * f)) = Real.sqrt τ * h ^ f := by
  have e : h ^ (2 * f) = (h ^ f) ^ 2 := by ring
  rw [e, Real.sqrt_mul hτ, Real.sqrt_sq (pow_nonneg hh f)]

/-- One factor of the gain: `min (√X) (h^f) ≤ h^f · √τ^[8 ≤ f]` when `X ≤ τ h^{2f}` whenever `8 ≤ f`. -/
private lemma tlv_factor {h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (f : ℕ) {X : ℝ}
    (hX : 8 ≤ f → X ≤ τ * h ^ (2 * f)) :
    min (Real.sqrt X) (h ^ f) ≤ h ^ f * Real.sqrt τ ^ (if 8 ≤ f then 1 else 0) := by
  by_cases hf : 8 ≤ f
  · rw [if_pos hf, pow_one]
    exact (min_le_left _ _).trans ((Real.sqrt_le_sqrt (hX hf)).trans
      (by rw [tlv_sqrt_tau hh hτ f]; exact (mul_comm _ _).le))
  · rw [if_neg hf, pow_zero, mul_one]
    exact min_le_right _ _

/-- The gain of any tree is nonnegative. -/
private lemma tlv_gain_nonneg {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) {h : ℝ}
    (hh : 0 ≤ h) (t : TShape) : 0 ≤ tGain ψ y h t := by
  induction t with
  | leaf tag k => exact le_min (Real.sqrt_nonneg _) (pow_nonneg hh _)
  | one tag f c ih => exact mul_nonneg (le_min (Real.sqrt_nonneg _) (pow_nonneg hh _)) ih
  | two tag f c1 c2 ih1 ih2 =>
    exact mul_nonneg (le_min (Real.sqrt_nonneg _) (pow_nonneg hh _)) (mul_nonneg ih1 ih2)

/-- Good tree at a point `y`: every charged node and every charged leaf lies below its threshold `τ h^{2f}`,
resp. `τ h^{2k}`. Uncharged nodes (`f < 8`, leaves `k < 8`) impose nothing. -/
private def TlvGood {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) (h τ : ℝ) :
    TShape → Prop
  | .leaf tag k => 8 ≤ k → betaSq (ψ (.leaf tag k)) y ≤ τ * h ^ (2 * k)
  | .one tag f c => (8 ≤ f → nodeHS ψ y (.one tag f c) ≤ τ * h ^ (2 * f)) ∧ TlvGood ψ y h τ c
  | .two tag f c1 c2 => (8 ≤ f → nodeHS ψ y (.two tag f c1 c2) ≤ τ * h ^ (2 * f)) ∧
      TlvGood ψ y h τ c1 ∧ TlvGood ψ y h τ c2

/-- On a good tree the gain is at most `h^rows · √τ^charged`. -/
private lemma tlv_gain_le {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 ≤ τ) (t : TShape) :
    TlvGood ψ y h τ t → tGain ψ y h t ≤ h ^ t.rows * Real.sqrt τ ^ t.charged := by
  induction t with
  | leaf tag k =>
    intro hg
    have hf := tlv_factor hh.le hτ k (X := betaSq (ψ (.leaf tag k)) y) hg
    simp only [tGain, TShape.rows, TShape.charged]
    exact hf
  | one tag f c ih =>
    intro hg
    have hf := tlv_factor hh.le hτ f (X := nodeHS ψ y (.one tag f c)) hg.1
    have hc := ih hg.2
    have hn := tlv_gain_nonneg ψ y hh.le c
    simp only [tGain, TShape.rows, TShape.charged]
    calc min (Real.sqrt (nodeHS ψ y (.one tag f c))) (h ^ f) * tGain ψ y h c
        ≤ (h ^ f * Real.sqrt τ ^ (if 8 ≤ f then 1 else 0)) * (h ^ c.rows * Real.sqrt τ ^ c.charged) :=
          mul_le_mul hf hc hn (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg (Real.sqrt_nonneg _) _))
      _ = h ^ (f + c.rows) * Real.sqrt τ ^ ((if 8 ≤ f then 1 else 0) + c.charged) := by ring
  | two tag f c1 c2 ih1 ih2 =>
    intro hg
    have hf := tlv_factor hh.le hτ f (X := nodeHS ψ y (.two tag f c1 c2)) hg.1
    have h1 := ih1 hg.2.1
    have h2 := ih2 hg.2.2
    have n1 := tlv_gain_nonneg ψ y hh.le c1
    have n2 := tlv_gain_nonneg ψ y hh.le c2
    have hb1 : 0 ≤ h ^ c1.rows * Real.sqrt τ ^ c1.charged :=
      mul_nonneg (pow_nonneg hh.le _) (pow_nonneg (Real.sqrt_nonneg _) _)
    have hb0 : 0 ≤ h ^ f * Real.sqrt τ ^ (if 8 ≤ f then 1 else 0) :=
      mul_nonneg (pow_nonneg hh.le _) (pow_nonneg (Real.sqrt_nonneg _) _)
    simp only [tGain, TShape.rows, TShape.charged]
    calc min (Real.sqrt (nodeHS ψ y (.two tag f c1 c2))) (h ^ f) * (tGain ψ y h c1 * tGain ψ y h c2)
        ≤ (h ^ f * Real.sqrt τ ^ (if 8 ≤ f then 1 else 0)) *
            ((h ^ c1.rows * Real.sqrt τ ^ c1.charged) * (h ^ c2.rows * Real.sqrt τ ^ c2.charged)) :=
          mul_le_mul hf (mul_le_mul h1 h2 n2 hb1) (mul_nonneg n1 n2) hb0
      _ = h ^ (f + (c1.rows + c2.rows)) *
            Real.sqrt τ ^ ((if 8 ≤ f then 1 else 0) + (c1.charged + c2.charged)) := by ring

/-- Markov's inequality for one charge with a frame bound at the threshold `τ p`: off an exceptional set of
at most `|Θ| s C0 / τ` points, `X θ ≤ τ p`. -/
private lemma tlv_set_of_frame {X : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) {p C0 τ : ℝ} {s : ℕ} (hτ : 0 < τ)
    (hp : 0 < p) (hC0 : 0 ≤ C0) (hE : eθ X ≤ C0 * p * s) :
    ∃ E : Finset Θ, (∀ θ ∉ E, X θ ≤ τ * p) ∧
      (E.card : ℝ) ≤ Fintype.card Θ * (s * C0 / τ) := by
  have hτ' := hτ.ne'
  have hp' := hp.ne'
  refine ⟨univ.filter (fun θ => τ * p < X θ), fun θ hθ => ?_, ?_⟩
  · exact not_lt.mp (fun hlt => hθ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  · have hmk := markov_card X hX (mul_pos hτ hp)
    have hb : (Fintype.card Θ : ℝ) * eθ X / (τ * p) ≤ Fintype.card Θ * (s * C0 / τ) := by
      calc (Fintype.card Θ : ℝ) * eθ X / (τ * p)
          ≤ (Fintype.card Θ : ℝ) * (C0 * p * s) / (τ * p) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)) (mul_pos hτ hp).le
        _ = Fintype.card Θ * (s * C0 / τ) := by
            field_simp
    exact hmk.trans hb

/-- The exceptional set of one tree: the union of one set per charged node and charged leaf (TREE Lemma 2.1 (i)). -/
private lemma tlv_exists_bad {s : ℕ} (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C0) (hτ : 0 < τ)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (hON : ∀ t, IsONZ (ψ t)) (t : TShape) :
    ∃ E : Finset Θ, (∀ θ ∉ E, TlvGood ψ (μ θ) h τ t) ∧
      (E.card : ℝ) ≤ (t.charged : ℝ) * (Fintype.card Θ * (s * C0 / τ)) := by
  induction t with
  | leaf tag k =>
    by_cases hk : 8 ≤ k
    · obtain ⟨E, hE, hc⟩ := tlv_set_of_frame (X := fun θ => betaSq (ψ (.leaf tag k)) (μ θ))
        (fun θ => betaSq_nonneg _ _) hτ (pow_pos hh (2 * k)) hC0
        (betaSq_frame μ (mul_nonneg hC0 (pow_nonneg hh.le (2 * k))) (hF k hk) (hON (.leaf tag k)))
      refine ⟨E, fun θ hθ => ?_, ?_⟩
      · simp only [TlvGood]
        exact fun _ => hE θ hθ
      · have h1 : ((TShape.leaf tag k).charged : ℝ) = 1 := by simp [TShape.charged, hk]
        rw [h1, one_mul]
        exact hc
    · refine ⟨∅, fun θ _ => ?_, ?_⟩
      · simp only [TlvGood]
        exact fun hk' => absurd hk' hk
      · have h1 : ((TShape.leaf tag k).charged : ℝ) = 0 := by simp [TShape.charged, hk]
        rw [h1, zero_mul]
        simp
  | one tag f c ih =>
    obtain ⟨E₁, hE₁, hc₁⟩ := ih
    by_cases hf : 8 ≤ f
    · obtain ⟨E₂, hE₂, hc₂⟩ := tlv_set_of_frame (X := fun θ => nodeHS ψ (μ θ) (.one tag f c))
        (fun θ => nodeHS_nonneg _ _ _) hτ (pow_pos hh (2 * f)) hC0
        (nodeHS_frame_one μ (mul_nonneg hC0 (pow_nonneg hh.le (2 * f))) ψ tag f c (hF f hf)
          (hON (.one tag f c)))
      refine ⟨E₂ ∪ E₁, fun θ hθ => ?_, ?_⟩
      · simp only [Finset.mem_union, not_or] at hθ
        simp only [TlvGood]
        exact ⟨fun _ => hE₂ θ hθ.1, hE₁ θ hθ.2⟩
      · have hu : ((E₂ ∪ E₁).card : ℝ) ≤ E₂.card + E₁.card := by
          exact_mod_cast Finset.card_union_le E₂ E₁
        have h1 : ((TShape.one tag f c).charged : ℝ) = 1 + c.charged := by
          simp [TShape.charged, hf]
        rw [h1]
        calc ((E₂ ∪ E₁).card : ℝ) ≤ E₂.card + E₁.card := hu
          _ ≤ Fintype.card Θ * (s * C0 / τ) + c.charged * (Fintype.card Θ * (s * C0 / τ)) :=
            add_le_add hc₂ hc₁
          _ = (1 + c.charged) * (Fintype.card Θ * (s * C0 / τ)) := by ring
    · refine ⟨E₁, fun θ hθ => ?_, ?_⟩
      · simp only [TlvGood]
        exact ⟨fun h8 => absurd h8 hf, hE₁ θ hθ⟩
      · have h1 : ((TShape.one tag f c).charged : ℝ) = c.charged := by simp [TShape.charged, hf]
        rw [h1]
        exact hc₁
  | two tag f c1 c2 ih1 ih2 =>
    obtain ⟨E₁, hE₁, hc₁⟩ := ih1
    obtain ⟨E₂, hE₂, hc₂⟩ := ih2
    by_cases hf : 8 ≤ f
    · obtain ⟨E₃, hE₃, hc₃⟩ := tlv_set_of_frame (X := fun θ => nodeHS ψ (μ θ) (.two tag f c1 c2))
        (fun θ => nodeHS_nonneg _ _ _) hτ (pow_pos hh (2 * f)) hC0
        (nodeHS_frame_two μ (mul_nonneg hC0 (pow_nonneg hh.le (2 * f))) ψ tag f c1 c2 (hF f hf)
          (hON (.two tag f c1 c2)))
      refine ⟨E₃ ∪ E₁ ∪ E₂, fun θ hθ => ?_, ?_⟩
      · simp only [Finset.mem_union, not_or] at hθ
        simp only [TlvGood]
        exact ⟨fun _ => hE₃ θ hθ.1.1, hE₁ θ hθ.1.2, hE₂ θ hθ.2⟩
      · have a1 : ((E₃ ∪ E₁).card : ℝ) ≤ E₃.card + E₁.card := by
          exact_mod_cast Finset.card_union_le E₃ E₁
        have a2 : ((E₃ ∪ E₁ ∪ E₂).card : ℝ) ≤ (E₃ ∪ E₁).card + E₂.card := by
          exact_mod_cast Finset.card_union_le (E₃ ∪ E₁) E₂
        have hu : ((E₃ ∪ E₁ ∪ E₂).card : ℝ) ≤ E₃.card + E₁.card + E₂.card := by linarith
        have h1 : ((TShape.two tag f c1 c2).charged : ℝ) = 1 + (c1.charged + c2.charged) := by
          simp [TShape.charged, hf]
        rw [h1]
        calc ((E₃ ∪ E₁ ∪ E₂).card : ℝ) ≤ E₃.card + E₁.card + E₂.card := hu
          _ ≤ Fintype.card Θ * (s * C0 / τ) + c1.charged * (Fintype.card Θ * (s * C0 / τ)) +
                c2.charged * (Fintype.card Θ * (s * C0 / τ)) := add_le_add (add_le_add hc₃ hc₁) hc₂
          _ = (1 + (c1.charged + c2.charged)) * (Fintype.card Θ * (s * C0 / τ)) := by ring
    · refine ⟨E₁ ∪ E₂, fun θ hθ => ?_, ?_⟩
      · simp only [Finset.mem_union, not_or] at hθ
        simp only [TlvGood]
        exact ⟨fun h8 => absurd h8 hf, hE₁ θ hθ.1, hE₂ θ hθ.2⟩
      · have hu : ((E₁ ∪ E₂).card : ℝ) ≤ E₁.card + E₂.card := by
          exact_mod_cast Finset.card_union_le E₁ E₂
        have h1 : ((TShape.two tag f c1 c2).charged : ℝ) = c1.charged + c2.charged := by
          simp [TShape.charged, hf]
        rw [h1]
        calc ((E₁ ∪ E₂).card : ℝ) ≤ E₁.card + E₂.card := hu
          _ ≤ c1.charged * (Fintype.card Θ * (s * C0 / τ)) + c2.charged * (Fintype.card Θ * (s * C0 / τ)) :=
            add_le_add hc₁ hc₂
          _ = (c1.charged + c2.charged) * (Fintype.card Θ * (s * C0 / τ)) := by ring

theorem tree_lemma_level (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {s : ℕ} (V ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (t : TShape) (hN : TNested V t) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (t.charged * s * C0 / τ) ∧
      ∀ θ ∉ E, ∀ x : (Fin t.rows → ι) → ℝ, InSpanG (V t) x →
        |tEval x (μ θ)| ≤ Real.sqrt (tNormSq x) * h ^ t.rows * Real.sqrt τ ^ t.charged := by
  -- ONZ bases at every shape (uniform in the shape, so `TBasis` holds without induction on `hN`)
  have hex : ∀ t : TShape, ∃ ψ : Fin s → (Fin t.rows → ι) → ℝ, IsONZ ψ ∧
      (∀ a, InSpanG (V t) (ψ a)) ∧ (∀ g, InSpanG ψ (V t g)) := by
    intro t
    obtain ⟨ψ', hON, ⟨A, hA⟩, ⟨B, hB⟩⟩ := onz_exists (V t)
    exact ⟨ψ', hON, fun a => ⟨B a, fun w => hB a w⟩, fun g => ⟨A g, fun w => hA g w⟩⟩
  choose ψ hON hSp hSp' using hex
  have hTB : ∀ t, TBasis V ψ t := by
    intro t
    induction t with
    | leaf tag k => simp only [TBasis]; exact ⟨hON _, hSp _, hSp' _⟩
    | one tag f c ih => simp only [TBasis]; exact ⟨⟨hON _, hSp _, hSp' _⟩, ih⟩
    | two tag f c1 c2 ih1 ih2 => simp only [TBasis]; exact ⟨⟨hON _, hSp _, hSp' _⟩, ih1, ih2⟩
  obtain ⟨E, hE, hcard⟩ := tlv_exists_bad μ hh hC0 hτ0 hF ψ hON t
  refine ⟨E, ?_, ?_⟩
  · calc (E.card : ℝ) ≤ (t.charged : ℝ) * (Fintype.card Θ * (s * C0 / τ)) := hcard
      _ = Fintype.card Θ * (t.charged * s * C0 / τ) := by ring
  · intro θ hθ x hx
    have hp := tree_lemma_pointwise V ψ t hN (hTB t) hh.le (hμ θ) hx
    have hg := tlv_gain_le ψ (μ θ) hh hτ0.le t (hE θ hθ)
    calc |tEval x (μ θ)| ≤ Real.sqrt (tNormSq x) * tGain ψ (μ θ) h t := hp
      _ ≤ Real.sqrt (tNormSq x) * (h ^ t.rows * Real.sqrt τ ^ t.charged) :=
          mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
      _ = Real.sqrt (tNormSq x) * h ^ t.rows * Real.sqrt τ ^ t.charged := by ring

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutGraded
import GwExponent.Algebra.CutPairTerm

/-!
# Lemma X, first step: bound by the sum over pairings (package `CutXTerms`)

`E_θ |[ab]_j(μ_θ)| ≤ ∑_v β^v φ(d_a - t - v) φ(d_b - t - v) ∑_{|T| = t} ∑_{V ⊆ Tᶜ, |V| = v}
‖∂_{T∪V} a‖ ‖∂_{T∪V} b‖`, where `μ_{θ,l}² ≤ β`.
Source: CANCEL.md Lemma X, proof (graded form + "(Each term)").

Proof plan.
1. `degPart_mul_graded` at `y = μ θ`; triangle inequality (`Finset.abs_sum_le_sum_abs`); `|(-1)^{|V|}| = 1`;
   `|∏_{l ∈ V} μ_l²| ≤ β^{|V|}` (`Finset.prod_le_pow_card` after `abs_of_nonneg`, `hβ`).
2. Split `V ∈ (univ \ T).powerset` by cardinality: `Finset.powerset_card_disjiUnion` /
   `Finset.sum_powerset_apply_card`-style regrouping into `∑_{v ∈ range (|univ \ T| + 1)} ∑_{V ∈ powersetCard v}`;
   extend the `v`-range to `range (d_a + d_b + 1)`: for `v > d_a + d_b`, `|T ∪ V| = t + v > d_a`, so
   `dNormSq a (T ∪ V) = 0` (no `U ⊇ T ∪ V` with `â(U) ≠ 0`), and for `v > |univ \ T|` `powersetCard` is empty.
3. Swap `eθ` with the finite sums (`eθ` is linear: unfold, `Finset.sum_comm`, `Finset.sum_div`) and apply
   `pair_term_le` with `W = T ∪ V`, `|T ∪ V| = t + v` (`Finset.card_union_of_disjoint`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `eθ` is monotone (uniform average over `Θ`). -/
private lemma lxt_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` commutes with finite sums. -/
private lemma lxt_eθ_sum {κ : Type*} (s : Finset κ) (f : κ → Θ → ℝ) :
    eθ (fun θ => ∑ k ∈ s, f k θ) = ∑ k ∈ s, eθ (f k) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- `eθ` pulls out a constant factor. -/
private lemma lxt_eθ_const_mul (c : ℝ) (f : Θ → ℝ) : eθ (fun θ => c * f θ) = c * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

/-- A homogeneous function of degree `d` has `dNormSq a W = 0` once `|W| > d`. -/
private lemma lxt_dNormSq_zero {a : (ι → Bool) → ℝ} {d : ℕ} (ha : Homog a d) (W : Finset ι)
    (h : d < W.card) : dNormSq a W = 0 := by
  unfold dNormSq
  refine Finset.sum_eq_zero fun U hU => ?_
  have hWU : W ⊆ U := (Finset.mem_filter.mp hU).2
  have hw : walsh a U = 0 := by
    by_contra hne
    have h1 := ha U hne
    have h2 := Finset.card_le_card hWU
    omega
  rw [hw]
  ring

/-- Cardinality of a union of `T` with a subset of its complement. -/
private lemma lxt_card_union {T V : Finset ι} (hV : V ⊆ univ \ T) : (T ∪ V).card = T.card + V.card :=
  Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hV Finset.disjoint_sdiff)

/-- Truncating a sum over the power set to the cardinalities `≤ N`, when the summand vanishes above `N`. -/
private lemma lxt_regroup {κ : Type*} [DecidableEq κ] (s : Finset κ) (G : Finset κ → ℝ) (N : ℕ)
    (hG : ∀ V ∈ s.powerset, N < V.card → G V = 0) :
    ∑ V ∈ s.powerset, G V = ∑ v ∈ range (N + 1), ∑ V ∈ s.powersetCard v, G V := by
  have h1 : ∑ V ∈ s.powerset, G V = ∑ V ∈ s.powerset.filter (fun V => V.card ≤ N), G V := by
    refine (Finset.sum_filter_of_ne fun V hV hne => ?_).symm
    by_contra hc
    exact hne (hG V hV (by omega))
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun V : Finset κ => V.card) (t := range (N + 1))]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v < N + 1 := Finset.mem_range.mp hv
    congr 1
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  · intro V hV
    rw [Finset.mem_filter] at hV
    exact Finset.mem_range.mpr (by omega)

theorem lemmaX_terms (μ : Θ → ι → ℝ) (a b : (ι → Bool) → ℝ) {da db j t : ℕ} (ha : Homog a da)
    (hb : Homog b db) (hj : j + 2 * t = da + db) {β H : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ θ l, μ θ l ^ 2 ≤ β) (hH : ∀ θ, ∑ l, μ θ l ^ 2 ≤ H) (Kf : ℕ → ℝ) (hK0 : ∀ u, 0 ≤ Kf u)
    (hK : ∀ u, 8 ≤ u → FrameBound μ u (Kf u)) :
    eθ (fun θ => |degPart (fun x => a x * b x) j (μ θ)|) ≤
      ∑ v ∈ range (da + db + 1), β ^ v * phiX Kf H (da - (t + v)) * phiX Kf H (db - (t + v)) *
        ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powersetCard v,
          Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V)) := by
  -- Step 1: pointwise bound by the sum over pairings with weights `β^{|V|}`.
  have hpt : ∀ θ, |degPart (fun x => a x * b x) j (μ θ)| ≤
      ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
        β ^ V.card * (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|) := by
    intro θ
    rw [degPart_mul_graded a b ha hb hj (μ θ)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V _ => ?_)
    have hprod : |∏ l ∈ V, μ θ l ^ 2| ≤ β ^ V.card := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun l _ => sq_nonneg _), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun l _ => sq_nonneg _) (fun l _ => hβ θ l)
    have hsign : |(-1 : ℝ) ^ V.card| = 1 := by simp
    calc |(-1 : ℝ) ^ V.card * (∏ l ∈ V, μ θ l ^ 2) * dPart a (T ∪ V) (μ θ) * dPart b (T ∪ V) (μ θ)|
        = |(-1 : ℝ) ^ V.card| * |∏ l ∈ V, μ θ l ^ 2| *
            (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|) := by
          simp only [abs_mul]
          ring
      _ = |∏ l ∈ V, μ θ l ^ 2| * (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|) := by
          rw [hsign, one_mul]
      _ ≤ β ^ V.card * (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
  -- Step 2: take `eθ`, and bound each pairing term by `pair_term_le`.
  calc eθ (fun θ => |degPart (fun x => a x * b x) j (μ θ)|)
      ≤ eθ (fun θ => ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
            β ^ V.card * (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|)) :=
        lxt_eθ_mono hpt
    _ = ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
            eθ (fun θ => β ^ V.card * (|dPart a (T ∪ V) (μ θ)| * |dPart b (T ∪ V) (μ θ)|)) := by
        rw [lxt_eθ_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [lxt_eθ_sum]
    _ ≤ ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
            β ^ V.card * (phiX Kf H (da - (T ∪ V).card) * phiX Kf H (db - (T ∪ V).card) *
              Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V))) := by
        refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun V _ => ?_
        rw [lxt_eθ_const_mul]
        exact mul_le_mul_of_nonneg_left
          (pair_term_le μ a b ha hb (T ∪ V) hH Kf hK0 hK) (pow_nonneg hβ0 _)
    -- Step 3: the terms with `|V| > da + db` vanish, so truncate to `v < da + db + 1`.
    _ = ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ v ∈ range (da + db + 1),
            ∑ V ∈ (univ \ T).powersetCard v,
              β ^ V.card * (phiX Kf H (da - (T ∪ V).card) * phiX Kf H (db - (T ∪ V).card) *
                Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V))) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
        refine lxt_regroup (univ \ T) _ (da + db) fun V hV hc => ?_
        have hz : dNormSq a (T ∪ V) = 0 := by
          refine lxt_dNormSq_zero ha (T ∪ V) ?_
          rw [lxt_card_union (Finset.mem_powerset.mp hV)]
          omega
        simp [hz]
    -- Step 4: exchange the sums and collect the common factor of each `v`.
    _ = ∑ v ∈ range (da + db + 1), ∑ T ∈ (univ : Finset ι).powersetCard t,
            ∑ V ∈ (univ \ T).powersetCard v,
              β ^ V.card * (phiX Kf H (da - (T ∪ V).card) * phiX Kf H (db - (T ∪ V).card) *
                Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V))) := by
        rw [Finset.sum_comm]
    _ = ∑ v ∈ range (da + db + 1), β ^ v * phiX Kf H (da - (t + v)) * phiX Kf H (db - (t + v)) *
          ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powersetCard v,
            Real.sqrt (dNormSq a (T ∪ V)) * Real.sqrt (dNormSq b (T ∪ V)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun V hV => ?_
        have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
        have hVc : V.card = v := (Finset.mem_powersetCard.mp hV).2
        have hVsub : V ⊆ univ \ T := (Finset.mem_powersetCard.mp hV).1
        rw [lxt_card_union hVsub, hTc, hVc]
        ring

end GwExponent.Algebra

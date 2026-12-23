-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.SQDegMarkov
import GwExponent.Algebra.SQDegParts
import GwExponent.Algebra.SQSplitReal
import GwExponent.Algebra.ValChirpBasics
import GwExponent.Algebra.ValWalshOrth

/-!
# Low-degree label mass of one node and of all nodes of a circuit (package `AdtLow`, ADT Thm 3.3 low part)

Source: `ADT.md` proof of Thm 3.3, "Low part" (SQ.md Thm 2 applied to the degree-`< j0` part).

Statements.
* `low_frames`: the Spine-form frame hypothesis gives the frame bounds at the lengths `q_r r ≥ 8` used by SQ Thm 2.
* `lowBad_card`: for **any** cube function `f` (no degree condition), `|lowBad μ τ k f| ≤ |Θ| sqEps K k τ`. (The low part
  is compared with `τ sd(f)`, and `∑_{1 ≤ r ≤ k} ‖f_r‖² ≤ sd(f)²`, so no truncated function is needed.)
* `lowBad_const`: constants have no low-degree bad label.
* `lowAll_card`: the union of `lowBad` over all gates and all inputs of a circuit `gs` has at most
  `(|gs| + |ι|) |Θ| sqEps K k τ` labels.

Proof plan.
* `low_frames`: `hF _ (le_qExp_mul hr)` (`ValChirpBasics`).
* `lowBad_card`: copy `SQLabelMass.label_mass` with `nullVar f` replaced by `∑_{r ∈ Icc 1 k} degNormSq f r ≤ nullVar f`
  (`nullVar_eq_sum_degNormSq`, `Finset.sum_le_sum_of_subset_of_nonneg` with `Icc 1 k ∩ range (|ι|+1)`, or directly
  `degNormSq = 0` for `r > |ι|` since `powersetCard r univ = ∅`), `Real.sqrt_le_sqrt`; then `exists_gt_of_sum_gt`,
  `degPart_count` with `q = qExp r`, `Finset.card_biUnion_le`. The case `k = 0`: empty sum, `lowBad = ∅`.
* `lowBad_const`: `nullVar (const) = 0` (`nullVar`, `expect`, `∑ nullLaw = 1`), `degNormSq ≤ nullVar` gives `0`, so every
  `degPart = 0` (`degPart_eq_zero_of_degNormSq`); `0 < 0` is false.
* `lowAll_card`: `Finset.card_union_le`, `card_biUnion_le`, `lowBad_card` termwise, `Finset.card_range`, `card_univ`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem low_frames (μ : Θ → ι → ℝ) {h C0 : ℝ} (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {r : ℕ} (hr : 1 ≤ r) : FrameBound μ (qExp r * r) (C0 * h ^ (2 * (qExp r * r))) := by
  exact hF _ (le_qExp_mul hr)

/-- A degree-`r` part of order above the number of inputs vanishes: there are no `r`-subsets. -/
private theorem degNormSq_eq_zero_of_card_lt (f : (ι → Bool) → ℝ) {r : ℕ} (h : Fintype.card ι < r) :
    degNormSq f r = 0 := by
  have hE : (univ : Finset ι).powersetCard r = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_univ]
    exact h
  unfold degNormSq
  rw [hE, Finset.sum_empty]

/-- The degree-`1..k` norms sum to at most the null variance (the degree-`> |ι|` terms vanish). -/
private theorem sum_degNormSq_le_nullVar (f : (ι → Bool) → ℝ) (k : ℕ) :
    ∑ r ∈ Icc 1 k, degNormSq f r ≤ nullVar f := by
  rw [nullVar_eq_sum_degNormSq]
  have hsub : ∑ r ∈ Icc 1 k, degNormSq f r
      = ∑ r ∈ Icc 1 k ∩ Icc 1 (Fintype.card ι), degNormSq f r := by
    refine (Finset.sum_subset Finset.inter_subset_left fun r hr hnot => ?_).symm
    have hrc : Fintype.card ι < r := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_inter.2 ⟨hr, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, hle⟩⟩)
    exact degNormSq_eq_zero_of_card_lt f hrc
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun r _ _ => degNormSq_nonneg f r

theorem lowBad_card (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (K : ℕ → ℝ) (hK0 : ∀ r ∈ Icc 1 k, 0 ≤ K r) (hK : ∀ r ∈ Icc 1 k, FrameBound μ (qExp r * r) (K r)) :
    ((lowBad μ τ k f).card : ℝ) ≤ Fintype.card Θ * sqEps K k τ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- `k = 0`: the degree-`1..0` part is an empty sum, so no label is bad
    have h10 : Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
    have hempty : lowBad μ τ 0 f = ∅ := by
      unfold lowBad
      refine Finset.filter_false_of_mem fun θ _ => ?_
      rw [h10, Finset.sum_empty, abs_zero]
      exact not_lt.2 (mul_nonneg hτ.le (Real.sqrt_nonneg _))
    simp [sqEps, hempty]
  · have hk : (0 : ℝ) < k := Nat.cast_pos.2 hkpos
    have hcard : ((Icc 1 k).card : ℝ) ≤ k := by
      rw [Nat.card_Icc]
      simp
    -- every bad label is bad at some degree `r ∈ [1, k]`, since `∑ ‖f_r‖² ≤ nullVar f`
    have hsub : lowBad μ τ k f ⊆ (Icc 1 k).biUnion (fun r =>
        (univ : Finset Θ).filter (fun θ => τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|)) := by
      intro θ hθ
      have hθ' : τ * Real.sqrt (nullVar f) < |∑ r ∈ Icc 1 k, degPart f r (μ θ)| :=
        (Finset.mem_filter.1 hθ).2
      have hθ'' : τ * Real.sqrt (∑ r ∈ Icc 1 k, degNormSq f r)
          < |∑ r ∈ Icc 1 k, degPart f r (μ θ)| :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_degNormSq_le_nullVar f k)) hτ.le) hθ'
      obtain ⟨r, hr, hlt⟩ := exists_gt_of_sum_gt (Icc 1 k) (fun r => degPart f r (μ θ))
        (fun r => degNormSq f r) (fun r _ => degNormSq_nonneg f r) hτ.le hk hcard hθ''
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩
    calc ((lowBad μ τ k f).card : ℝ)
        ≤ (((Icc 1 k).biUnion (fun r =>
            (univ : Finset Θ).filter (fun θ => τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Icc 1 k, (((univ : Finset Θ).filter (fun θ =>
            τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Icc 1 k, (Fintype.card Θ * (K r * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r)) :=
          Finset.sum_le_sum fun r hr =>
            degPart_count μ f (q := qExp r) (hK r hr) (hK0 r hr) hτ hk
      _ = Fintype.card Θ * sqEps K k τ := by
          unfold sqEps
          rw [Finset.mul_sum]

theorem lowBad_const (μ : Θ → ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) (c : ℝ) :
    lowBad μ τ k (fun _ : ι → Bool => c) = ∅ := by
  have hdeg : ∀ r ∈ Icc 1 k, ∀ y : ι → ℝ, degPart (fun _ : ι → Bool => c) r y = 0 := by
    intro r hr y
    unfold degPart
    refine Finset.sum_eq_zero fun S hS => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hcard : S.card = r := (Finset.mem_powersetCard.1 hS).2
    have hne : S ≠ ∅ := by
      intro h
      rw [h, Finset.card_empty] at hcard
      omega
    simp [walsh_const, hne]
  unfold lowBad
  refine Finset.filter_false_of_mem fun θ _ => ?_
  rw [Finset.sum_congr rfl (fun r hr => hdeg r hr (μ θ)), Finset.sum_const_zero, abs_zero]
  exact not_lt.2 (mul_nonneg hτ (Real.sqrt_nonneg _))

/-- Real-valued union bound: a union of `s.card` finite sets, each of size at most `c`. -/
private theorem card_biUnion_le_real {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (c : ℝ) (h : ∀ a ∈ s, ((t a).card : ℝ) ≤ c) :
    ((s.biUnion t).card : ℝ) ≤ (s.card : ℝ) * c := by
  calc ((s.biUnion t).card : ℝ)
      ≤ ((∑ a ∈ s, (t a).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ a ∈ s, ((t a).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _a ∈ s, c := Finset.sum_le_sum h
    _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

theorem lowAll_card (μ : Θ → ι → ℝ) (gs : List (Gate ι)) (o : Opd ι) {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (K : ℕ → ℝ) (hK0 : ∀ r ∈ Icc 1 k, 0 ≤ K r) (hK : ∀ r ∈ Icc 1 k, FrameBound μ (qExp r * r) (K r)) :
    ((((range gs.length).biUnion (fun g => lowBad μ τ k (cubeFn (⟨gs, Opd.gate g⟩ : Circuit ι)))) ∪
        (univ.biUnion (fun i => lowBad μ τ k (cubeFn (⟨gs, Opd.var i⟩ : Circuit ι))))).card : ℝ) ≤
      ((gs.length : ℝ) + Fintype.card ι) * (Fintype.card Θ * sqEps K k τ) := by
  classical
  have hA := card_biUnion_le_real (range gs.length)
    (fun g => lowBad μ τ k (cubeFn (⟨gs, Opd.gate g⟩ : Circuit ι)))
    (Fintype.card Θ * sqEps K k τ)
    (fun g _ => lowBad_card μ _ hτ K hK0 hK)
  have hB := card_biUnion_le_real (univ : Finset ι)
    (fun i => lowBad μ τ k (cubeFn (⟨gs, Opd.var i⟩ : Circuit ι)))
    (Fintype.card Θ * sqEps K k τ)
    (fun i _ => lowBad_card μ _ hτ K hK0 hK)
  rw [Finset.card_range] at hA
  rw [Finset.card_univ] at hB
  have hU := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le
    ((range gs.length).biUnion (fun g => lowBad μ τ k (cubeFn (⟨gs, Opd.gate g⟩ : Circuit ι))))
    (univ.biUnion (fun i => lowBad μ τ k (cubeFn (⟨gs, Opd.var i⟩ : Circuit ι)))))
  push_cast at hU
  have hsplit : ((gs.length : ℝ) + Fintype.card ι) * (Fintype.card Θ * sqEps K k τ)
      = (gs.length : ℝ) * (Fintype.card Θ * sqEps K k τ)
        + (Fintype.card ι : ℝ) * (Fintype.card Θ * sqEps K k τ) := by ring
  rw [hsplit]
  linarith

end GwExponent.Algebra

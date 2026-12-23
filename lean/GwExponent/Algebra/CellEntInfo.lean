-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Information bound with the null entropy (package `CellEntInfo`)

Source: CELL.md Lemma 4.1 / Thm 4.2 (the bound is in terms of `H₀(T)`, the null entropy of the transcript, not
`log |T|`). The proof of `Streaming.info_bound` already goes through the entropy: per fibre
`Σ_j m_j² ≤ -2 log P₀(H = t)` (private `fibre_bound`), summed against `P₀(H = t)`; only its last line uses
`H₀ ≤ log |T|`.

* `cell_info_ent`: `Σ_t P₀(H = t) Σ_j (E₀[sgn x_j | H = t])² ≤ 2 H₀(H)`.
* `cell_nullEnt_le_log`: `H₀(H) ≤ log |T|` (so the entropy form is stronger); `cell_nullEnt_nonneg`.

Proof plan. Copy Streaming/InfoBound.lean lines 26-191 (`nullLaw_eq_prod`, `nullLaw_pos`, `sum_nullLaw`, `tilt_partition`,
`gibbs_nonneg`, `fibre_core`, `fibre_bound`) under private names, then the `step` and first two `calc` lines of
`info_bound`; `Real.negMulLog` unfolds to `-x * log x` (`Real.negMulLog`, `neg_mul`, `mul_neg`).
`cell_nullEnt_le_log`: copy the private `entropy_le_log_card` (same file, lines 85-107). `cell_nullEnt_nonneg`:
`Real.negMulLog_nonneg` with `0 ≤ tLaw ≤ 1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The fair law is the product of the factors `1/2`. -/
private lemma cei_nullLaw_eq_prod (x : ι → Bool) : nullLaw x = ∏ _j : ι, (1 / 2 : ℝ) := by
  simp [nullLaw, prodLaw]

omit [DecidableEq ι] in
/-- The fair law is strictly positive on every input. -/
private lemma cei_nullLaw_pos (x : ι → Bool) : 0 < nullLaw x := by
  rw [cei_nullLaw_eq_prod]
  exact Finset.prod_pos (fun _ _ => by norm_num)

/-- The fair law sums to one. -/
private lemma cei_sum_nullLaw : ∑ x : ι → Bool, nullLaw x = 1 := by
  have h : ∏ _j : ι, ∑ _b : Bool, (1 / 2 : ℝ) = ∑ x : ι → Bool, nullLaw x := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp [cei_nullLaw_eq_prod]
  rw [← h]
  simp

/-- The tilt `∑ⱼ mⱼ sgn xⱼ` of an input. -/
private def cei_tilt (m : ι → ℝ) (x : ι → Bool) : ℝ := ∑ j, m j * sgn (x j)

/-- The tilted partition function `∑ₓ P₀(x) e^{tilt m x}` is the product of `cosh mⱼ`. -/
private lemma cei_tilt_partition (m : ι → ℝ) :
    ∑ x : ι → Bool, nullLaw x * Real.exp (cei_tilt m x) = ∏ j, Real.cosh (m j) := by
  have hcosh : ∀ j, ∑ b : Bool, (1 / 2 : ℝ) * Real.exp (m j * sgn b) = Real.cosh (m j) := by
    intro j
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [sgn]
    ring
  calc ∑ x : ι → Bool, nullLaw x * Real.exp (cei_tilt m x)
      = ∑ x : ι → Bool, ∏ j, ((1 / 2 : ℝ) * Real.exp (m j * sgn (x j))) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [cei_nullLaw_eq_prod, cei_tilt, Real.exp_sum, ← Finset.prod_mul_distrib]
    _ = ∏ j, ∑ b : Bool, (1 / 2 : ℝ) * Real.exp (m j * sgn b) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ j, Real.cosh (m j) := Finset.prod_congr rfl (fun j _ => hcosh j)

/-- Gibbs inequality on a finite set: `∑ p log (p/r) ≥ 0` for weights `p ≥ 0` summing to one
and `r > 0` with `∑ r ≤ 1`. -/
private lemma cei_gibbs_nonneg {α : Type*} (s : Finset α) (p r : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hr : ∀ a ∈ s, 0 < r a)
    (hp1 : ∑ a ∈ s, p a = 1) (hr1 : ∑ a ∈ s, r a ≤ 1) :
    0 ≤ ∑ a ∈ s, p a * Real.log (p a / r a) := by
  have key : ∀ a ∈ s, p a - r a ≤ p a * Real.log (p a / r a) := by
    intro a ha
    rcases (hp a ha).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      linarith [hr a ha]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hr a ha) h0)
      have h2 : Real.log (p a / r a) = -Real.log (r a / p a) := by
        rw [← Real.log_inv, inv_div]
      have h3 : p a * (r a / p a) = r a := by field_simp
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, hp1] at hsum
  linarith

/-- Core fibre bound. If `F` has null mass `p > 0` and its conditional sign means are `mⱼ`,
i.e. `∑_{x∈F} P₀(x) sgn xⱼ = p mⱼ`, then `∑ⱼ mⱼ² ≤ -2 log p`.
Proof: Gibbs inequality for the conditional law on `F` against the tilted law
`P₀ e^{tilt m}/Z` gives `∑ mⱼ² ≤ -log p + log Z`, and `Z = ∏ cosh mⱼ ≤ exp(∑ mⱼ²/2)`. -/
private lemma cei_fibre_core (F : Finset (ι → Bool)) (m : ι → ℝ) {p : ℝ}
    (hpdef : p = ∑ x ∈ F, nullLaw x) (hp : 0 < p)
    (hm : ∀ j, ∑ x ∈ F, nullLaw x * sgn (x j) = p * m j) :
    ∑ j, m j ^ 2 ≤ -2 * Real.log p := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∑ x : ι → Bool, nullLaw x * Real.exp (cei_tilt m x) :=
    ⟨_, rfl⟩
  have hZcosh : Z = ∏ j, Real.cosh (m j) := hZdef.trans (cei_tilt_partition m)
  have hZpos : 0 < Z := by
    rw [hZcosh]
    exact Finset.prod_pos (fun j _ => Real.cosh_pos _)
  have hZle : Z ≤ Real.exp (∑ j, m j ^ 2 / 2) := by
    rw [hZcosh, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le)
      (fun j _ => Real.cosh_le_exp_half_sq (m j))
  have hsplit : ∑ j, m j ^ 2 / 2 = (∑ j, m j ^ 2) / 2 := by
    rw [Finset.sum_div]
  have hlogZ : Real.log Z ≤ (∑ j, m j ^ 2) / 2 :=
    hsplit ▸ (Real.log_le_iff_le_exp hZpos).mpr hZle
  have hsum1 : ∑ x ∈ F, nullLaw x / p = 1 := by
    rw [← Finset.sum_div, ← hpdef, div_self hp.ne']
  have hr1 : ∑ x ∈ F, nullLaw x * Real.exp (cei_tilt m x) / Z ≤ 1 := by
    have htot : ∑ x : ι → Bool, nullLaw x * Real.exp (cei_tilt m x) / Z = 1 := by
      rw [← Finset.sum_div, ← hZdef, div_self hZpos.ne']
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => div_nonneg (mul_nonneg (cei_nullLaw_pos x).le (Real.exp_pos _).le) hZpos.le)
  have hG : 0 ≤ ∑ x ∈ F, nullLaw x / p *
      Real.log ((nullLaw x / p) / (nullLaw x * Real.exp (cei_tilt m x) / Z)) :=
    cei_gibbs_nonneg F (fun x => nullLaw x / p) (fun x => nullLaw x * Real.exp (cei_tilt m x) / Z)
      (fun x _ => div_nonneg (cei_nullLaw_pos x).le hp.le)
      (fun x _ => div_pos (mul_pos (cei_nullLaw_pos x) (Real.exp_pos _)) hZpos) hsum1 hr1
  have hlog : ∀ x, Real.log ((nullLaw x / p) / (nullLaw x * Real.exp (cei_tilt m x) / Z))
      = -Real.log p - cei_tilt m x + Real.log Z := by
    intro x
    have h0 : nullLaw x ≠ 0 := (cei_nullLaw_pos x).ne'
    have he : Real.exp (cei_tilt m x) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_div (div_ne_zero h0 hp.ne') (div_ne_zero (mul_ne_zero h0 he) hZpos.ne'),
      Real.log_div h0 hp.ne', Real.log_div (mul_ne_zero h0 he) hZpos.ne',
      Real.log_mul h0 he, Real.log_exp]
    ring
  have hG2 : 0 ≤ ∑ x ∈ F, nullLaw x / p * (-Real.log p - cei_tilt m x + Real.log Z) := by
    refine le_of_le_of_eq hG (Finset.sum_congr rfl ?_)
    intro x _
    rw [hlog x]
  have hexp : ∑ x ∈ F, nullLaw x / p * (-Real.log p - cei_tilt m x + Real.log Z)
      = (-Real.log p + Real.log Z) * ∑ x ∈ F, nullLaw x / p
        - ∑ x ∈ F, nullLaw x / p * cei_tilt m x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have key1 : ∀ j, ∑ x ∈ F, nullLaw x / p * sgn (x j) = m j := by
    intro j
    have h : ∑ x ∈ F, nullLaw x / p * sgn (x j)
        = (∑ x ∈ F, nullLaw x * sgn (x j)) / p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h, hm j]
    field_simp
  have hgF : ∑ x ∈ F, nullLaw x / p * cei_tilt m x = ∑ j, m j ^ 2 := by
    unfold cei_tilt
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have h : ∀ x, nullLaw x / p * (m j * sgn (x j)) = m j * (nullLaw x / p * sgn (x j)) :=
      fun x => by ring
    simp_rw [h]
    rw [← Finset.mul_sum, key1 j, sq]
  rw [hexp, hsum1, hgF] at hG2
  linarith

/-- Fibre bound in the form used for the transcript: for the fibre `{x | H x = t}` of
positive null mass, `∑ⱼ aⱼ(t)² ≤ -2 log P₀(H = t)`. -/
private lemma cei_fibre_bound {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) (t : T)
    (h0 : 0 < tLaw nullLaw H t) :
    ∑ j, (condE0 H (fun x => sgn (x j)) t) ^ 2 ≤ -2 * Real.log (tLaw nullLaw H t) := by
  refine cei_fibre_core (univ.filter (fun x => H x = t)) (fun j => condE0 H (fun x => sgn (x j)) t)
    rfl h0 (fun j => ?_)
  unfold condE0
  field_simp

/-- Shannon bound `∑ p_t (-log p_t) ≤ log |T|` for a probability vector on `T`. -/
private lemma cei_entropy_le_log_card {T : Type*} [Fintype T] (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hp1 : ∑ t, p t = 1) (hT : 0 < Fintype.card T) :
    ∑ t, p t * (-Real.log (p t)) ≤ Real.log (Fintype.card T) := by
  have hc0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hr1 : ∑ _t : T, (Fintype.card T : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc0.ne']
  have g := cei_gibbs_nonneg Finset.univ p (fun _ => (Fintype.card T : ℝ)⁻¹)
    (fun t _ => hp t) (fun _ _ => inv_pos.mpr hc0) (by simpa using hp1) hr1
  have expand : ∀ t, p t * Real.log (p t / (Fintype.card T : ℝ)⁻¹)
      = p t * Real.log (p t) + p t * Real.log (Fintype.card T) := by
    intro t
    rcases (hp t).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · rw [div_inv_eq_mul, Real.log_mul h0.ne' hc0.ne']
      ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at g
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- Null mass of a transcript value lies in `[0, 1]`. -/
private lemma cei_tLaw_le_one {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) (t : T) :
    tLaw nullLaw H t ≤ 1 := by
  rw [← cei_sum_nullLaw (ι := ι)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x _ _ => (cei_nullLaw_pos x).le)

/-- Null mass of a transcript value is nonnegative. -/
private lemma cei_tLaw_nonneg {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) (t : T) :
    0 ≤ tLaw nullLaw H t :=
  Finset.sum_nonneg (fun x _ => (cei_nullLaw_pos x).le)

/-- The null masses of the values of a transcript sum to one. -/
private lemma cei_tLaw_sum {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) :
    ∑ t, tLaw nullLaw H t = 1 := by
  unfold tLaw
  rw [Finset.sum_fiberwise]
  exact cei_sum_nullLaw

/-- Entropy form of the information bound: `∑_t P₀(H = t) ∑_j E₀[sgn xⱼ | H = t]² ≤ 2 H₀(H)`. -/
theorem cell_info_ent {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) :
    ∑ t, tLaw nullLaw H t * ∑ j, (condE0 H (fun x => sgn (x j)) t) ^ 2 ≤ 2 * nullEnt H := by
  have step : ∀ t, tLaw nullLaw H t * ∑ j, (condE0 H (fun x => sgn (x j)) t) ^ 2 ≤
      2 * Real.negMulLog (tLaw nullLaw H t) := by
    intro t
    rcases (cei_tLaw_nonneg H t).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hc := cei_fibre_bound H t h0
      calc tLaw nullLaw H t * ∑ j, (condE0 H (fun x => sgn (x j)) t) ^ 2
          ≤ tLaw nullLaw H t * (-2 * Real.log (tLaw nullLaw H t)) :=
            mul_le_mul_of_nonneg_left hc h0.le
        _ = 2 * Real.negMulLog (tLaw nullLaw H t) := by
            rw [Real.negMulLog]
            ring
  calc ∑ t, tLaw nullLaw H t * ∑ j, (condE0 H (fun x => sgn (x j)) t) ^ 2
      ≤ ∑ t, 2 * Real.negMulLog (tLaw nullLaw H t) :=
        Finset.sum_le_sum (fun t _ => step t)
    _ = 2 * nullEnt H := by
        unfold nullEnt
        rw [Finset.mul_sum]

/-- Null entropy is at most `log |T|`. -/
theorem cell_nullEnt_le_log {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) :
    nullEnt H ≤ Real.log (Fintype.card T) := by
  have hT : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨H (fun _ => true)⟩
  have ent := cei_entropy_le_log_card (fun t => tLaw nullLaw H t) (cei_tLaw_nonneg H)
    (cei_tLaw_sum H) hT
  calc nullEnt H
      = ∑ t, tLaw nullLaw H t * (-Real.log (tLaw nullLaw H t)) := by
        unfold nullEnt
        apply Finset.sum_congr rfl
        intro t _
        rw [Real.negMulLog]
        ring
    _ ≤ Real.log (Fintype.card T) := ent

/-- Null entropy is nonnegative. -/
theorem cell_nullEnt_nonneg {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) :
    0 ≤ nullEnt H := by
  unfold nullEnt
  exact Finset.sum_nonneg (fun t _ => Real.negMulLog_nonneg (cei_tLaw_nonneg H t) (cei_tLaw_le_one H t))

end GwExponent.Algebra

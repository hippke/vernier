-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValCSLarge
import GwExponent.Algebra.ValChoose
import GwExponent.Algebra.ValSupport

/-!
# The large part of a block statistic carries little signal (package `ValLargeBound`)

Statements (every label `θ`, every statistic `b`; `ρ_l(μ_θ) ≤ x` for all `θ, l`):
* class `F(w)`, `x ≥ 0`, `w x ≤ 1`:  `(ΔT_b^large(θ))² ≤ Var₀(T_b^large) · D (w x)³ / 2`;
* class `F_mono`, `0 ≤ x ≤ 1`:        `(ΔT_b^large(θ))² ≤ Var₀(T_b^large) · D x³`.

Source: VALIANT.md 3.3, proof of Theorem 5, paragraph "T^large" (first and second half).

Deviation: VALIANT.md states the F_mono bound without `x ≤ 1` (i.e. `r² ≤ 1`); it is needed for
`r^{2|S|} ≤ r⁶` when `|S| ≥ 3`. For the chirp `r² ≤ 1` holds as soon as `5 h² ≤ 4 n`.

Proof plan.
1. `large_shift_sq_le_local`: apply `shift_restrictW_sq_le` (ValCSLarge) to `f = stat b`,
   `P S = 3 ≤ |tset S|` (so that `restrictW P f = largePart f` by `rfl`/`unfold largePart`) and
   `𝒰 = (⋃_s 𝒫(supp s)).filter (3 ≤ card)`. `hsupp`: from `stat_tset_mem_local` (ValSupport) and `P S`
   (`Finset.mem_filter`). Bound the sum by `sum_biUnion_large_le` (ValChoose) with `ρ = timeWeight (μ θ)`
   (`timeWeight_nonneg` by `positivity` after `unfold timeWeight`), `hloc s`.1 for the cardinalities.
   `mul_le_mul_of_nonneg_left` with `nullVar_nonneg` (Walsh.lean).
2. `large_shift_sq_le_mono`: choose `U s` from `hmono s` (`Classical.choose`, `Classical.choose_spec`).
   Apply `shift_restrictW_sq_le` with `𝒰 = (univ.image U).filter (3 ≤ card)`; `hsupp` from
   `stat_tset_mem_mono` (ValSupport). Each term: `∏_{l∈V} ρ_l ≤ x^{|V|} ≤ x³` (`Finset.prod_le_prod`,
   `Finset.prod_const`, `pow_le_pow_of_le_one` with `3 ≤ |V|`); number of terms
   `≤ card (univ.image U) ≤ D` (`Finset.card_filter_le`, `Finset.card_image_le`, `Finset.card_fin`);
   `Finset.sum_le_card_nsmul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] [DecidableEq L] {Θ : Type*} [Fintype Θ]

omit [Fintype L] [DecidableEq L] in
/-- The component weight `ρ_l = y_{l0}² + y_{l1}² + y_{l0}² y_{l1}²` is nonnegative. -/
theorem timeWeight_nonneg (y : L × Fin 2 → ℝ) (l : L) : 0 ≤ timeWeight y l := by
  unfold timeWeight
  positivity

/-- Class `F(w)`: the large part of a local block statistic has squared mean shift at most
`Var₀(T^large) · D (w x)³ / 2`, under `ρ_l(μ_θ) ≤ x` and `w x ≤ 1`. -/
theorem large_shift_sq_le_local (μ : Θ → L × Fin 2 → ℝ) {D N w : ℕ} (Sc : Scheme L D N)
    (hloc : Sc.Local w) {x : ℝ} (hx : 0 ≤ x) (hwx : (w : ℝ) * x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (b : Fin N) (θ : Θ) :
    shift μ (largePart (Sc.stat b)) θ ^ 2 ≤
      nullVar (largePart (Sc.stat b)) * ((D : ℝ) * (((w : ℝ) * x) ^ 3 / 2)) := by
  -- the support family: unions of power sets of the feature supports, restricted to sets of size ≥ 3
  have hsupp : ∀ S : Finset (L × Fin 2), S.Nonempty → 3 ≤ (tset S).card →
      walsh (Sc.stat b) S ≠ 0 →
        tset S ∈ (((univ : Finset (Fin D)).biUnion (fun s => (Sc.supp s).powerset)).filter
          (fun V => 3 ≤ V.card)) := by
    intro S hS hP hne
    exact mem_filter.2 ⟨stat_tset_mem_local Sc hloc b hS hne, hP⟩
  have key := shift_restrictW_sq_le μ (Sc.stat b) (fun S => 3 ≤ (tset S).card)
    (((univ : Finset (Fin D)).biUnion (fun s => (Sc.supp s).powerset)).filter
      (fun V => 3 ≤ V.card)) hsupp θ
  refine key.trans ?_
  apply mul_le_mul_of_nonneg_left _ (nullVar_nonneg _)
  exact sum_biUnion_large_le (fun s => Sc.supp s) (fun s => (hloc s).1) (timeWeight (μ θ))
    hx (fun l => timeWeight_nonneg _ l) (hρ θ) hwx

/-- Class `F_mono`: the large part of a monotone block statistic has squared mean shift at most
`Var₀(T^large) · D x³`, under `ρ_l(μ_θ) ≤ x ≤ 1`. -/
theorem large_shift_sq_le_mono (μ : Θ → L × Fin 2 → ℝ) {D N : ℕ} (Sc : Scheme L D N)
    (hmono : Sc.Mono) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (b : Fin N) (θ : Θ) :
    shift μ (largePart (Sc.stat b)) θ ^ 2 ≤ nullVar (largePart (Sc.stat b)) * ((D : ℝ) * x ^ 3) := by
  -- each feature has one time set `U s`, chosen from `SingleComp`
  have hm : ∀ s, ∃ U : Finset L, ∀ S : Finset (L × Fin 2), walsh (Sc.feat s) S ≠ 0 → tset S = U := by
    intro s
    exact hmono s
  choose U hU using hm
  have hsupp : ∀ S : Finset (L × Fin 2), S.Nonempty → 3 ≤ (tset S).card →
      walsh (Sc.stat b) S ≠ 0 →
        tset S ∈ ((univ : Finset (Fin D)).image U).filter (fun V => 3 ≤ V.card) := by
    intro S hS hP hne
    exact mem_filter.2 ⟨stat_tset_mem_mono Sc U hU b hS hne, hP⟩
  set 𝒰 := ((univ : Finset (Fin D)).image U).filter (fun V => 3 ≤ V.card) with h𝒰
  have key := shift_restrictW_sq_le μ (Sc.stat b) (fun S => 3 ≤ (tset S).card) 𝒰 hsupp θ
  -- every term of the sum is at most `x³`, and there are at most `D` terms
  have hterm : ∀ V ∈ 𝒰, ∏ l ∈ V, timeWeight (μ θ) l ≤ x ^ 3 := by
    intro V hV
    have hV3 : 3 ≤ V.card := (mem_filter.1 hV).2
    have hw0 : ∀ l, 0 ≤ timeWeight (μ θ) l := fun l => timeWeight_nonneg (μ θ) l
    calc ∏ l ∈ V, timeWeight (μ θ) l ≤ ∏ _l ∈ V, x :=
          prod_le_prod₀ (fun l _ => hw0 l) (fun l _ => hρ θ l)
      _ = x ^ V.card := prod_const x
      _ ≤ x ^ 3 := pow_le_pow_of_le_one hx hx1 hV3
  have hcard : 𝒰.card ≤ D := by
    calc 𝒰.card ≤ ((univ : Finset (Fin D)).image U).card := card_filter_le _ _
      _ ≤ (univ : Finset (Fin D)).card := card_image_le
      _ = D := by rw [card_univ, Fintype.card_fin]
  have hsum : ∑ V ∈ 𝒰, ∏ l ∈ V, timeWeight (μ θ) l ≤ (D : ℝ) * x ^ 3 := by
    calc ∑ V ∈ 𝒰, ∏ l ∈ V, timeWeight (μ θ) l ≤ 𝒰.card • x ^ 3 := sum_le_card_nsmul 𝒰 _ _ hterm
      _ = (𝒰.card : ℝ) * x ^ 3 := by rw [nsmul_eq_mul]
      _ ≤ (D : ℝ) * x ^ 3 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hx 3)
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_left hsum (nullVar_nonneg _)

end GwExponent.Algebra

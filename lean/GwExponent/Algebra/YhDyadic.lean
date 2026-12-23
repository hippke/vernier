-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSBound
import GwExponent.Algebra.YhDuality
import GwExponent.Algebra.YaPhase

/-!
# Yh package: the decomposition of `f` into the slab and the dyadic shells

Source: EXTENSION.md sect. C: "Split the rest by sign and dyadic magnitude"; plan item 1 of `YhMain.lean`. For `f` supported
in `[-T, T]⁴`, `T ≤ 2^n`, `n ≥ 1`: every `x` in the cube lies in exactly one piece of `yhIdx n` (the slab
`|H| ≤ 2^{-20n}`, or the shell `2^r < σH ≤ 2^{r+1}` with `σ = sign H`, `r = Int.clog 2 |H| - 1 ∈ [-20n, n+2)`, because
`|H| ≤ 4T ≤ 2^{n+2}`). Hence `f = ∑_c f_c`, `|f|² = ∑_c |f_c|²` pointwise, `E f = ∑_c E f_c`, and `|yhIdx n| = 42 n + 5`.

* `yh_slab_measurable`, `yh_shell_measurable`: `measurableSet_lt`/`measurableSet_le` with the continuous `yeH4`
  (`continuous_apply`, `fun_prop`).
* `yh_idx_card`: `Finset.card_insert_of_not_mem` (`none ∉ map some`), `Finset.card_map`, `Finset.card_product`,
  `Finset.card_univ`, `Fintype.card_bool`, `Int.card_Ico`; `2 · (n + 2 + 20n) + 1 = 42n + 5` (`omega` after `Int.toNat`).
* `yh_piece_unique`: for `x ∈ yeCube 4 T` there is `c₀ ∈ yhIdx n` with `x` in piece `c₀` and in no other piece.
  Plan: if `|H| ≤ δ`, `c₀ = none` (shells need `|H| > 2^r ≥ 2^{-20n} = δ` for `r ≥ -20n`); otherwise `σ = decide (0 < H)`,
  `r = Int.clog 2 |H| - 1`: `2^r < |H| ≤ 2^{r+1}` (`Int.zpow_pred_clog_lt_self`, `Int.self_le_zpow_clog`, `one_lt_two`),
  `r < n + 2` (`|H| ≤ 4T ≤ 2^{n+2}`, `yh_H4_le`, `zpow_lt_zpow_iff_right₀`), `r ≥ -20n` (`2^{r+1} ≥ |H| > δ`);
  uniqueness: two shells with the same sign and `r ≠ r'` are disjoint (`zpow_le_zpow_right₀`), opposite signs disjoint
  (`yeSgn`), slab and shell disjoint.
* `yh_piece_sum`: `Finset.sum_eq_single c₀` (other pieces vanish at `x`; `Set.indicator_of_not_mem`) and `Set.indicator_of_mem`;
  outside the cube both sides are `0` (`hfS`).
* `yh_piece_sq_sum`: the same pointwise for `‖·‖ₑ²` (`Finset.sum_eq_single`), then `lintegral_finsetSum` (measurability:
  `hf.aestronglyMeasurable.indicator` — state with `AEMeasurable`, use `lintegral_finsetSum'`).
* `yh_piece_integrable`, `yh_piece_memLp`: `Integrable.indicator`, `MemLp.indicator` with the measurable piece sets.
* `yh_ext_sum`: `unfold yeExt yeExtG`; rewrite `f` with `yh_piece_sum` (funext), `Finset.sum_mul`, `integral_finsetSum`
  (integrability of `f_c · phase`: `Integrable.mul_of_top_left`-style or `Integrable.bdd_mul` with `‖yePhase‖ = 1`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `yeH4` is continuous. -/
private lemma yeH4_continuous : Continuous yeH4 := by
  unfold yeH4
  fun_prop

theorem yh_slab_measurable (δ : ℝ) : MeasurableSet (yhSlab δ) := by
  have h : Measurable fun x => |yeH4 x| := yeH4_continuous.abs.measurable
  exact measurableSet_le h measurable_const

theorem yh_shell_measurable (σ : Bool) (r : ℤ) : MeasurableSet (yhShell σ r) := by
  have h : Measurable fun x => yeSgn σ * yeH4 x := (continuous_const.mul yeH4_continuous).measurable
  exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)

theorem yh_idx_card (n : ℕ) : (yhIdx n).card = 42 * n + 5 := by
  unfold yhIdx
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_product, Finset.card_univ,
    Fintype.card_bool, Int.card_Ico]
  omega

/-- A positive signed `H` fixes the sign `σ`. -/
private lemma sgn_eq_decide {σ : Bool} {H : ℝ} (h : 0 < yeSgn σ * H) : σ = decide (0 < H) := by
  cases σ <;> simp only [yeSgn] at h <;> simp at h ⊢ <;> linarith

/-- With `σ = decide (0 < H)` the signed `H` is `|H|`. -/
private lemma sgn_mul (H : ℝ) : yeSgn (decide (0 < H)) * H = |H| := by
  unfold yeSgn
  by_cases h : 0 < H
  · simp [h, abs_of_pos h]
  · simp [h, abs_of_nonpos (not_lt.mp h)]

/-- The dyadic exponent is determined by `2^r < a ≤ 2^(r+1)`. -/
private lemma dyadic_unique {a : ℝ} {r r' : ℤ} (h1 : (2 : ℝ) ^ r < a) (h2 : a ≤ (2 : ℝ) ^ (r + 1))
    (h1' : (2 : ℝ) ^ r' < a) (h2' : a ≤ (2 : ℝ) ^ (r' + 1)) : r = r' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ r' := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · have : (2 : ℝ) ^ (r' + 1) ≤ (2 : ℝ) ^ r := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith

theorem yh_piece_unique (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T) (hTn : T ≤ 2 ^ n) (x : Fin 4 → ℝ)
    (hx : x ∈ yeCube 4 T) :
    ∃ c₀ ∈ yhIdx n, (∀ f : (Fin 4 → ℝ) → ℂ, yhPiece n f c₀ x = f x) ∧
      ∀ c ∈ yhIdx n, c ≠ c₀ → ∀ f : (Fin 4 → ℝ) → ℂ, yhPiece n f c x = 0 := by
  have hH4 : |yeH4 x| ≤ 4 * T := yh_H4_le T x hx
  have h2n : (2 : ℝ) ^ (n : ℤ) = 2 ^ n := zpow_natCast 2 n
  have h4T : 4 * T ≤ (2 : ℝ) ^ ((n : ℤ) + 2) := by
    rw [zpow_add₀ (by norm_num), h2n]; norm_num; linarith
  by_cases hsl : |yeH4 x| ≤ (2 : ℝ) ^ (-(20 * (n : ℤ)))
  · refine ⟨none, by simp [yhIdx], ?_, ?_⟩
    · intro f
      simp only [yhPiece]
      exact Set.indicator_of_mem (show x ∈ yhSlab _ from hsl) f
    · intro c hc hne f
      rcases c with _ | ⟨σ, r⟩
      · exact absurd rfl hne
      simp only [yhIdx, Finset.mem_insert, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
        Finset.mem_Ico, true_and] at hc
      have hr : -(20 * (n : ℤ)) ≤ r := by
        rcases hc with h | ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩
        · simp at h
        · simp only [Function.Embedding.some_apply, Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨-, rfl⟩ := h3
          exact h1
      simp only [yhPiece]
      refine Set.indicator_of_notMem ?_ f
      rintro ⟨h1, h2⟩
      have h3 : (2 : ℝ) ^ (-(20 * (n : ℤ))) ≤ (2 : ℝ) ^ r := zpow_le_zpow_right₀ (by norm_num) hr
      have h4 : yeSgn σ * yeH4 x ≤ |yeH4 x| := by
        cases σ <;> simp [yeSgn] <;> first | exact le_abs_self _ | exact neg_le_abs _
      linarith
  · push Not at hsl
    set H := yeH4 x with hHdef
    set σ : Bool := decide (0 < H) with hσ
    set r : ℤ := Int.clog 2 |H| - 1 with hr
    have hpos : 0 < |H| := lt_trans (zpow_pos (by norm_num) _) hsl
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hlo : (2 : ℝ) ^ r < |H| := by
      have := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) hpos
      simpa [hcast] using this
    have hhi : |H| ≤ (2 : ℝ) ^ (r + 1) := by
      have := Int.self_le_zpow_clog (b := 2) (by norm_num) |H|
      simpa [hcast, hr] using this
    have hrlt : r < (n : ℤ) + 2 := by
      have : (2 : ℝ) ^ r < (2 : ℝ) ^ ((n : ℤ) + 2) := lt_of_lt_of_le hlo (hH4.trans h4T)
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
    have hrge : -(20 * (n : ℤ)) ≤ r := by
      have : (2 : ℝ) ^ (-(20 * (n : ℤ))) < (2 : ℝ) ^ (r + 1) := lt_of_lt_of_le hsl hhi
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      omega
    have hsg : yeSgn σ * H = |H| := sgn_mul H
    refine ⟨some (σ, r), ?_, ?_, ?_⟩
    · simp only [yhIdx, Finset.mem_insert, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
        Finset.mem_Ico, true_and]
      exact Or.inr ⟨(σ, r), ⟨hrge, hrlt⟩, rfl⟩
    · intro f
      simp only [yhPiece]
      exact Set.indicator_of_mem (show x ∈ yhShell σ r from ⟨by rw [hsg]; exact hlo, by rw [hsg]; exact hhi⟩) f
    · intro c hc hne f
      rcases c with _ | ⟨σ', r'⟩
      · simp only [yhPiece]
        refine Set.indicator_of_notMem ?_ f
        intro h
        exact absurd h (not_le.mpr hsl)
      · simp only [yhPiece]
        refine Set.indicator_of_notMem ?_ f
        rintro ⟨h1, h2⟩
        have hp : 0 < yeSgn σ' * H := lt_of_le_of_lt (zpow_nonneg (by norm_num) _) h1
        have hσ' : σ' = σ := sgn_eq_decide hp
        subst hσ'
        rw [hsg] at h1 h2
        exact hne (by rw [dyadic_unique hlo hhi h1 h2])

theorem yh_piece_sum (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T) (hTn : T ≤ 2 ^ n) (f : (Fin 4 → ℝ) → ℂ)
    (hfS : ∀ x, x ∉ yeCube 4 T → f x = 0) (x : Fin 4 → ℝ) :
    ∑ c ∈ yhIdx n, yhPiece n f c x = f x := by
  by_cases hx : x ∈ yeCube 4 T
  · obtain ⟨c₀, hc₀, h1, h2⟩ := yh_piece_unique n hn T hT hTn x hx
    rw [Finset.sum_eq_single_of_mem c₀ hc₀ (fun c hc hne => h2 c hc hne f), h1 f]
  · rw [hfS x hx]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ∀ S : Set (Fin 4 → ℝ), S.indicator f x = 0 := fun S => by
      by_cases h : x ∈ S <;> simp [h, hfS x hx]
    rcases c with _ | c <;> simp only [yhPiece] <;> exact this _

theorem yh_piece_sq_sum (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T) (hTn : T ≤ 2 ^ n) (f : (Fin 4 → ℝ) → ℂ)
    (hf : AEMeasurable f) (hfS : ∀ x, x ∉ yeCube 4 T → f x = 0) :
    ∑ c ∈ yhIdx n, ∫⁻ x, ‖yhPiece n f c x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hmeas : ∀ c, AEMeasurable (fun x => ‖yhPiece n f c x‖ₑ ^ 2) := by
    intro c
    have : AEMeasurable (yhPiece n f c) := by
      rcases c with _ | c
      · exact hf.indicator (yh_slab_measurable _)
      · exact hf.indicator (yh_shell_measurable _ _)
    exact this.eNorm.pow_const 2
  rw [← lintegral_finsetSum' _ fun c _ => hmeas c]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ yeCube 4 T
  · obtain ⟨c₀, hc₀, h1, h2⟩ := yh_piece_unique n hn T hT hTn x hx
    rw [Finset.sum_eq_single_of_mem c₀ hc₀ (fun c hc hne => by simp [h2 c hc hne f]), h1 f]
  · have h0 : ∀ c, yhPiece n f c x = 0 := by
      intro c
      have : ∀ S : Set (Fin 4 → ℝ), S.indicator f x = 0 := fun S => by
        by_cases h : x ∈ S <;> simp [h, hfS x hx]
      rcases c with _ | c <;> simp only [yhPiece] <;> exact this _
    simp [h0, hfS x hx]

private lemma piece_meas (n : ℕ) (c : Option (Bool × ℤ)) :
    ∃ S : Set (Fin 4 → ℝ), MeasurableSet S ∧ ∀ f, yhPiece n f c = S.indicator f := by
  rcases c with _ | c
  · exact ⟨_, yh_slab_measurable _, fun f => rfl⟩
  · exact ⟨_, yh_shell_measurable _ _, fun f => rfl⟩

theorem yh_piece_integrable (n : ℕ) (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) (c : Option (Bool × ℤ)) :
    Integrable (yhPiece n f c) := by
  obtain ⟨S, hS, h⟩ := piece_meas n c
  rw [h]
  exact hf.indicator hS

theorem yh_piece_memLp (n : ℕ) (f : (Fin 4 → ℝ) → ℂ) (hf : MemLp f 2) (c : Option (Bool × ℤ)) :
    MemLp (yhPiece n f c) 2 := by
  obtain ⟨S, hS, h⟩ := piece_meas n c
  rw [h]
  exact hf.indicator hS.nullMeasurableSet

theorem yh_ext_sum (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T) (hTn : T ≤ 2 ^ n) (f : (Fin 4 → ℝ) → ℂ)
    (hf : Integrable f) (hfS : ∀ x, x ∉ yeCube 4 T → f x = 0) (lam : ℝ × ℝ × ℝ) :
    yeExt yeEps4 f lam = ∑ c ∈ yhIdx n, yeExt yeEps4 (yhPiece n f c) lam := by
  unfold yeExt yeExtG
  have hph : Continuous fun x : Fin 4 → ℝ => yePhase lam (yeF yeEps4 x) :=
    (ya_continuous_yePhase_right lam).comp (yh_yeF_continuous yeEps4)
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← Finset.sum_mul, yh_piece_sum n hn T hT hTn f hfS x]
  · intro c _
    refine Integrable.mul_bdd (c := 1) (yh_piece_integrable n f hf c) hph.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by rw [ya_norm_yePhase]

end GwExponent.Algebra

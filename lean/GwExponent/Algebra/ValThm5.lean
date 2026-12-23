-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValLargeBound
import GwExponent.Algebra.ValLowDeg

/-!
# Theorem 5 of VALIANT.md, generic in the mean family (package `ValThm5`)

Setting: times `L`, labels `Θ`, means `μ : Θ → L × Fin 2 → ℝ` with component weights
`ρ_l(μ_θ) ≤ x`, frame constants `K_j ≥ 0` at word lengths `q_j j` (`j = 1..4`), a scheme `Sc` with `D` features
and `N` statistics, detection constant `c > 0`.

Statements.
* `detects_small`: if `T` detects `θ` (`Var₀ T > 0`, `|ΔT| ≥ c √Var₀ T`) and
  `(ΔT^large)² ≤ Var₀(T^large) c²/4`, then `|ΔT^small| ≥ (c/2) √Var₀ T`.
* `stat_det_count_*`: if `2 D (w x)³ ≤ c²` (class `F(w)`), resp. `4 D x³ ≤ c²` (class `F_mono`), each statistic
  detects at most `card Θ · lCount K 4 (c/2)` labels.
* `thm5_count_*`: hence `#detected ≤ N · card Θ · lCount K 4 (c/2)`.
* `thm5_local`, `thm5_mono` (**Theorem 5**, generic): if at least `(1-η) card Θ` labels are detected, then
  `c² < 2 D (w x)³` (resp. `c² < 4 D x³`) or `(1-η) card Θ ≤ N · card Θ · lCount K 4 (c/2)`.

Deviations from VALIANT.md: `Var₀ T_b > 0` is part of `Detects`; the first
alternative is stated multiplicatively (`c² < 2 D (wx)³` instead of `D ≥ c²/(2(wr²)³)`, which would be vacuous
via `1/0 = 0` when `w x = 0`); the hypothesis `c ≤ 1` and `h ≥ 1` are only needed for the chirp simplification
of `L_4` (ValChirpLowDeg); the D-alternative is strict, the paper's is non-strict (equivalent up to the
boundary case).

Source: VALIANT.md 3.3, Theorem 5 and its proof.

Proof plan.
1. `detects_small`: `shift_split`, `nullVar_split` (ValSplit), `nullVar_nonneg` (Walsh.lean) for both parts.
   `|ΔT^large| ≤ (c/2) √Var₀ T`: from the hypothesis and `Var₀ T^large ≤ Var₀ T`
   (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`/`abs_le_of_sq_le`... : `|a| ≤ √(V c²/4) = (c/2)√V`,
   `Real.sqrt_mul'`, `Real.sqrt_sq`). Then `|ΔT^small| ≥ |ΔT| - |ΔT^large|` (`abs_sub_abs_le_abs_sub`, `abs_add`).
2. `stat_det_count_local`: the filter `{θ : Detects μ (stat b) c θ}`. If it is empty, done (`lCount ≥ 0`?
   not needed: use `card = 0 ≤ …` only if RHS `≥ 0`; RHS `≥ 0` since `K_j ≥ 0`, `(4/(c/2))^k ≥ 0`,
   `Finset.sum_nonneg`). Otherwise take `θ₀` in it: `V := nullVar (stat b) > 0`. Show the filter is contained in
   `{θ : (c/2) √V ≤ |Δ smallPart(stat b)(θ)|}` (step 1 with `large_shift_sq_le_local`; the factor
   `D (wx)³/2 ≤ c²/4` from `hsmall`, `mul_le_mul_of_nonneg_left`, `nullVar_nonneg`).
   Then `lowdeg_count` (ValLowDeg) with `f = smallPart (stat b)`, `J = 4`, `δ = c/2`, `V`,
   `hdeg = smallPart_walsh_eq_zero`, `hfV` from `nullVar_split` and `nullVar_nonneg`. `Finset.card_le_card`.
3. `stat_det_count_mono`: same with `large_shift_sq_le_mono` and `D x³ ≤ c²/4`.
4. `thm5_count_*`: `detected = univ.biUnion (fun b => filter (Detects μ (stat b) c))`
   (`Finset.ext`, `Finset.mem_biUnion`, `Finset.mem_filter`, `detected`), `Finset.card_biUnion_le`, step 2/3,
   `Finset.sum_le_card_nsmul`, `Finset.card_fin`, `nsmul_eq_mul`.
5. `thm5_*`: `by_cases` on `c² < 2 D (wx)³`; otherwise `push_neg`, step 4, `le_trans hdet`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L] [DecidableEq L] {Θ : Type*} [Fintype Θ]

theorem detects_small (μ : Θ → L × Fin 2 → ℝ) (f : (L × Fin 2 → Bool) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (θ : Θ) (hD : Detects μ f c θ)
    (hlarge : shift μ (largePart f) θ ^ 2 ≤ nullVar (largePart f) * (c ^ 2 / 4)) :
    c / 2 * Real.sqrt (nullVar f) ≤ |shift μ (smallPart f) θ| := by
  have hsplit := shift_split μ f θ
  have hVsplit := nullVar_split f
  have hlN := nullVar_nonneg (largePart f)
  have hsN := nullVar_nonneg (smallPart f)
  have hVnn : 0 ≤ nullVar f := le_of_lt hD.1
  have hlV : nullVar (largePart f) ≤ nullVar f := by linarith
  -- the large part has squared shift at most `(c/2)² Var₀ f`
  have hsq : shift μ (largePart f) θ ^ 2 ≤ (c / 2 * Real.sqrt (nullVar f)) ^ 2 := by
    have e : (c / 2 * Real.sqrt (nullVar f)) ^ 2 = nullVar f * (c ^ 2 / 4) := by
      rw [mul_pow, Real.sq_sqrt hVnn]
      ring
    rw [e]
    exact hlarge.trans (mul_le_mul_of_nonneg_right hlV (by positivity))
  have hlarge_abs : |shift μ (largePart f) θ| ≤ c / 2 * Real.sqrt (nullVar f) :=
    abs_le_of_sq_le_sq hsq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have h3 := abs_sub_abs_le_abs_sub (shift μ f θ) (shift μ (largePart f) θ)
  have h4 : shift μ f θ - shift μ (largePart f) θ = shift μ (smallPart f) θ := by linarith
  rw [h4] at h3
  linarith [hD.2]

/-- `lCount K J δ` is nonnegative for nonnegative frame constants and `δ ≥ 0`. -/
private lemma lCount_nonneg_of {K : ℕ → ℝ} {J : ℕ} {δ : ℝ} (hK0 : ∀ j ∈ Icc 1 J, 0 ≤ K j)
    (hδ : 0 ≤ δ) : 0 ≤ lCount K J δ := by
  unfold lCount
  exact Finset.sum_nonneg fun j hj =>
    mul_nonneg (hK0 j hj) (pow_nonneg (div_nonneg (Nat.cast_nonneg J) hδ) _)

open Classical in
/-- Shared counting step for the two `stat_det_count_*` lemmas: once every label has large-part shift
bounded by `Var₀(T^large) (c/2)²`, the labels detected by `T_b` are counted by the low-degree lemma
applied to `T^small`, which has Walsh degree `≤ 4`. -/
private lemma detects_card_le (μ : Θ → L × Fin 2 → ℝ) {D N : ℕ} (Sc : Scheme L D N) (b : Fin N)
    {c : ℝ} (hc : 0 < c) (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j))
    (hlarge : ∀ θ, shift μ (largePart (Sc.stat b)) θ ^ 2 ≤
      nullVar (largePart (Sc.stat b)) * (c ^ 2 / 4)) :
    ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ) ≤
      Fintype.card Θ * lCount K 4 (c / 2) := by
  by_cases hne : ∃ θ, Detects μ (Sc.stat b) c θ
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have hV : 0 < nullVar (Sc.stat b) := hθ₀.1
    have hsub : univ.filter (fun θ => Detects μ (Sc.stat b) c θ) ⊆
        univ.filter (fun θ => c / 2 * Real.sqrt (nullVar (Sc.stat b)) ≤
          |shift μ (smallPart (Sc.stat b)) θ|) := by
      intro θ hθ
      rw [Finset.mem_filter] at hθ ⊢
      exact ⟨Finset.mem_univ _, detects_small μ (Sc.stat b) hc.le θ hθ.2 (hlarge θ)⟩
    have hfV : nullVar (smallPart (Sc.stat b)) ≤ nullVar (Sc.stat b) := by
      have h1 := nullVar_split (Sc.stat b)
      have h2 := nullVar_nonneg (largePart (Sc.stat b))
      linarith
    have hcount := lowdeg_count μ (smallPart (Sc.stat b)) (J := 4) (by norm_num)
      (fun S hS => smallPart_walsh_eq_zero (Sc.stat b) hS) hV hfV (half_pos hc) K hK0 hK
    calc ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ)
        ≤ ((univ.filter (fun θ => c / 2 * Real.sqrt (nullVar (Sc.stat b)) ≤
            |shift μ (smallPart (Sc.stat b)) θ|)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Fintype.card Θ * lCount K 4 (c / 2) := hcount
  · have hempty : univ.filter (fun θ => Detects μ (Sc.stat b) c θ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun θ _ h => hne ⟨θ, h⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (lCount_nonneg_of hK0 (half_pos hc).le)

open Classical in
theorem stat_det_count_local (μ : Θ → L × Fin 2 → ℝ) {D N w : ℕ} (Sc : Scheme L D N)
    (hloc : Sc.Local w) {x c : ℝ} (hx : 0 ≤ x) (hwx : (w : ℝ) * x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (hsmall : 2 * (D : ℝ) * ((w : ℝ) * x) ^ 3 ≤ c ^ 2)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j)) (b : Fin N) :
    ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ) ≤
      Fintype.card Θ * lCount K 4 (c / 2) := by
  refine detects_card_le μ Sc b hc K hK0 hK (fun θ => ?_)
  have h := large_shift_sq_le_local μ Sc hloc hx hwx hρ b θ
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (nullVar_nonneg _))
  linarith

open Classical in
theorem stat_det_count_mono (μ : Θ → L × Fin 2 → ℝ) {D N : ℕ} (Sc : Scheme L D N)
    (hmono : Sc.Mono) {x c : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (hsmall : 4 * (D : ℝ) * x ^ 3 ≤ c ^ 2)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j)) (b : Fin N) :
    ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ) ≤
      Fintype.card Θ * lCount K 4 (c / 2) := by
  refine detects_card_le μ Sc b hc K hK0 hK (fun θ => ?_)
  have h := large_shift_sq_le_mono μ Sc hmono hx hx1 hρ b θ
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (nullVar_nonneg _))
  linarith

theorem thm5_count_local (μ : Θ → L × Fin 2 → ℝ) {D N w : ℕ} (Sc : Scheme L D N)
    (hloc : Sc.Local w) {x c : ℝ} (hx : 0 ≤ x) (hwx : (w : ℝ) * x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (hsmall : 2 * (D : ℝ) * ((w : ℝ) * x) ^ 3 ≤ c ^ 2)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j)) :
    ((detected μ Sc c).card : ℝ) ≤ N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
  classical
  have hdet : detected μ Sc c =
      univ.biUnion (fun b => univ.filter (fun θ => Detects μ (Sc.stat b) c θ)) := by
    ext θ
    simp [detected, Finset.mem_biUnion]
  rw [hdet]
  calc (((univ.biUnion (fun b => univ.filter (fun θ => Detects μ (Sc.stat b) c θ))).card : ℕ) : ℝ)
      ≤ ((∑ b : Fin N, (univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ b : Fin N, ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ _b : Fin N, (Fintype.card Θ * lCount K 4 (c / 2)) :=
        Finset.sum_le_sum fun b _ => stat_det_count_local μ Sc hloc hx hwx hρ hc hsmall K hK0 hK b
    _ = N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem thm5_count_mono (μ : Θ → L × Fin 2 → ℝ) {D N : ℕ} (Sc : Scheme L D N)
    (hmono : Sc.Mono) {x c : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (hsmall : 4 * (D : ℝ) * x ^ 3 ≤ c ^ 2)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j)) :
    ((detected μ Sc c).card : ℝ) ≤ N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
  classical
  have hdet : detected μ Sc c =
      univ.biUnion (fun b => univ.filter (fun θ => Detects μ (Sc.stat b) c θ)) := by
    ext θ
    simp [detected, Finset.mem_biUnion]
  rw [hdet]
  calc (((univ.biUnion (fun b => univ.filter (fun θ => Detects μ (Sc.stat b) c θ))).card : ℕ) : ℝ)
      ≤ ((∑ b : Fin N, (univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ b : Fin N, ((univ.filter (fun θ => Detects μ (Sc.stat b) c θ)).card : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ _b : Fin N, (Fintype.card Θ * lCount K 4 (c / 2)) :=
        Finset.sum_le_sum fun b _ => stat_det_count_mono μ Sc hmono hx hx1 hρ hc hsmall K hK0 hK b
    _ = N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **VALIANT.md Theorem 5, class `F(w)`, generic mean family.** -/
theorem thm5_local (μ : Θ → L × Fin 2 → ℝ) {D N w : ℕ} (Sc : Scheme L D N)
    (hloc : Sc.Local w) {x c η : ℝ} (hx : 0 ≤ x) (hwx : (w : ℝ) * x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j))
    (hdet : (1 - η) * Fintype.card Θ ≤ (detected μ Sc c).card) :
    c ^ 2 < 2 * (D : ℝ) * ((w : ℝ) * x) ^ 3 ∨
      (1 - η) * Fintype.card Θ ≤ N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
  by_cases h : c ^ 2 < 2 * (D : ℝ) * ((w : ℝ) * x) ^ 3
  · exact Or.inl h
  · exact Or.inr (le_trans hdet (thm5_count_local μ Sc hloc hx hwx hρ hc (not_lt.mp h) K hK0 hK))

/-- **VALIANT.md Theorem 5, class `F_mono`, generic mean family.** -/
theorem thm5_mono (μ : Θ → L × Fin 2 → ℝ) {D N : ℕ} (Sc : Scheme L D N)
    (hmono : Sc.Mono) {x c η : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ : ∀ θ l, timeWeight (μ θ) l ≤ x) (hc : 0 < c)
    (K : ℕ → ℝ) (hK0 : ∀ j ∈ Icc 1 4, 0 ≤ K j)
    (hK : ∀ j ∈ Icc 1 4, FrameBound μ (qExp j * j) (K j))
    (hdet : (1 - η) * Fintype.card Θ ≤ (detected μ Sc c).card) :
    c ^ 2 < 4 * (D : ℝ) * x ^ 3 ∨
      (1 - η) * Fintype.card Θ ≤ N * (Fintype.card Θ * lCount K 4 (c / 2)) := by
  by_cases h : c ^ 2 < 4 * (D : ℝ) * x ^ 3
  · exact Or.inl h
  · exact Or.inr (le_trans hdet (thm5_count_mono μ Sc hmono hx hx1 hρ hc (not_lt.mp h) K hK0 hK))

end GwExponent.Algebra

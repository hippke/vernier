-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcCoverIdx
import GwExponent.Algebra.YcScale

/-!
# Yc package `YcCover`: the classes cover the cube outside the strip set

Statements (`η = ycEta T`, `n_T = ycNT T`, `J_T = ycJ T`):
* `yc_dyadic`: for `t > 0` there is `r : ℤ` with `2^r ≤ t < 2^{r+1}`.
* `yc_cover_piece`: let `T ≥ 2`, `x ∈ [-T,T]ᵏ` with `|x i - x j| ≥ 2Tη` for `i ≠ j`, and `a, b, m` as in
  `yc_cover_idx`. Then there are `r ∈ [-20 n_T, n_T + 1]`, `n ∈ [-20 n_T, -1]`, `j ∈ [-J_T, J_T]` with
  `x ∈ yePiece a b m (2^r) (j 2^r) (2^n)`.
* `yc_cover`: for `k ≥ 3`, `T ≥ 2`: `x ∈ [-T,T]ᵏ`, `x ∉ ycStrip k T (2Tη)` ⟹ `x ∈ ⋃_{c ∈ ycIdx k T} ycQ k T c`.

Source: EXTENSION.md B2 ("Split the diameter into dyadic `[R,2R]`, the left endpoint into `[jR,(j+1)R)` and the
third-point distance into `[dR,2dR]` ... Discard pieces with diameter below `T^{-20}` or relative third-point
distance below `T^{-20}`"). (floor / zpow bookkeeping).

Proof plan:
* `yc_dyadic`: `exists_mem_Ico_zpow ht (by norm_num : (1:ℝ) < 2)`, unfold `Set.mem_Ico`.
* `yc_cover_piece`: `diam = x b - x a`, `nd = yeNearDist x a b m`.
  (i) `diam ≥ 2Tη > 0` (gap with `a ≠ b`, `abs_sub_comm`, `x a ≤ x b`); `diam ≤ 2T` (cube: `|x i| ≤ T`,
  `Set.mem_univ_pi`, `abs_le`).
  (ii) `r` from `yc_dyadic diam`: `R = 2^r ≤ diam < 2R`. Range: `2^r ≤ 2T ≤ 2·2^{n_T} = 2^{n_T+1}`
  (`yc_nT_spec`, `zpow_add_one₀`, `zpow_natCast`), so `r ≤ n_T + 1` (`zpow_le_zpow_iff_right₀ (by norm_num : 1 < 2)`);
  `2^{r+1} > diam ≥ 2Tη ≥ η = 2^{-20 n_T}` (`T ≥ 2`, `yc_eta_pos`), so `r + 1 > -20 n_T`
  (`zpow_lt_zpow_iff_right₀`), `r ≥ -20 n_T` (`omega`).
  (iii) `nd ≥ 2Tη` (gaps of `m` to `a` and to `b`; `le_min`), `nd ≤ diam/2 < R` (`yc_nearDist_nonneg`).
  So `t = nd/R ∈ [η, 1)`: `nd / R ≥ 2Tη / (2T) = η` since `R ≤ diam ≤ 2T` (`div_le_div_of_nonneg_left`).
  `n` from `yc_dyadic t`: `2^n ≤ t < 2^{n+1}`; `n ≤ -1` since `2^n ≤ t < 1 = 2^0`; `n ≥ -20 n_T` since
  `2^{n+1} > t ≥ η = 2^{-20 n_T}`. Then `δR ≤ nd ≤ 2δR` with `δ = 2^n` (`le_div_iff₀`, `div_lt_iff₀`, `zpow_add_one₀`).
  (iv) `j = ⌊x a / R⌋`: `jR ≤ x a < jR + R` (`Int.floor_le`, `Int.lt_floor_add_one`, `le_div_iff₀`, `div_lt_iff₀`);
  `|j| ≤ J_T` by `yc_floor_bound` (`R ≥ η`: from `R > diam/2 ≥ Tη ≥ η`).
  (v) Membership: `simp only [yePiece, Set.mem_setOf_eq]` and the facts above (`2δR = 2 * δ * R` by `ring`).
* `yc_cover`: from `hns` (`ycStrip`, `not_and`, `not_exists`, `not_lt`): `∀ i j, i ≠ j → 2Tη ≤ |x i - x j|`;
  hence pairwise distinct coordinates (`2Tη > 0`, `abs_pos`, `sub_ne_zero`); `yc_cover_idx` gives `a, b, m`;
  `yc_cover_piece` gives `r, n, j`; then `Set.mem_iUnion₂.2 ⟨(a, b, m, r, n), ?_, ?_⟩` with membership in
  `ycIdx` (`Finset.mem_filter`, `Finset.mem_product`, `Finset.mem_Icc`, `Finset.mem_univ`) and in `ycQ`
  (`ycQ`, `ycClass`, `Set.mem_iUnion₂`, `Finset.mem_Icc`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_dyadic {t : ℝ} (ht : 0 < t) : ∃ r : ℤ, (2 : ℝ) ^ r ≤ t ∧ t < (2 : ℝ) ^ (r + 1) := by
  obtain ⟨r, hr⟩ := exists_mem_Ico_zpow ht (by norm_num : (1 : ℝ) < 2)
  exact ⟨r, hr.1, hr.2⟩

theorem yc_cover_piece {k : ℕ} {T : ℝ} (hT : 2 ≤ T) {x : Fin k → ℝ} (hx : x ∈ yeCube k T)
    (hgap : ∀ i j, i ≠ j → 2 * T * ycEta T ≤ |x i - x j|) {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m)
    (hbm : b ≠ m) (hext : ∀ i, x a ≤ x i ∧ x i ≤ x b) (hmax : ∀ i, yeNearDist x a b i ≤ yeNearDist x a b m) :
    ∃ r n j : ℤ, (-(20 * (ycNT T : ℤ)) ≤ r ∧ r ≤ (ycNT T : ℤ) + 1) ∧ (-(20 * (ycNT T : ℤ)) ≤ n ∧ n ≤ -1) ∧
      (-(ycJ T : ℤ) ≤ j ∧ j ≤ (ycJ T : ℤ)) ∧
      x ∈ yePiece a b m ((2 : ℝ) ^ r) ((j : ℝ) * (2 : ℝ) ^ r) ((2 : ℝ) ^ n) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hη := yc_eta_pos T
  have hη1 := yc_eta_le_one T
  have hxabs : ∀ i, |x i| ≤ T := fun i => abs_le.2 ⟨(Set.mem_univ_pi.1 hx i).1, (Set.mem_univ_pi.1 hx i).2⟩
  have hTη : ycEta T ≤ 2 * T * ycEta T := by nlinarith
  set η := ycEta T with hηdef
  set diam := x b - x a with hdiam
  have hxab : x a ≤ x b := (hext b).1
  have hdge : 2 * T * η ≤ diam := by
    have := hgap b a (Ne.symm hab)
    rwa [abs_of_nonneg (by linarith)] at this
  have hdle : diam ≤ 2 * T := by
    have h1 := abs_le.1 (hxabs a)
    have h2 := abs_le.1 (hxabs b)
    linarith
  have hdpos : 0 < diam := lt_of_lt_of_le (by linarith) hdge
  -- dyadic scale of the diameter
  obtain ⟨r, hr1, hr2⟩ := yc_dyadic hdpos
  have hR0 : (0 : ℝ) < (2 : ℝ) ^ r := zpow_pos (by norm_num) r
  set R : ℝ := (2 : ℝ) ^ r with hRdef
  have hr2' : diam < 2 * R := by rw [zpow_add_one₀ (by norm_num)] at hr2; linarith
  have hnT := yc_nT_spec hT0
  have hr_le : r ≤ (ycNT T : ℤ) + 1 := by
    have h : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ ((ycNT T : ℤ) + 1) := by
      rw [zpow_add_one₀ (by norm_num), zpow_natCast]
      linarith
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have hr_ge : -(20 * (ycNT T : ℤ)) ≤ r := by
    have h : (2 : ℝ) ^ (-(20 * (ycNT T : ℤ))) < (2 : ℝ) ^ (r + 1) := by
      rw [← yc_eta_zpow]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  -- the third point
  have hmge : 2 * T * η ≤ x m - x a := by
    have := hgap m a (Ne.symm ham)
    rwa [abs_of_nonneg (by linarith [(hext m).1])] at this
  have hmge' : 2 * T * η ≤ x b - x m := by
    have := hgap b m hbm
    rwa [abs_of_nonneg (by linarith [(hext m).2])] at this
  have hnd_ge : 2 * T * η ≤ yeNearDist x a b m := le_min hmge hmge'
  have hnd_le := (yc_nearDist_nonneg x a b m (hext m).1 (hext m).2).2
  have hndR : yeNearDist x a b m < R := by linarith
  have hRle : R ≤ 2 * T := by linarith
  have ht0 : 0 < yeNearDist x a b m / R := div_pos (by nlinarith) hR0
  have htη : η ≤ yeNearDist x a b m / R := by
    rw [le_div_iff₀ hR0]
    nlinarith
  have ht1 : yeNearDist x a b m / R < 1 := by rw [div_lt_one hR0]; exact hndR
  obtain ⟨n, hn1, hn2⟩ := yc_dyadic ht0
  have hn_le : n ≤ -1 := by
    have h : (2 : ℝ) ^ n < (2 : ℝ) ^ (0 : ℤ) := by rw [zpow_zero]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  have hn_ge : -(20 * (ycNT T : ℤ)) ≤ n := by
    have h : (2 : ℝ) ^ (-(20 * (ycNT T : ℤ))) < (2 : ℝ) ^ (n + 1) := by
      rw [← yc_eta_zpow]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  set δ : ℝ := (2 : ℝ) ^ n with hδdef
  have hδR1 : δ * R ≤ yeNearDist x a b m := by
    rwa [le_div_iff₀ hR0] at hn1
  have hδR2 : yeNearDist x a b m ≤ 2 * δ * R := by
    rw [zpow_add_one₀ (by norm_num), div_lt_iff₀ hR0] at hn2
    linarith
  -- the translation
  have hRη : η ≤ R := by nlinarith
  obtain ⟨hj1, hj2⟩ := yc_floor_bound hT0 hRη (hxabs a)
  refine ⟨r, n, ⌊x a / R⌋, ⟨hr_ge, hr_le⟩, ⟨hn_ge, hn_le⟩, ⟨hj1, hj2⟩, ?_⟩
  have hfl1 : (⌊x a / R⌋ : ℝ) * R ≤ x a := by
    have := Int.floor_le (x a / R)
    rwa [le_div_iff₀ hR0] at this
  have hfl2 : x a < (⌊x a / R⌋ : ℝ) * R + R := by
    have := Int.lt_floor_add_one (x a / R)
    rw [div_lt_iff₀ hR0] at this
    linarith
  exact ⟨hext, hr1, by linarith, hfl1, hfl2, hmax,
    hδR1, hδR2⟩

theorem yc_cover {k : ℕ} (hk3 : 3 ≤ k) {T : ℝ} (hT : 2 ≤ T) {x : Fin k → ℝ} (hx : x ∈ yeCube k T)
    (hns : x ∉ ycStrip k T (2 * T * ycEta T)) : x ∈ ⋃ c ∈ ycIdx k T, ycQ k T c := by
  have hgap : ∀ i j, i ≠ j → 2 * T * ycEta T ≤ |x i - x j| := by
    intro i j hij
    by_contra h
    exact hns ⟨hx, i, j, hij, not_le.1 h⟩
  have hpos : 0 < 2 * T * ycEta T := by
    have := yc_eta_pos T
    positivity
  have hinj : ∀ i j, i ≠ j → x i ≠ x j := by
    intro i j hij heq
    have := hgap i j hij
    rw [heq, sub_self, abs_zero] at this
    linarith
  obtain ⟨a, b, m, hab, ham, hbm, hext, hmax⟩ := yc_cover_idx hk3 x hinj
  obtain ⟨r, n, j, hr, hn, hj, hmem⟩ := yc_cover_piece hT hx hgap hab ham hbm hext hmax
  refine Set.mem_iUnion₂.2 ⟨(a, b, m, r, n), ?_, ?_⟩
  · simp only [ycIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
    exact ⟨⟨hr, hn⟩, hab, ham, hbm⟩
  · simp only [ycQ, ycClass, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨j, hj, hmem⟩

end GwExponent.Algebra

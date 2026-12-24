-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxCombBasic

/-!
# Yx: the combiner acceptance is 1-Lipschitz in each probability (package)

For `p, p' ∈ [0,1]^K`: `|combAcc F p - combAcc F p'| ≤ ∑_k |p_k - p'_k|`.

Proof plan. Hybrid vectors `p⁽ⁱ⁾ k = if (k : ℕ) < i then p' k else p k` (`i = 0, ..., K`; `p⁽⁰⁾ = p`, `p⁽ᴷ⁾ = p'`);
telescoping `combAcc F p - combAcc F p' = ∑_{i<K} (combAcc F p⁽ⁱ⁾ - combAcc F p⁽ⁱ⁺¹⁾)` (`Finset.sum_range_sub`),
then `abs_sum_le_sum_abs`. One step changes only coordinate `i₀ = ⟨i, _⟩` (for `i < K`). Affine decomposition in one
coordinate (`yx_combAcc_affine`, proved inline or as a `have`): for any `r ∈ [0,1]^K` and coordinate `i₀`,
`combAcc F r = r_{i₀} A + (1 - r_{i₀}) B` with
`A = ∑_β [β i₀] [F β] ∏_{k ≠ i₀} w_k(β_k)`, `B = ∑_β [¬β i₀] [F β] ∏_{k ≠ i₀} w_k(β_k)` (split
`∏_k = w_{i₀}(β_{i₀}) · ∏_{k ≠ i₀}` by `Finset.mul_prod_erase`, then `Fintype.sum_bool`-type split of the sum by the value
of `β i₀`: `Finset.sum_filter_add_sum_filter_not`). Both `A, B ∈ [0,1]`: nonnegative termwise, and
`A ≤ ∑_β [β i₀] ∏_{k≠i₀} w_k = ∏_k (∑_b g_k b) = 1` (`Fintype.prod_sum` with `g_{i₀} b = [b]`, `g_k = w_k` else;
`yx_bern_prod_sum`-style). `A`, `B` do not depend on `r_{i₀}`, so the two hybrids differ by
`(p_{i₀} - p'_{i₀})(A - B)` with `|A - B| ≤ 1`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_combAcc_affine {K : ℕ} (F : (Fin K → Bool) → Bool) (r : Fin K → ℝ) (i₀ : Fin K) :
    ∃ A B : ℝ, ∀ c : ℝ, combAcc F (Function.update r i₀ c) = c * A + (1 - c) * B := by
  classical
  refine ⟨∑ β : Fin K → Bool, (if β i₀ then (1 : ℝ) else 0) * ((if F β then (1 : ℝ) else 0) *
      ∏ k ∈ Finset.univ.erase i₀, (if β k then r k else 1 - r k)),
    ∑ β : Fin K → Bool, (if β i₀ then (0 : ℝ) else 1) * ((if F β then (1 : ℝ) else 0) *
      ∏ k ∈ Finset.univ.erase i₀, (if β k then r k else 1 - r k)), ?_⟩
  intro c
  unfold combAcc
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hr : ∏ k ∈ Finset.univ.erase i₀, (if β k then Function.update r i₀ c k else 1 - Function.update r i₀ c k)
      = ∏ k ∈ Finset.univ.erase i₀, (if β k then r k else 1 - r k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hr, Function.update_self]
  cases β i₀ <;> simp <;> ring

theorem yx_combAcc_step {K : ℕ} (F : (Fin K → Bool) → Bool) (r : Fin K → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (i₀ : Fin K) (c₁ c₂ : ℝ) (h1 : 0 ≤ c₁ ∧ c₁ ≤ 1) (h2 : 0 ≤ c₂ ∧ c₂ ≤ 1) :
    |combAcc F (Function.update r i₀ c₁) - combAcc F (Function.update r i₀ c₂)| ≤ |c₁ - c₂| := by
  obtain ⟨A, B, hAB⟩ := yx_combAcc_affine F r i₀
  have hup : ∀ c, 0 ≤ c → c ≤ 1 → ∀ k, 0 ≤ Function.update r i₀ c k ∧ Function.update r i₀ c k ≤ 1 := by
    intro c hc0 hc1 k
    by_cases hk : k = i₀
    · subst hk; simp [hc0, hc1]
    · rw [Function.update_of_ne hk]; exact hr k
  have hA : combAcc F (Function.update r i₀ 1) = A := by rw [hAB 1]; ring
  have hB : combAcc F (Function.update r i₀ 0) = B := by rw [hAB 0]; ring
  have hA0 := yx_combAcc_nonneg F _ (hup 1 zero_le_one le_rfl)
  have hA1 := yx_combAcc_le_one F _ (hup 1 zero_le_one le_rfl)
  have hB0 := yx_combAcc_nonneg F _ (hup 0 le_rfl zero_le_one)
  have hB1 := yx_combAcc_le_one F _ (hup 0 le_rfl zero_le_one)
  rw [hA] at hA0 hA1
  rw [hB] at hB0 hB1
  rw [hAB c₁, hAB c₂]
  have : c₁ * A + (1 - c₁) * B - (c₂ * A + (1 - c₂) * B) = (c₁ - c₂) * (A - B) := by ring
  rw [this, abs_mul]
  have : |A - B| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |c₁ - c₂| * |A - B| ≤ |c₁ - c₂| * 1 := by gcongr
    _ = _ := mul_one _

theorem yx_combAcc_lip {K : ℕ} (F : (Fin K → Bool) → Bool) (p p' : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hp' : ∀ k, 0 ≤ p' k ∧ p' k ≤ 1) :
    |combAcc F p - combAcc F p'| ≤ ∑ k, |p k - p' k| := by
  classical
  obtain ⟨h, hdef⟩ : ∃ h : ℕ → Fin K → ℝ, ∀ i k, h i k = if (k : ℕ) < i then p' k else p k :=
    ⟨fun i k => if (k : ℕ) < i then p' k else p k, fun _ _ => rfl⟩
  have hh : ∀ i k, 0 ≤ h i k ∧ h i k ≤ 1 := by
    intro i k
    rw [hdef]
    split_ifs
    · exact hp' k
    · exact hp k
  have h0 : h 0 = p := by funext k; simp [hdef]
  have hK : h K = p' := by funext k; simp [hdef, k.2]
  have tele : combAcc F p - combAcc F p' = ∑ i ∈ Finset.range K, (combAcc F (h i) - combAcc F (h (i + 1))) := by
    rw [Finset.sum_range_sub' (fun i => combAcc F (h i)), h0, hK]
  have step : ∀ i ∈ Finset.range K, |combAcc F (h i) - combAcc F (h (i + 1))| ≤
      (if hi : i < K then |p ⟨i, hi⟩ - p' ⟨i, hi⟩| else 0) := by
    intro i hi
    have hi' : i < K := Finset.mem_range.mp hi
    rw [dif_pos hi']
    have e1 : h i = Function.update (h i) ⟨i, hi'⟩ (p ⟨i, hi'⟩) := by
      funext k
      by_cases hk : k = ⟨i, hi'⟩
      · subst hk; simp [hdef]
      · rw [Function.update_of_ne hk]
    have e2 : h (i + 1) = Function.update (h i) ⟨i, hi'⟩ (p' ⟨i, hi'⟩) := by
      funext k
      by_cases hk : k = ⟨i, hi'⟩
      · subst hk; simp [hdef]
      · rw [Function.update_of_ne hk]
        have hne : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
        rw [hdef, hdef]
        by_cases hlt : (k : ℕ) < i
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ (k : ℕ) < i + 1 := by omega
          simp [hlt, this]
    have key := yx_combAcc_step F (h i) (hh i) ⟨i, hi'⟩ (p ⟨i, hi'⟩) (p' ⟨i, hi'⟩) (hp _) (hp' _)
    rw [← e1, ← e2] at key
    exact key
  rw [tele]
  calc |∑ i ∈ Finset.range K, (combAcc F (h i) - combAcc F (h (i + 1)))|
      ≤ ∑ i ∈ Finset.range K, |combAcc F (h i) - combAcc F (h (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range K, (if hi : i < K then |p ⟨i, hi⟩ - p' ⟨i, hi⟩| else 0) := Finset.sum_le_sum step
    _ = ∑ k : Fin K, |p k - p' k| := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < K then |p ⟨i, hi⟩ - p' ⟨i, hi⟩| else 0) K]
        apply Finset.sum_congr rfl
        intro k _
        simp

end GwPaper.Yw

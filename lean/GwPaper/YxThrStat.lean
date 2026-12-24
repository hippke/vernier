-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxCheb

/-!
# Yx: statistics of the threshold-OR combiner (package)

Blocks `s_g = {k < J R : k / R = g}` (`g < J`, `R` elements each). NULL: if every decision accepts with probability
`α` and `R α < T`, the combiner accepts with probability at most `J · R/(4 (T - Rα)²)` (union bound over the blocks,
Chebyshev per block, `α(1-α) ≤ 1/4`). ALTERNATIVE: if all decisions of one block `g` accept with probability `≥ τ` and
`T < R τ`, the combiner accepts with probability at least `1 - R/(4 (Rτ - T)²)`.

Proof plan.
* `yx_block_card`: the block is the image of `i ↦ ⟨g R + i, _⟩` on `range R` (`g < J`: `g R + i < J R`,
  `Nat.add_mul_div_left`-type `(g R + i)/R = g` for `i < R`); `Finset.card_image_of_injective` or `Finset.card_bij`.
* `yx_thr_block`: the same bijection between `(range R).filter (bext β (g R + ·))` and `s_g.filter β`
  (`bext` unfolds to `β ⟨g R + i, _⟩` since `g R + i < J R`).
* `yx_thr_null`: `[thrOr β] ≤ ∑_{g<J} [T ≤ N_{s_g}(β)]` (`decide` of a bounded existential: `Nat.decEq`/`Finset.exists`
  via `Finset.range J`; if some block passes, that summand is `1`; `Finset.single_le_sum`), with `yx_thr_block` to
  rewrite the count. Swap sums (`Finset.sum_comm`); each block term is `≤ (R α(1-α))/(T - Rα)²` by `yx_bern_upper`
  (`∑_{k∈s_g} α = R α`, `yx_block_card`; `Finset.sum_const`); `α(1-α) ≤ 1/4` (`nlinarith [sq_nonneg (α - 1/2)]`); unfold
  `yxCheb`; `Finset.sum_const`, `Finset.card_range`.
* `yx_thr_alt`: `[thrOr β] ≥ [T ≤ N_{s_g}(β)] = 1 - [N_{s_g}(β) < T]`; so `combAcc ≥ 1 - ∑_β w [N < T]`
  (`yx_bern_prod_sum`); `∑_{k∈s_g} p_k ≥ R τ > T` (`Finset.card_nsmul_le_sum`, `yx_block_card`); `yx_bern_lower` with
  `c = T`, variance `≤ R/4`, and `(∑ p - T)² ≥ (Rτ - T)²` (`pow_le_pow_left`, both sides positive); `div_le_div` lemmas.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yxts_w_nonneg {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (β : Fin K → Bool) :
    0 ≤ ∏ k, (if β k then p k else 1 - p k) := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact (hp k).1
  · linarith [(hp k).2]

private lemma yxts_blk (J R g : ℕ) (hg : g < J) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range R).filter (fun i => P (g * R + i))).card =
      ((Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g)).filter (fun k : Fin (J * R) => P (k : ℕ))).card := by
  have hlt : ∀ i, i < R → g * R + i < J * R := by
    intro i hi
    calc g * R + i < g * R + R := by omega
      _ = (g + 1) * R := by ring
      _ ≤ J * R := Nat.mul_le_mul_right R hg
  refine Finset.card_bij (fun i hi => (⟨g * R + i, hlt i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩ : Fin (J * R))) ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hiR := Finset.mem_range.mp hi'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hi'.2⟩
    show (g * R + i) / R = g
    have hR : 0 < R := by omega
    rw [Nat.mul_comm g R, Nat.mul_add_div hR, Nat.div_eq_of_lt hiR]; simp
  · intro a ha b hb h
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hR : 0 < R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; exact absurd k.2 (by simp)
      · exact h
    refine ⟨(k : ℕ) % R, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hR, ?_⟩
      have : g * R + (k : ℕ) % R = k := by
        have := Nat.div_add_mod (k : ℕ) R
        rw [hk.1] at this
        rw [Nat.mul_comm]; exact this
      rw [this]; exact hk.2
    · apply Fin.ext
      show g * R + (k : ℕ) % R = k
      have := Nat.div_add_mod (k : ℕ) R
      rw [hk.1] at this
      rw [Nat.mul_comm]; exact this

theorem yx_block_card (J R g : ℕ) (hg : g < J) :
    (Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g)).card = R := by
  have h := yxts_blk J R g hg (fun _ => True)
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range] at h
  simpa using h.symm

theorem yx_thr_block (J R : ℕ) (β : Fin (J * R) → Bool) (g : ℕ) (hg : g < J) :
    ((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card =
      ((Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g)).filter (fun k => β k = true)).card := by
  have h := yxts_blk J R g hg (fun i => bext β i = true)
  rw [h]
  congr 2
  funext k
  simp [bext, k.2]

private lemma yxts_var (J R g : ℕ) (hg : g < J) {α : ℝ} :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g), α * (1 - α) = R * (α * (1 - α)) := by
  rw [Finset.sum_const, yx_block_card J R g hg]; simp

theorem yx_thr_null (J R T : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hT : (R : ℝ) * α < T) :
    combAcc (thrOr J R T) (fun _ : Fin (J * R) => α) ≤ (J : ℝ) * yxCheb R (T - R * α) := by
  set p : Fin (J * R) → ℝ := fun _ => α with hpdef
  have hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1 := fun _ => ⟨h0, h1⟩
  have hblock : ∀ g, g < J → ∑ β : Fin (J * R) → Bool, (∏ k, (if β k then p k else 1 - p k)) *
      (if (T : ℝ) ≤ (((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card : ℝ)
        then (1 : ℝ) else 0) ≤ yxCheb R (T - R * α) := by
    intro g hg
    have hmean : ∑ k ∈ Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g), p k = R * α := by
      rw [Finset.sum_const, yx_block_card J R g hg]; simp [hpdef]
    have := yx_bern_upper p hp (Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g)) (c := T)
      (by rw [hmean]; exact hT)
    rw [hmean] at this
    have hv : ∑ k ∈ Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g), p k * (1 - p k) ≤ R / 4 := by
      simp only [hpdef]
      rw [yxts_var J R g hg]
      have : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith
    have hd : 0 < ((T : ℝ) - R * α) ^ 2 := by
      have : 0 < (T : ℝ) - R * α := by linarith
      positivity
    have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g), p k * (1 - p k)) /
        ((T : ℝ) - R * α) ^ 2 ≤ yxCheb R (T - R * α) := by
      unfold yxCheb
      calc _ ≤ ((R : ℝ) / 4) / ((T : ℝ) - R * α) ^ 2 := div_le_div_of_nonneg_right hv hd.le
        _ = _ := by field_simp
    refine le_trans (le_of_eq ?_) (this.trans h2)
    apply Finset.sum_congr rfl
    intro β _
    rw [yx_thr_block J R β g hg]
  unfold combAcc
  calc ∑ β : Fin (J * R) → Bool, (if thrOr J R T β then (1 : ℝ) else 0) * ∏ k, (if β k then p k else 1 - p k)
      ≤ ∑ β : Fin (J * R) → Bool, ∑ g ∈ Finset.range J, (∏ k, (if β k then p k else 1 - p k)) *
        (if (T : ℝ) ≤ (((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card : ℝ)
          then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro β _
        rw [← Finset.mul_sum, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (yxts_w_nonneg p hp β)
        by_cases h : thrOr J R T β = true
        · rw [if_pos h]
          have h' := of_decide_eq_true h
          obtain ⟨g, hg, hc⟩ := h'
          have hc' : (T : ℝ) ≤ (((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card : ℝ) := by
            exact_mod_cast hc
          calc (1 : ℝ) = (if (T : ℝ) ≤ (((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card : ℝ)
                then (1 : ℝ) else 0) := by rw [if_pos hc']
            _ ≤ _ := Finset.single_le_sum (f := fun g => (if (T : ℝ) ≤ (((Finset.range R).filter
                (fun i => bext β (g * R + i) = true)).card : ℝ) then (1 : ℝ) else 0))
                (fun g _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hg)
        · rw [if_neg h]
          exact Finset.sum_nonneg (fun g _ => by split_ifs <;> norm_num)
    _ = ∑ g ∈ Finset.range J, ∑ β : Fin (J * R) → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (if (T : ℝ) ≤ (((Finset.range R).filter (fun i => bext β (g * R + i) = true)).card : ℝ)
          then (1 : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ g ∈ Finset.range J, yxCheb R (T - R * α) :=
        Finset.sum_le_sum (fun g hg => hblock g (Finset.mem_range.mp hg))
    _ = (J : ℝ) * yxCheb R (T - R * α) := by simp

theorem yx_thr_alt (J R T : ℕ) (p : Fin (J * R) → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (g : ℕ) (hg : g < J) {τ : ℝ}
    (hτ : ∀ k : Fin (J * R), (k : ℕ) / R = g → τ ≤ p k) (hT : (T : ℝ) < R * τ) :
    1 - yxCheb R (R * τ - T) ≤ combAcc (thrOr J R T) p := by
  set s := Finset.univ.filter (fun k : Fin (J * R) => (k : ℕ) / R = g) with hs
  have hmean : (R : ℝ) * τ ≤ ∑ k ∈ s, p k := by
    have := Finset.card_nsmul_le_sum s p τ (fun k hk => hτ k (Finset.mem_filter.mp hk).2)
    rw [hs, yx_block_card J R g hg] at this
    simpa using this
  have hlow := yx_bern_lower p hp s (c := T) (by linarith)
  have hv : ∑ k ∈ s, p k * (1 - p k) ≤ R / 4 := by
    calc ∑ k ∈ s, p k * (1 - p k) ≤ ∑ k ∈ s, (1 / 4 : ℝ) :=
          Finset.sum_le_sum (fun k _ => by nlinarith [sq_nonneg (p k - 1 / 2)])
      _ = R / 4 := by rw [Finset.sum_const, hs, yx_block_card J R g hg]; simp; ring
  have hd : 0 < ((R : ℝ) * τ - T) ^ 2 := by
    have : 0 < (R : ℝ) * τ - T := by linarith
    positivity
  have hd2 : ((R : ℝ) * τ - T) ^ 2 ≤ (∑ k ∈ s, p k - T) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (∑ k ∈ s, p k * (1 - p k)) / (∑ k ∈ s, p k - T) ^ 2 ≤ yxCheb R (R * τ - T) := by
    unfold yxCheb
    calc _ ≤ ((R : ℝ) / 4) / ((∑ k ∈ s, p k - T) ^ 2) :=
          div_le_div_of_nonneg_right hv (hd.trans_le hd2).le
      _ ≤ ((R : ℝ) / 4) / (((R : ℝ) * τ - T) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hd hd2
      _ = _ := by field_simp
  have hlow' := hlow.trans h2
  unfold combAcc
  have hone := yx_bern_prod_sum p
  calc 1 - yxCheb R (R * τ - T)
      ≤ 1 - ∑ β : Fin (J * R) → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (if (((s.filter (fun k => β k = true)).card : ℕ) : ℝ) < T then (1 : ℝ) else 0) := by linarith
    _ = ∑ β : Fin (J * R) → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (1 - (if (((s.filter (fun k => β k = true)).card : ℕ) : ℝ) < T then (1 : ℝ) else 0)) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [hone]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro β _
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (yxts_w_nonneg p hp β)
        by_cases h : (((s.filter (fun k => β k = true)).card : ℕ) : ℝ) < T
        · rw [if_pos h]; simp only [sub_self]; split_ifs <;> norm_num
        · rw [if_neg h]
          have hc : T ≤ (s.filter (fun k => β k = true)).card := by
            have := not_lt.mp h
            exact_mod_cast this
          rw [← yx_thr_block J R β g hg] at hc
          have : thrOr J R T β = true := by
            apply decide_eq_true
            exact ⟨g, hg, hc⟩
          rw [this]; simp

end GwPaper.Yw

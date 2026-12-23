-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs
import GwExponent.Streaming.ChirpLambda
import GwExponent.Streaming.Truncate

/-!
# Chirp means with a central window and an extra set switched off (package `RereadChirpZero`)

Source: REREAD.md Lemma F remark ("every estimate is monotone under zeroing further coordinates, since
‖D E[μμᵀ] D‖ ≤ ‖E[μμᵀ]‖ for a coordinate projection D") and Thm 2 Step 1 ("TV(P_θ^C, P_θ) ≤ (∑_{j∈C} μ_j²)^{1/2}");
PIPE2.md Thm 2.1 (revealed set `R`, cost `∑_{j∈R} E μ_j²`).

Statements (`n = m³`, `β² = h²/n`).
* `zeroMean_of_mem`: `zeroMean` vanishes on `C`.
* `sq_zeroMean_le`: `zeroMean² ≤ h²/n`; `abs_zeroMean_le`: `|zeroMean| ≤ 1/2` when `h²/n ≤ 1/4`.
* `zeroMean_lambda`: the operator-norm bound of `Streaming.chirp_lambda` holds for `zeroMean` with the same
  `Λ = 300 (h²/n)/w²`.
* `chirp_zero_close`: for `f ∈ [0,1]`:
  `|mixExpect (chirpMean m h) f - mixExpect (zeroMean m h w C) f| ≤ √((|C| + 2 (2 n w + 1)) h²/n)`.

Proof plan.
* `sq_zeroMean_le`, `abs_zeroMean_le`: unfold, `split_ifs`; copy the private `sq_truncMean_le`, `abs_truncMean_le`,
  `sq_chirpMean_le` of `Streaming/Main.lean` (l. 198-260).
* `zeroMean_lambda`: `∑_j zeroMean θ j * a j = ∑_j truncMean θ j * a' j` with `a' j = if j ∈ C then 0 else a j`
  (`Finset.sum_congr`, `split_ifs`); apply `chirp_lambda` to `a'` and `∑ a'² ≤ ∑ a²` (`Finset.sum_le_sum`,
  `sq_nonneg`), times `Λ ≥ 0`.
* `chirp_zero_close`: let `Z = C ∪ univ.filter (fun j => |ctime m j.1| < w)`. For each `θ`, `trunc_tv (chirpMean θ)`
  with `Z`; the truncated means equal `zeroMean` (`funext`, `Finset.mem_union`, `truncMean`, `split_ifs`). The
  retained mass: `∑_{j∈Z} μ² ≤ ∑_{j∈C} μ² + ∑_{central} μ² ≤ |C| β² + 2 (2nw+1) β²` (`Finset.sum_union_inter` or
  `Finset.sum_le_sum_of_subset`-style bound `∑_{A∪B} ≤ ∑_A + ∑_B` for nonnegative terms; `sq_chirpMean_le`;
  the central count is the private `card_ctime_le`/`sum_retained_le` of `Streaming/Main.lean`, copy them). Average
  over `θ` as in the private `mix_trunc_close` (`Finset.abs_sum_le_sum_abs`, `Finset.sum_const`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Helpers (copies of the private lemmas of `Streaming/Main.lean`, under new names) -/

/-- The retained times `|t_l| < w` form a set of at most `2nw + 1` indices (`n = m³`). -/
private lemma rzc_card_ctime_le (m : ℕ) (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    ((univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w)).card : ℝ) ≤
      2 * ((m : ℝ) ^ 3 * w) + 1 := by
  classical
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hSdef
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (m : ℝ) ^ 3 * w := by positivity
    linarith
  · set a := S.min' hne with ha
    set b := S.max' hne with hb
    have hmemA : a ∈ S := S.min'_mem hne
    have hmemB : b ∈ S := S.max'_mem hne
    have hab : a ≤ b := S.min'_le b hmemB
    have hsub : S ⊆ Finset.Icc a b := fun l hl =>
      Finset.mem_Icc.2 ⟨S.min'_le l hl, S.le_max' l hl⟩
    have hc1 : S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
    have hc2 : (Finset.Icc a b).card = b.val + 1 - a.val := by
      simp [Fin.card_Icc]
    have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.1 hab
    have hA : |ctime m a| < w := by
      have := hmemA
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hB : |ctime m b| < w := by
      have := hmemB
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hdiff : ctime m b - ctime m a = ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 := by
      unfold ctime
      field_simp
      ring
    have hlt : ((b.val : ℝ) - a.val) < 2 * w * (m : ℝ) ^ 3 := by
      have h1 := abs_lt.1 hA
      have h2 := abs_lt.1 hB
      have h3 : ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 < 2 * w := by
        rw [← hdiff]; linarith
      rw [div_lt_iff₀ hn] at h3
      linarith
    have hcast : ((b.val + 1 - a.val : ℕ) : ℝ) = (b.val : ℝ) - a.val + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    have hS : (S.card : ℝ) ≤ (b.val : ℝ) - a.val + 1 := by
      rw [← hcast, ← hc2]
      exact_mod_cast hc1
    nlinarith [hS, hlt]

/-- Each sign mean has square at most `h²/n`. -/
private lemma rzc_sq_chirpMean_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) :
    chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold chirpMean
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [mul_pow, div_pow, Real.sq_sqrt hn]
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  split_ifs
  · exact mul_le_of_le_one_right hnn (Real.cos_sq_le_one _)
  · exact mul_le_of_le_one_right hnn (Real.sin_sq_le_one _)

/-- The retained coordinates `|t| < w` carry at most `2 (2nw + 1) h²/n` of squared mean. -/
private lemma rzc_sum_retained_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (θ : Label m) :
    ∑ j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w), chirpMean m h θ j ^ 2 ≤
      2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) := by
  classical
  set Z := univ.filter (fun j : CIdx m => |ctime m j.1| < w) with hZ
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hS
  have hsub : Z ⊆ S ×ˢ (univ : Finset (Fin 2)) := by
    intro j hj
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_product, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj, trivial⟩
  have hZcard : (Z.card : ℝ) ≤ 2 * S.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast (by omega : Z.card ≤ 2 * S.card)
  have hS' := rzc_card_ctime_le m hm hw
  have hsum : ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ ∑ j ∈ Z, h ^ 2 / (m : ℝ) ^ 3 :=
    Finset.sum_le_sum (fun j _ => rzc_sq_chirpMean_le m h θ j)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    positivity
  calc ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ (Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := hsum
    _ ≤ (2 * (2 * ((m : ℝ) ^ 3 * w) + 1)) * (h ^ 2 / (m : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        linarith

/-- Sign means are at most `1/2` in modulus once `h²/n ≤ 1/4`. -/
private lemma rzc_abs_chirpMean_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |chirpMean m h θ j| ≤ 1 / 2 := by
  have h1 := rzc_sq_chirpMean_le m h θ j
  nlinarith [sq_abs (chirpMean m h θ j), abs_nonneg (chirpMean m h θ j)]

/-- Truncated means have square at most `h²/n`. -/
private lemma rzc_sq_truncMean_le (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m) :
    truncMean m h w θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold truncMean
  split_ifs
  · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    positivity
  · exact rzc_sq_chirpMean_le _ _ _ _

/-- Truncated means have modulus at most `1/2` once `h²/n ≤ 1/4`. -/
private lemma rzc_abs_truncMean_le (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |truncMean m h w θ j| ≤ 1 / 2 := by
  unfold truncMean
  split_ifs
  · norm_num
  · exact rzc_abs_chirpMean_le m h θ j hβ

/-- Subadditivity of a sum of nonnegative terms over a union. -/
private lemma rzc_sum_union_le {ι : Type*} [DecidableEq ι] (A B : Finset ι) (g : ι → ℝ)
    (hg : ∀ j, 0 ≤ g j) : ∑ j ∈ A ∪ B, g j ≤ ∑ j ∈ A, g j + ∑ j ∈ B, g j := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have h2 : 0 ≤ ∑ j ∈ A ∩ B, g j := Finset.sum_nonneg (fun j _ => hg j)
  linarith

/-- Averaging over labels: a pointwise bound `c` on the label-wise TV-type differences gives the
same bound for the mixtures. -/
private lemma rzc_mix_abs_le {Θ ι : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι] (μ ν : Θ → ι → ℝ)
    (f : (ι → Bool) → ℝ) {c : ℝ} (hΘ : 0 < Fintype.card Θ)
    (hpt : ∀ θ, |expect (prodLaw (μ θ)) f - expect (prodLaw (ν θ)) f| ≤ c) :
    |mixExpect μ f - mixExpect ν f| ≤ c := by
  have hcard : (0 : ℝ) < (Fintype.card Θ : ℝ) := by exact_mod_cast hΘ
  unfold mixExpect
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard,
    div_le_iff₀ hcard]
  calc |∑ θ, (expect (prodLaw (μ θ)) f - expect (prodLaw (ν θ)) f)|
      ≤ ∑ θ, |expect (prodLaw (μ θ)) f - expect (prodLaw (ν θ)) f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _θ : Θ, c := Finset.sum_le_sum (fun θ _ => hpt θ)
    _ = c * (Fintype.card Θ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-! ### The statements -/

theorem zeroMean_of_mem (m : ℕ) (h w : ℝ) (C : Finset (CIdx m)) (θ : Label m) {j : CIdx m} (hj : j ∈ C) :
    zeroMean m h w C θ j = 0 := by
  unfold zeroMean
  simp [hj]

theorem sq_zeroMean_le (m : ℕ) (h w : ℝ) (C : Finset (CIdx m)) (θ : Label m) (j : CIdx m) :
    zeroMean m h w C θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold zeroMean
  split_ifs
  · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    positivity
  · exact rzc_sq_truncMean_le m h w θ j

theorem abs_zeroMean_le (m : ℕ) (h w : ℝ) (C : Finset (CIdx m)) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |zeroMean m h w C θ j| ≤ 1 / 2 := by
  unfold zeroMean
  split_ifs
  · norm_num
  · exact rzc_abs_truncMean_le m h w θ j hβ

theorem zeroMean_lambda (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2)
    (C : Finset (CIdx m)) (a : CIdx m → ℝ) :
    (∑ θ, (∑ j, zeroMean m h w C θ j * a j) ^ 2) / Fintype.card (Label m) ≤
      300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 * ∑ j, a j ^ 2 := by
  obtain ⟨a', ha'⟩ : ∃ a' : CIdx m → ℝ, ∀ j, a' j = if j ∈ C then 0 else a j :=
    ⟨fun j => if j ∈ C then 0 else a j, fun j => rfl⟩
  have hkey : ∀ θ : Label m,
      (∑ j, zeroMean m h w C θ j * a j) = ∑ j, truncMean m h w θ j * a' j := by
    intro θ
    apply Finset.sum_congr rfl
    intro j _
    rw [ha' j]
    unfold zeroMean
    by_cases hj : j ∈ C <;> simp [hj]
  have hsum : ∑ θ, (∑ j, zeroMean m h w C θ j * a j) ^ 2 =
      ∑ θ, (∑ j, truncMean m h w θ j * a' j) ^ 2 :=
    Finset.sum_congr rfl (fun θ _ => by rw [hkey θ])
  have hsq : ∑ j, a' j ^ 2 ≤ ∑ j, a j ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ C <;> simp [ha' j, hj, sq_nonneg]
  have hL := chirp_lambda m hm h hw hw1 a'
  have hC : (0 : ℝ) ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 := by positivity
  rw [hsum]
  calc _ ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 * ∑ j, a' j ^ 2 := hL
    _ ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 * ∑ j, a j ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hC

theorem chirp_zero_close (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) {w : ℝ}
    (hw : 0 < w) (C : Finset (CIdx m)) (f : (CIdx m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |mixExpect (chirpMean m h) f - mixExpect (zeroMean m h w C) f| ≤
      Real.sqrt (((C.card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * w) + 1)) * (h ^ 2 / (m : ℝ) ^ 3)) := by
  -- the zeroed coordinates `Z = C ∪ {|t| < w}`; the zeroed means are exactly `prodLaw` with `Z` switched off
  have hfun : ∀ θ : Label m, (fun j => if j ∈ C ∪ univ.filter (fun j : CIdx m => |ctime m j.1| < w)
      then 0 else chirpMean m h θ j) = zeroMean m h w C θ := by
    intro θ
    funext j
    unfold zeroMean truncMean
    by_cases hC : j ∈ C <;> by_cases hw' : |ctime m j.1| < w <;>
      simp [hC, hw', Finset.mem_union, Finset.mem_filter]
  -- retained squared mass
  have hX : ∀ θ : Label m,
      ∑ j ∈ C ∪ univ.filter (fun j : CIdx m => |ctime m j.1| < w), chirpMean m h θ j ^ 2 ≤
        ((C.card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * w) + 1)) * (h ^ 2 / (m : ℝ) ^ 3) := by
    intro θ
    have hU := rzc_sum_union_le C (univ.filter (fun j : CIdx m => |ctime m j.1| < w))
      (fun j => chirpMean m h θ j ^ 2) (fun j => sq_nonneg _)
    have hC : ∑ j ∈ C, chirpMean m h θ j ^ 2 ≤ (C.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
      have := Finset.sum_le_sum (fun j (_ : j ∈ C) => rzc_sq_chirpMean_le m h θ j)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hS := rzc_sum_retained_le m hm h hw θ
    have e : ((C.card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * w) + 1)) * (h ^ 2 / (m : ℝ) ^ 3) =
        (C.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) +
          2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) := by ring
    rw [e]
    linarith
  -- one label: trunc_tv with `Z`, then identify the truncated means
  have hpt : ∀ θ : Label m,
      |expect (prodLaw (chirpMean m h θ)) f - expect (prodLaw (zeroMean m h w C θ)) f| ≤
        Real.sqrt (((C.card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * w) + 1)) * (h ^ 2 / (m : ℝ) ^ 3)) := by
    intro θ
    have htv := trunc_tv (chirpMean m h θ) (fun j => rzc_abs_chirpMean_le m h θ j hβ)
      (C ∪ univ.filter (fun j : CIdx m => |ctime m j.1| < w)) f hf
    rw [hfun θ] at htv
    exact htv.trans (Real.sqrt_le_sqrt (hX θ))
  have hΘ : 0 < Fintype.card (Label m) := by
    have : Nonempty (Label m) :=
      ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) _⟩, ⟨0, pow_pos (by omega) _⟩)⟩
    exact Fintype.card_pos
  exact rzc_mix_abs_le _ _ f hΘ hpt

end GwExponent.Algebra

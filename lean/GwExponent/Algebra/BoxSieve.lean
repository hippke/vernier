-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BoxKernel
import GwExponent.Algebra.BoxDiag

/-!
# Large sieve with a box count in three dimensions (package `BoxSieve`)

If every box `z + ∏_d [0, 1/M_d)` on the torus contains at most `B` of the points `y_s` (with multiplicity),
then `∑_θ |∑_s c_s e(θ·y_s)|² ≤ 729 B (∏_d M_d) ‖c‖²`.

Source: ORDERED.md sect. 1 ("By the box count, the absolute row sums of the majorizing Gram matrix are O(n⁶)");
LOWER.md Lemma 1.4 ("ORDERED's Fejér majorant and Schur test").

Proof plan.
1. `box_diag_expand`, then the symmetric AM-GM / Schur step
   `∑_{s,s'} |c_s||c_{s'}| K(s,s') ≤ ∑_s |c_s|² ∑_{s'} K(s,s')` for symmetric `K ≥ 0`
   (`fejer_neg`, copy `amgm_sym` of `Streaming/LargeSieve.lean`).
2. Row sum for fixed `s`: assign each `s'` its box index `b_d = ⌊M_d fract(y_{s',d} - y_{s,d})⌋₊ ∈ [0, M_d)`
   (`Nat.floor_lt`, `Int.fract_lt_one`); `fejer_le_kerB` bounds the kernel by `∏_d kerB M_d b_d`;
   `Finset.sum_fiberwise_of_maps_to` over `b ∈ ∏ range M_d`.
3. Box `b` relative to `y_s` is the box `z = y_s + b/M` of the hypothesis:
   `fract(y' - y_s) ∈ [b/M, (b+1)/M) ⇔ fract(y' - z) < 1/M` (`Int.fract_sub_...`, `Int.fract_eq_iff`).
   So the row sum is `≤ B ∏_d ∑_{b<M_d} kerB ≤ B ∏_d 9 M_d²` (`sum_kerB_le`, `Finset.prod_univ_sum`).
4. Divide by `∏ M_d > 0`: `729 B ∏ M_d ‖c‖²`.
-/

open Finset

namespace GwExponent.Algebra

/-- Symmetric AM-GM (Schur) step: `∑_{s,s'} a_s a_{s'} g_{s,s'} ≤ ∑_s a_s² ∑_{s'} g_{s,s'}` for symmetric
`g ≥ 0` (copy of `amgm_sym` of `Streaming/LargeSieve.lean`, for a `Fintype` index). -/
private lemma box_amgm_sym {S : Type*} [Fintype S] (a : S → ℝ) (g : S → S → ℝ)
    (hg : ∀ s s', g s s' = g s' s) (hg0 : ∀ s s', 0 ≤ g s s') :
    ∑ s, ∑ s', a s * a s' * g s s' ≤ ∑ s, a s ^ 2 * ∑ s', g s s' := by
  have h1 : ∑ s, ∑ s', a s * a s' * g s s' ≤
      ∑ s, ∑ s', (a s ^ 2 * g s s' + a s' ^ 2 * g s s') / 2 :=
    sum_le_sum fun s _ => sum_le_sum fun s' _ => by
      have h := mul_le_mul_of_nonneg_right
        (show a s * a s' ≤ (a s ^ 2 + a s' ^ 2) / 2 by nlinarith [sq_nonneg (a s - a s')])
        (hg0 s s')
      linarith
  have h2 : ∑ s, ∑ s', a s' ^ 2 * g s s' = ∑ s, ∑ s', a s ^ 2 * g s s' := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    rw [hg]
  have h3 : ∑ s, ∑ s', (a s ^ 2 * g s s' + a s' ^ 2 * g s s') / 2 =
      ∑ s, ∑ s', a s ^ 2 * g s s' := by
    have e : ∑ s, ∑ s', (a s ^ 2 * g s s' + a s' ^ 2 * g s s') / 2 =
        (∑ s, ∑ s', a s ^ 2 * g s s' + ∑ s, ∑ s', a s' ^ 2 * g s s') / 2 := by
      rw [← sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_add_distrib, Finset.sum_div]
    rw [e, h2]
    ring
  have h4 : ∑ s, a s ^ 2 * ∑ s', g s s' = ∑ s, ∑ s', a s ^ 2 * g s s' :=
    sum_congr rfl fun s _ => mul_sum _ _ _
  rw [h4]
  linarith

/-- The kernel is symmetric under exchanging the two points. -/
private lemma box_prod_fejer_symm {S : Type*} (M : Fin 3 → ℕ) (y : S → Fin 3 → ℝ) (s s' : S) :
    ∏ d, fejer (M d) (y s d - y s' d) = ∏ d, fejer (M d) (y s' d - y s d) :=
  prod_congr rfl fun d _ => by
    rw [show y s d - y s' d = -(y s' d - y s d) by ring, fejer_neg]

/-- Fractional-part identity for the box index: if `⌊M fract u⌋₊ = b` then `fract (u - b/M) < 1/M`. -/
private lemma box_fract_sub_lt (M : ℕ) (hM : 1 ≤ M) (u : ℝ) (b : ℕ)
    (hb : ⌊(M : ℝ) * Int.fract u⌋₊ = b) :
    Int.fract (u - (b : ℝ) / (M : ℝ)) < 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hfM : (0 : ℝ) ≤ (M : ℝ) * Int.fract u := mul_nonneg hMpos.le (Int.fract_nonneg u)
  have hlow : (b : ℝ) ≤ (M : ℝ) * Int.fract u := by
    have h := Nat.floor_le hfM
    rw [hb] at h
    exact h
  have hup : (M : ℝ) * Int.fract u < (b : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((M : ℝ) * Int.fract u)
    rw [hb] at h
    exact h
  -- the shifted fractional part is `fract u - b/M` itself, which lies in `[0, 1/M)`
  have e : Int.fract u - (b : ℝ) / (M : ℝ) = ((M : ℝ) * Int.fract u - b) / (M : ℝ) := by
    field_simp
  have hx0 : 0 ≤ Int.fract u - (b : ℝ) / (M : ℝ) := by
    rw [e]
    exact div_nonneg (by linarith) hMpos.le
  have hx1 : Int.fract u - (b : ℝ) / (M : ℝ) < 1 / (M : ℝ) := by
    rw [e, div_lt_div_iff_of_pos_right hMpos]
    linarith
  have hx2 : Int.fract u - (b : ℝ) / (M : ℝ) < 1 := by
    have : (1 : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]
      exact_mod_cast hM
    linarith [Int.fract_lt_one u]
  have hfr : Int.fract (u - (b : ℝ) / (M : ℝ)) = Int.fract u - (b : ℝ) / (M : ℝ) := by
    have hsplit : u - (b : ℝ) / (M : ℝ) = (Int.fract u - (b : ℝ) / (M : ℝ)) + (⌊u⌋ : ℝ) := by
      unfold Int.fract
      ring
    rw [hsplit, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨hx0, hx2⟩
  rw [hfr]
  exact hx1

theorem box_sieve {S : Type*} [Fintype S] (M : Fin 3 → ℕ) (hM : ∀ d, 1 ≤ M d) (y : S → Fin 3 → ℝ)
    (B : ℝ)
    (hB : ∀ z : Fin 3 → ℝ,
      (((univ : Finset S).filter (fun s => ∀ d, Int.fract (y s d - z d) < 1 / (M d : ℝ))).card : ℝ) ≤ B)
    (c : S → ℂ) :
    ∑ θ : PLabel M, ‖∑ s, c s * cexp (pdot θ (y s))‖ ^ 2 ≤
      729 * B * (∏ d, (M d : ℝ)) * ∑ s, ‖c s‖ ^ 2 := by
  have hMpos : ∀ d, (0 : ℝ) < M d := fun d => by exact_mod_cast (show 0 < M d by have := hM d; omega)
  have hPpos : (0 : ℝ) < ∏ d, (M d : ℝ) := prod_pos fun d _ => hMpos d
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hB fun _ => 0)
  -- box index of `y s'` relative to the base point `y s`, coordinatewise
  obtain ⟨g, hg⟩ : ∃ g : S → S → Fin 3 → ℕ, ∀ s s' d,
      g s s' d = ⌊(M d : ℝ) * Int.fract (y s' d - y s d)⌋₊ := ⟨fun s s' d => _, fun _ _ _ => rfl⟩
  -- row sums of the Fejér product kernel: `∑_{s'} K(s,s') ≤ B ∏_d 9 M_d²`
  have hrow : ∀ s : S, ∑ s', ∏ d, fejer (M d) (y s d - y s' d) ≤ B * ∏ d, (9 * (M d : ℝ) ^ 2) := by
    intro s
    have hgT : ∀ s', g s s' ∈ Fintype.piFinset (fun d => range (M d)) := by
      intro s'
      rw [Fintype.mem_piFinset]
      intro d
      rw [mem_range, hg]
      refine (Nat.floor_lt (mul_nonneg (hMpos d).le (Int.fract_nonneg _))).2 ?_
      exact mul_lt_of_lt_one_right (hMpos d) (Int.fract_lt_one _)
    have hK_le : ∀ s', ∏ d, fejer (M d) (y s d - y s' d) ≤ ∏ d, kerB (M d) (g s s' d) := by
      intro s'
      rw [box_prod_fejer_symm]
      refine prod_le_prod₀ (fun d _ => fejer_nonneg _ _) fun d _ => ?_
      rw [hg]
      exact fejer_le_kerB (M d) (hM d) _
    -- the fibre of the box index `b` is contained in the box `z = y s + b/M` of the hypothesis
    have hfib : ∀ b ∈ Fintype.piFinset (fun d => range (M d)),
        ((univ.filter (fun s' => g s s' = b)).card : ℝ) ≤ B := by
      intro b _
      have hsub : univ.filter (fun s' => g s s' = b) ⊆
          univ.filter (fun s' => ∀ d, Int.fract (y s' d - (y s d + (b d : ℝ) / (M d : ℝ))) < 1 / (M d : ℝ)) := by
        intro s' hs'
        rw [mem_filter] at hs' ⊢
        refine ⟨mem_univ _, fun d => ?_⟩
        have hd : ⌊(M d : ℝ) * Int.fract (y s' d - y s d)⌋₊ = b d := by
          rw [← hg]
          exact congrFun hs'.2 d
        have e : y s' d - (y s d + (b d : ℝ) / (M d : ℝ)) = (y s' d - y s d) - (b d : ℝ) / (M d : ℝ) := by
          ring
        rw [e]
        exact box_fract_sub_lt (M d) (hM d) _ (b d) hd
      have hc := Finset.card_le_card hsub
      exact le_trans (by exact_mod_cast hc) (hB _)
    -- fibre decomposition over the box labels
    have hfiber : ∑ s', ∏ d, kerB (M d) (g s s' d) =
        ∑ b ∈ Fintype.piFinset (fun d => range (M d)),
          ((univ.filter (fun s' => g s s' = b)).card : ℝ) * ∏ d, kerB (M d) (b d) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun s' _ => hgT s') (fun s' => ∏ d, kerB (M d) (g s s' d))]
      refine sum_congr rfl fun b _ => ?_
      have hc : ∀ s' ∈ univ.filter (fun s' => g s s' = b),
          ∏ d, kerB (M d) (g s s' d) = ∏ d, kerB (M d) (b d) :=
        fun s' hs' => by rw [(mem_filter.1 hs').2]
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
    have hbox : ∑ b ∈ Fintype.piFinset (fun d => range (M d)), ∏ d, kerB (M d) (b d) ≤
        ∏ d, (9 * (M d : ℝ) ^ 2) := by
      rw [← Finset.prod_univ_sum]
      refine prod_le_prod₀ (fun d _ => sum_nonneg fun b _ => kerB_nonneg _ _) fun d _ => ?_
      have := sum_kerB_le (M d) (hM d)
      linarith
    calc ∑ s', ∏ d, fejer (M d) (y s d - y s' d)
        ≤ ∑ s', ∏ d, kerB (M d) (g s s' d) := sum_le_sum fun s' _ => hK_le s'
      _ = ∑ b ∈ Fintype.piFinset (fun d => range (M d)),
            ((univ.filter (fun s' => g s s' = b)).card : ℝ) * ∏ d, kerB (M d) (b d) := hfiber
      _ ≤ ∑ b ∈ Fintype.piFinset (fun d => range (M d)), B * ∏ d, kerB (M d) (b d) :=
          sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hfib b hb)
            (prod_nonneg fun d _ => kerB_nonneg _ _)
      _ = B * ∑ b ∈ Fintype.piFinset (fun d => range (M d)), ∏ d, kerB (M d) (b d) := by
          rw [mul_sum]
      _ ≤ B * ∏ d, (9 * (M d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbox hB0
  -- main estimate
  have hsymm : ∀ s s', ∏ d, fejer (M d) (y s d - y s' d) = ∏ d, fejer (M d) (y s' d - y s d) :=
    fun s s' => box_prod_fejer_symm M y s s'
  have hnonneg : ∀ s s', 0 ≤ ∏ d, fejer (M d) (y s d - y s' d) :=
    fun s s' => prod_nonneg fun d _ => fejer_nonneg _ _
  have h1 := box_diag_expand M y c
  have h2 : ∑ s, ∑ s', ‖c s‖ * ‖c s'‖ * ∏ d, fejer (M d) (y s d - y s' d) ≤
      ∑ s, ‖c s‖ ^ 2 * ∑ s', ∏ d, fejer (M d) (y s d - y s' d) :=
    box_amgm_sym (fun s => ‖c s‖) (fun s s' => ∏ d, fejer (M d) (y s d - y s' d)) hsymm hnonneg
  have h3 : ∑ s, ‖c s‖ ^ 2 * ∑ s', ∏ d, fejer (M d) (y s d - y s' d) ≤
      ∑ s, ‖c s‖ ^ 2 * (B * ∏ d, (9 * (M d : ℝ) ^ 2)) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrow s) (sq_nonneg _)
  have hP : ∏ d, (9 * (M d : ℝ) ^ 2) = 729 * (∏ d, (M d : ℝ)) ^ 2 := by
    simp only [Fin.prod_univ_three]
    ring
  rw [← sum_mul, hP] at h3
  have hmain : (∏ d, (M d : ℝ)) * ∑ θ : PLabel M, ‖∑ s, c s * cexp (pdot θ (y s))‖ ^ 2 ≤
      (∏ d, (M d : ℝ)) * (729 * B * (∏ d, (M d : ℝ)) * ∑ s, ‖c s‖ ^ 2) :=
    le_trans h1 (le_trans h2 (le_trans h3 (le_of_eq (by ring))))
  exact le_of_mul_le_mul_left hmain hPpos

end GwExponent.Algebra

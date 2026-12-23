-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Tq
import GwExponent.Algebra.Box8Split
import GwExponent.Algebra.Box8Triple
import GwExponent.Algebra.Box8TripleChirp
import GwExponent.Algebra.Box8Proj

/-!
# Box8 (part C): the fibre over fixed "others" is a triple count

Difficulty: medium.

Statement: for `m ≥ 1`, `n = m³`, fixed others `x : Fin 5 → ℕ`, the tuples of `tset8 n e c (wch m) p i j`
with `l ∘ oth p = x` number at most `Ktri n⁴/(4^i 2^j)`.

Plan. If `p = 0` or `p = 7` the set is empty (`pdist_zero_seven` contradicts `2^j ≤ pdist l p`).
Otherwise let `T l = ![tq n (l 0), tq n (l 7), tq n (l p)]` and `P` = image of the fibre under `T`.
* `T` is injective on the fibre (`eq_of_split`, `tq_injective`, `Matrix.cons_val_*`), so
  `card fibre = card P` (`Finset.card_image_of_injOn`).
* Apply `triple_count` with `ε = ![e 0, e 7, e p]`, `h = 1/n`, `ρ = 2^i/n`, `η = 2^j/n`,
  `w = wch m` (`wch m d ≥ 0`), corner `c' d = c d - ∑_s esgn (e (oth p s)) tq n (x s)^(d+1)`:
  - separation: distinct images differ in some coordinate, `tq_sep`;
  - bounds: `abs_tq_le` (entries `< n`);
  - order: sorted `l` with `l 0 + 2^j ≤ l p`, `l p + 2^j ≤ l 7`, `l 0 + 2^i ≤ l 7` (from `Typ8`,
    `pdist`, `min`) and `tq_sub` (`(a - b)/n` with `Nat.cast_sub`/`Nat.cast_le`);
  - box: `mom8_split` (the five others are `x`), `inBox` shifted by the constant.
* Conclude with `tripleBound_chirp`.
-/

open Finset

namespace GwExponent.Algebra

/-- The triple of grid times at the extremes `0`, `7` and the pivot `p`. -/
private noncomputable def trip (n : ℕ) (p : Fin 8) (l : Fin 8 → ℕ) : Fin 3 → ℝ :=
  ![tq n (l 0), tq n (l 7), tq n (l p)]

/-- Signs of the triple: the signs of the positions `0`, `7`, `p`. -/
private def tripSgn (e : Fin 8 → Bool) (p : Fin 8) : Fin 3 → Bool := ![e 0, e 7, e p]

/-- Contribution of the five fixed "others" to the moments (the fibre parameter `x`). -/
private noncomputable def others (n : ℕ) (e : Fin 8 → Bool) (p : Fin 8) (x : Fin 5 → ℕ) :
    Fin 3 → ℝ :=
  fun d => ∑ s : Fin 5, esgn (e (oth p s)) * tq n (x s) ^ ((d : ℕ) + 1)

/-- Shift by `k/n` of a grid time: `a + k ≤ b` (real `k`) gives `tq a + k/n ≤ tq b`. -/
private lemma tq_add_le (n a b : ℕ) (k : ℝ) (hn : 0 < n) (h : (a : ℝ) + k ≤ b) :
    tq n a + k / n ≤ tq n b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := tq_sub n b a hn
  have hk : k / n ≤ ((b : ℝ) - a) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
  linarith

/-- Grid times closer than `1/n` have equal indices. -/
private lemma tq_eq_of_close (n a b : ℕ) (hn : 0 < n) (h : |tq n a - tq n b| < 1 / (n : ℝ)) :
    a = b := by
  by_contra hab
  exact absurd (tq_sep n a b hn hab) (not_le.2 h)

/-- Membership in `tset8` unpacked into its four conditions. -/
private lemma mem_tset8_facts {n : ℕ} {e : Fin 8 → Bool} {c w : Fin 3 → ℝ} {p : Fin 8} {i j : ℕ}
    {l : Fin 8 → ℕ} (hl : l ∈ tset8 n e c w p i j) :
    (∀ k, l k < n) ∧ Sorted8 l ∧ inBox c w (mom8 n e l) ∧ Typ8 p i j l := by
  unfold tset8 grid8 at hl
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl
  exact hl

/-- If the pivot is an endpoint (`p = 0` or `p = 7`), the fibre is empty since `pdist l p = 0 < 2^j`. -/
private lemma fiber_card_pivot_end (m : ℕ) (e : Fin 8 → Bool) (c : Fin 3 → ℝ) (p : Fin 8)
    (hp : p = 0 ∨ p = 7) (i j : ℕ) (x : Fin 5 → ℕ) :
    ((tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = x).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl _
  have hT := (mem_tset8_facts hl).2.2.2
  have hj : 2 ^ j ≤ pdist l p := hT.2.2.1
  have hpos : 0 < 2 ^ j := by positivity
  rcases hp with rfl | rfl
  · rw [(pdist_zero_seven l).1] at hj
    omega
  · rw [(pdist_zero_seven l).2] at hj
    omega

/-- Fibre count for a pivot `p ∉ {0, 7}`: the triple map is injective on the fibre, and the
triple count applies to its image. -/
theorem fiber_card (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (c : Fin 3 → ℝ) (p : Fin 8) (i j : ℕ)
    (x : Fin 5 → ℕ) :
    ((((tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = x).card : ℕ) : ℝ)
      ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) := by
  by_cases hp : p = 0 ∨ p = 7
  · rw [fiber_card_pivot_end m e c p hp i j x, Nat.cast_zero]
    positivity
  push_neg at hp
  obtain ⟨hp0, hp7⟩ := hp
  have hn : 0 < m ^ 3 := pow_pos (by omega) 3
  have hnR : (0 : ℝ) < ((m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨F, hFdef⟩ : ∃ F, F = (tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = x :=
    ⟨_, rfl⟩
  rw [← hFdef]
  -- facts about the members of the fibre
  have hF : ∀ l ∈ F, (∀ k, l k < m ^ 3) ∧ Sorted8 l ∧ inBox c (wch m) (mom8 (m ^ 3) e l)
      ∧ Typ8 p i j l ∧ l ∘ oth p = x := by
    intro l hl
    rw [hFdef, Finset.mem_filter] at hl
    obtain ⟨h1, h2, h3, h4⟩ := mem_tset8_facts hl.1
    exact ⟨h1, h2, h3, h4, hl.2⟩
  -- the moment splits into the triple part and the fixed others
  have hsplit : ∀ l ∈ F, ∀ d : Fin 3,
      G3 (tripSgn e p) (trip (m ^ 3) p l) d = mom8 (m ^ 3) e l d - others (m ^ 3) e p x d := by
    intro l hl d
    obtain ⟨-, -, -, -, hx⟩ := hF l hl
    have hs : mom8 (m ^ 3) e l d = G3 (tripSgn e p) (trip (m ^ 3) p l) d
        + ∑ s : Fin 5, esgn (e (oth p s)) * tq (m ^ 3) (l (oth p s)) ^ ((d : ℕ) + 1) :=
      mom8_split (m ^ 3) e l p hp0 hp7 d
    have hsum : ∑ s : Fin 5, esgn (e (oth p s)) * tq (m ^ 3) (l (oth p s)) ^ ((d : ℕ) + 1)
        = others (m ^ 3) e p x d := by
      unfold others
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show l (oth p s) = x s from congrFun hx s]
    linarith
  -- separation of distinct images
  have hsep : ∀ q1 ∈ F.image (trip (m ^ 3) p), ∀ q2 ∈ F.image (trip (m ^ 3) p), q1 ≠ q2 →
      ∃ k, 1 / ((m ^ 3 : ℕ) : ℝ) ≤ |q1 k - q2 k| := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨l1, -, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨l2, -, rfl⟩ := Finset.mem_image.1 hq2
    by_contra hcon
    push_neg at hcon
    apply hne
    have e0 : l1 0 = l2 0 := tq_eq_of_close (m ^ 3) (l1 0) (l2 0) hn (hcon 0)
    have e7 : l1 7 = l2 7 := tq_eq_of_close (m ^ 3) (l1 7) (l2 7) hn (hcon 1)
    have ep : l1 p = l2 p := tq_eq_of_close (m ^ 3) (l1 p) (l2 p) hn (hcon 2)
    funext k
    fin_cases k
    · show tq (m ^ 3) (l1 0) = tq (m ^ 3) (l2 0)
      rw [e0]
    · show tq (m ^ 3) (l1 7) = tq (m ^ 3) (l2 7)
      rw [e7]
    · show tq (m ^ 3) (l1 p) = tq (m ^ 3) (l2 p)
      rw [ep]
  -- coordinates lie in [-1/2, 1/2]
  have hbd : ∀ q ∈ F.image (trip (m ^ 3) p), ∀ k, |q k| ≤ 1 / 2 := by
    intro q hq k
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, -, -, -, -⟩ := hF l hl
    fin_cases k
    · exact abs_tq_le _ _ hn (h1 0)
    · exact abs_tq_le _ _ hn (h1 7)
    · exact abs_tq_le _ _ hn (h1 p)
  -- ordering of the triple
  have hord : ∀ q ∈ F.image (trip (m ^ 3) p),
      ordReg ((2 : ℝ) ^ i / ((m ^ 3 : ℕ) : ℝ)) ((2 : ℝ) ^ j / ((m ^ 3 : ℕ) : ℝ)) q := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨-, -, -, hT, -⟩ := hF l hl
    have hj : 2 ^ j ≤ min (l p - l 0) (l 7 - l p) := hT.2.2.1
    have hi : 2 ^ i ≤ l 7 - l 0 := hT.1
    have hi1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨hj2, hj3⟩ := le_min_iff.1 hj
    have hA1 : l 0 + 2 ^ j ≤ l p := by omega
    have hA2 : l p + 2 ^ j ≤ l 7 := by omega
    have hA3 : l 0 + 2 ^ i ≤ l 7 := by omega
    show tq (m ^ 3) (l 0) + (2 : ℝ) ^ j / ((m ^ 3 : ℕ) : ℝ) ≤ tq (m ^ 3) (l p) ∧
      tq (m ^ 3) (l p) + (2 : ℝ) ^ j / ((m ^ 3 : ℕ) : ℝ) ≤ tq (m ^ 3) (l 7) ∧
      tq (m ^ 3) (l 0) + (2 : ℝ) ^ i / ((m ^ 3 : ℕ) : ℝ) ≤ tq (m ^ 3) (l 7)
    refine ⟨tq_add_le _ _ _ _ hn ?_, tq_add_le _ _ _ _ hn ?_, tq_add_le _ _ _ _ hn ?_⟩
    · exact_mod_cast hA1
    · exact_mod_cast hA2
    · exact_mod_cast hA3
  -- the fibre map is injective
  have hinj : Set.InjOn (trip (m ^ 3) p) ↑F := by
    intro l1 hl1 l2 hl2 heq
    obtain ⟨-, -, -, -, hx1⟩ := hF l1 (Finset.mem_coe.1 hl1)
    obtain ⟨-, -, -, -, hx2⟩ := hF l2 (Finset.mem_coe.1 hl2)
    have q0 : tq (m ^ 3) (l1 0) = tq (m ^ 3) (l2 0) := congrFun heq 0
    have q7 : tq (m ^ 3) (l1 7) = tq (m ^ 3) (l2 7) := congrFun heq 1
    have qp : tq (m ^ 3) (l1 p) = tq (m ^ 3) (l2 p) := congrFun heq 2
    exact eq_of_split p hp0 hp7 l1 l2 (tq_injective (m ^ 3) hn q0) (tq_injective (m ^ 3) hn q7)
      (tq_injective (m ^ 3) hn qp) (hx1.trans hx2.symm)
  -- the box condition, shifted by the fixed others
  have hbox : ∀ q ∈ F.image (trip (m ^ 3) p),
      inBox (fun d => c d - others (m ^ 3) e p x d) (wch m) (G3 (tripSgn e p) q) := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨-, -, hb, -, -⟩ := hF l hl
    intro d
    have hg := hsplit l hl d
    have hbd' := hb d
    constructor
    · show c d - others (m ^ 3) e p x d ≤ G3 (tripSgn e p) (trip (m ^ 3) p l) d
      linarith [hbd'.1]
    · show G3 (tripSgn e p) (trip (m ^ 3) p l) d < c d - others (m ^ 3) e p x d + wch m d
      linarith [hbd'.2]
  have hh : 0 < 1 / ((m ^ 3 : ℕ) : ℝ) := div_pos one_pos hnR
  have hh1 : 1 / ((m ^ 3 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast Nat.one_le_pow 3 m (by omega)
  have hρ : 1 / ((m ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ i / ((m ^ 3 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hnR.le
  have hη : 1 / ((m ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j / ((m ^ 3 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hnR.le
  have hw : ∀ d, 0 ≤ wch m d := fun d => by unfold wch; positivity
  have hbound := triple_count (tripSgn e p) hh hh1 hρ hη (fun d => c d - others (m ^ 3) e p x d)
    (wch m) hw (F.image (trip (m ^ 3) p)) hsep hbd hord hbox
  have hinjcard : (F.card : ℝ) = ((F.image (trip (m ^ 3) p)).card : ℝ) := by
    rw [Finset.card_image_of_injOn hinj]
  rw [hinjcard]
  exact hbound.trans (tripleBound_chirp m hm i j)

end GwExponent.Algebra

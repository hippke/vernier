-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbSlice

/-!
# Yb: the free pair of a `k = 5` configuration lies in the strip set (`YbStripCover`)

Mathematics (EXTENSION.md B1, "k = 5", made explicit). Let `x ∈ yePiece 0 1 2 R c δ ⊆ Fin 5 → ℝ`, `u = x₃`, `v = x₄`,
`y₁ = (yeF ε x).1 = ∑ eᵢ xᵢ` (`eᵢ = yeSgn (ε i)`). Each of `x₂, x₃, x₄` lies in `[x₀, x₀ + 2δR]` ("near a") or in
`[x₁ - 2δR, x₁]` ("near b") (`yb_piece_near`), and `u, v ∈ [c, c + 3R]` (`yb_piece_range`).
* `u, v` near the same endpoint: `|u - v| ≤ 2δR`: first slab (`α = 1`, `β = -1`, `y = 0`).
* `u` near a, `v` near b, `x₂` near a: `y₁ - (e₀+e₂+e₃)u - (e₁+e₄)v = e₀(x₀ - u) + e₁(x₁ - v) + e₂(x₂ - u)`, each
  difference of absolute value `≤ 2δR`: second slab (half-width `6δR`).
* `u` near a, `v` near b, `x₂` near b: `e₀(x₀ - u) + e₁(x₁ - v) + e₂(x₂ - v)`: third slab.
* `u` near b, `v` near a, `x₂` near b: `e₁(x₁ - u) + e₂(x₂ - u) + e₀(x₀ - v)`: fourth slab.
* `u` near b, `v` near a, `x₂` near a: `e₁(x₁ - u) + e₀(x₀ - v) + e₂(x₂ - v)`: fifth slab.
(Monte Carlo check: 0 violations in 1.4·10⁷ samples, `yb_check.py`.)
Correction of the note: the note's error `O(d)` hides that index `m = 2` itself also lies within `2δR` of an endpoint
(its nearer distance is `≤ 2δR`); the architect noted this too.

Proof plan (about 100 lines). `y₁` formula: `simp [yeF, Fin.sum_univ_five, cubicp, Prod.fst_sum]`.
`rcases yb_piece_near hx 2`, `... 3`, `... 4` (8 cases); in each case pick the slab
(`Set.mem_union`, `left`/`right`), unfold `ybSlab`, give the square membership from `yb_piece_range`, and bound the
absolute value: rewrite the expression as the three-term sum (`ring_nf` or `have : ... = ... := by ring`), then
`abs_add` twice, `abs_mul`, `yb_abs_yeSgn`-style `|eᵢ| = 1` (`cases ε i <;> simp [yeSgn]`), and `abs_le.2` with
`linarith` for each difference.
-/

namespace GwExponent.Algebra

/-- `|yeSgn b| = 1` for every sign. -/
lemma yb_abs_yeSgn' (b : Bool) : |yeSgn b| = 1 := by
  cases b <;> simp [yeSgn]

/-- Two points of an interval `[lo, hi]` of length at most `H` are at distance at most `H`. -/
lemma yb_abs_sub_le_of_interval {lo hi q r H : ℝ} (hq1 : lo ≤ q) (hq2 : q ≤ hi) (hr1 : lo ≤ r) (hr2 : r ≤ hi)
    (hL : hi - lo ≤ H) : |q - r| ≤ H :=
  abs_le.2 ⟨by linarith, by linarith⟩

/-- A sum of three terms with coefficients of absolute value one and each term bounded by `H` is bounded by `3H`. -/
lemma yb_abs_three_term {e f g d1 d2 d3 H : ℝ} (he : |e| = 1) (hf : |f| = 1) (hg : |g| = 1)
    (h1 : |d1| ≤ H) (h2 : |d2| ≤ H) (h3 : |d3| ≤ H) : |e * d1 + f * d2 + g * d3| ≤ 3 * H := by
  have a1 : |e * d1| ≤ H := by rw [abs_mul, he, one_mul]; exact h1
  have a2 : |f * d2| ≤ H := by rw [abs_mul, hf, one_mul]; exact h2
  have a3 : |g * d3| ≤ H := by rw [abs_mul, hg, one_mul]; exact h3
  calc |e * d1 + f * d2 + g * d3| ≤ |e * d1 + f * d2| + |g * d3| := abs_add_le _ _
    _ ≤ |e * d1| + |f * d2| + |g * d3| := by linarith [abs_add_le (e * d1) (f * d2)]
    _ ≤ 3 * H := by linarith

/-- Membership in one slab, from the square bounds and the strip bound. -/
lemma yb_mem_slab {c L α β y h u v : ℝ} (hu : c ≤ u) (hu' : u ≤ c + L) (hv : c ≤ v) (hv' : v ≤ c + L)
    (hb : |y - α * u - β * v| ≤ h) : (u, v) ∈ ybSlab c L α β y h := by
  simp only [ybSlab, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩, hb⟩

/-- The free pair `(x₃, x₄)` of a `k = 5` piece configuration lies in `ybStrip` at its first output coordinate. -/
theorem yb_strip_cover (ε : Fin 5 → Bool) {R c δ : ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ yePiece (0 : Fin 5) 1 2 R c δ) : (x 3, x 4) ∈ ybStrip ε R c δ (yeF ε x).1 := by
  -- the first output coordinate is the signed sum of the input coordinates
  have hy : (yeF ε x).1 = ∑ i, yeSgn (ε i) * x i := by
    simp only [yeF, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, cubicp]
  -- the nonnegativity of `δR`, from the two-sided bound on the nearer distance of `m`
  have hδR : 0 ≤ δ * R := by
    have h := hx
    simp only [yePiece, Set.mem_ofPred_eq] at h
    obtain ⟨-, -, -, -, -, -, h7, h8⟩ := h
    linarith [le_trans h7 h8]
  have hH : 0 ≤ 2 * δ * R := by linarith
  have hu := yb_piece_range hx 3
  have hv := yb_piece_range hx 4
  have hn2 := yb_piece_near hx 2
  have hn3 := yb_piece_near hx 3
  have hn4 := yb_piece_near hx 4
  -- a coordinate near `x 0` lies within `2δR` of `x 0`, and near `x 1` within `2δR` of `x 1`
  have hA : ∀ p : ℝ, (x 0 ≤ p ∧ p ≤ x 0 + 2 * δ * R) → |x 0 - p| ≤ 2 * δ * R := fun p hp =>
    yb_abs_sub_le_of_interval (le_refl _) (by linarith) hp.1 hp.2 (by linarith)
  have hB : ∀ p : ℝ, (x 1 - 2 * δ * R ≤ p ∧ p ≤ x 1) → |x 1 - p| ≤ 2 * δ * R := fun p hp =>
    yb_abs_sub_le_of_interval (by linarith) (le_refl _) hp.1 hp.2 (by linarith)
  -- two coordinates near the same endpoint are within `2δR` of each other
  have hAA : ∀ p q : ℝ, (x 0 ≤ p ∧ p ≤ x 0 + 2 * δ * R) → (x 0 ≤ q ∧ q ≤ x 0 + 2 * δ * R) →
      |p - q| ≤ 2 * δ * R := fun p q hp hq =>
    yb_abs_sub_le_of_interval hp.1 hp.2 hq.1 hq.2 (by linarith)
  have hBB : ∀ p q : ℝ, (x 1 - 2 * δ * R ≤ p ∧ p ≤ x 1) → (x 1 - 2 * δ * R ≤ q ∧ q ≤ x 1) →
      |p - q| ≤ 2 * δ * R := fun p q hp hq =>
    yb_abs_sub_le_of_interval hp.1 hp.2 hq.1 hq.2 (by linarith)
  rw [hy]
  unfold ybStrip
  rcases hn2 with h2a | h2b <;> rcases hn3 with h3a | h3b <;> rcases hn4 with h4a | h4b
  -- (x₂ near a, x₃ near a, x₄ near a): first slab (same endpoint, `y = 0`)
  · have hb : |x 4 - x 3| ≤ 2 * δ * R := hAA _ _ h4a h3a
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_)))
    exact yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs (by ring))) hb)
  -- (x₂ near a, x₃ near a, x₄ near b): second slab
  · have hb := yb_abs_three_term (yb_abs_yeSgn' (ε 0)) (yb_abs_yeSgn' (ε 1)) (yb_abs_yeSgn' (ε 2))
      (hA (x 3) h3a) (hB (x 4) h4b) (hAA _ _ h2a h3a)
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ?_)))
    refine yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs ?_)) (le_trans hb (le_of_eq (by ring))))
    simp only [Fin.sum_univ_five]
    ring
  -- (x₂ near a, x₃ near b, x₄ near a): fifth slab
  · have hb := yb_abs_three_term (yb_abs_yeSgn' (ε 1)) (yb_abs_yeSgn' (ε 0)) (yb_abs_yeSgn' (ε 2))
      (hB (x 3) h3b) (hA (x 4) h4a) (hAA _ _ h2a h4a)
    refine Set.mem_union_right _ ?_
    refine yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs ?_)) (le_trans hb (le_of_eq (by ring))))
    simp only [Fin.sum_univ_five]
    ring
  -- (x₂ near a, x₃ near b, x₄ near b): first slab (same endpoint, `y = 0`)
  · have hb : |x 4 - x 3| ≤ 2 * δ * R := hBB _ _ h4b h3b
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_)))
    exact yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs (by ring))) hb)
  -- (x₂ near b, x₃ near a, x₄ near a): first slab (same endpoint, `y = 0`)
  · have hb : |x 4 - x 3| ≤ 2 * δ * R := hAA _ _ h4a h3a
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_)))
    exact yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs (by ring))) hb)
  -- (x₂ near b, x₃ near a, x₄ near b): third slab
  · have hb := yb_abs_three_term (yb_abs_yeSgn' (ε 0)) (yb_abs_yeSgn' (ε 1)) (yb_abs_yeSgn' (ε 2))
      (hA (x 3) h3a) (hB (x 4) h4b) (hBB _ _ h2b h4b)
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ?_))
    refine yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs ?_)) (le_trans hb (le_of_eq (by ring))))
    simp only [Fin.sum_univ_five]
    ring
  -- (x₂ near b, x₃ near b, x₄ near a): fourth slab
  · have hb := yb_abs_three_term (yb_abs_yeSgn' (ε 1)) (yb_abs_yeSgn' (ε 2)) (yb_abs_yeSgn' (ε 0))
      (hB (x 3) h3b) (hBB _ _ h2b h3b) (hA (x 4) h4a)
    refine Set.mem_union_left _ (Set.mem_union_right _ ?_)
    refine yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs ?_)) (le_trans hb (le_of_eq (by ring))))
    simp only [Fin.sum_univ_five]
    ring
  -- (x₂ near b, x₃ near b, x₄ near b): first slab (same endpoint, `y = 0`)
  · have hb : |x 4 - x 3| ≤ 2 * δ * R := hBB _ _ h4b h3b
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_)))
    exact yb_mem_slab hu.1 hu.2.le hv.1 hv.2.le (le_trans (le_of_eq (congrArg abs (by ring))) hb)

end GwExponent.Algebra

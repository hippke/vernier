-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): Lipschitz bounds for `G3` and the image of a small cube

Difficulty: medium.

Statements.
* `pow_sub_pow_abs_le`: `|a|, |b| ≤ 1 → |a^k - b^k| ≤ k |a - b|` (Mathlib `abs_pow_sub_pow_le`
  gives `|a^k - b^k| ≤ |a - b| · k · max |a| |b| ^ (k-1)`; or induction on `k` with
  `a^{k+1} - b^{k+1} = a (a^k - b^k) + b^k (a - b)`).
* `G3_lip`: `|x_k|, |y_k| ≤ 1`, `|y_k - x_k| ≤ δ` ⇒ `|G3 ε y d - G3 ε x d| ≤ 3 (d+1) δ`
  (`Fin.sum_univ_three`, triangle inequality, `abs_esgn`-type fact `|esgn b| = 1` proved inline).
* `ordReg_cube`: `h ≤ ρ`, `h ≤ η`, `ordReg ρ η p`, `x ∈ cube3 h p` ⇒ `ordReg (ρ/2) (η/2) x`
  (each coordinate moves by `< h/4`; `Set.mem_univ_pi`, `linarith`).
* `G3_image_cube`: `0 ≤ h ≤ 1`, `|p_k| ≤ 1/2`, `inBox c w (G3 ε p)` ⇒ the image of `cube3 h p` lies
  in the box with corner `c_d - 3(d+1)h/4` and widths `w_d + 3(d+1)h/2`. Points of the cube satisfy
  `|x_k| ≤ 1/2 + 1/4 ≤ 1` and `|x_k - p_k| ≤ h/4`; apply `G3_lip` with `δ = h/4`, `abs_le`, `linarith`.
-/

namespace GwExponent.Algebra

/-- `|esgn b| = 1` for every sign `b`. -/
theorem abs_esgn_box8 (b : Bool) : |esgn b| = 1 := by
  unfold esgn
  cases b <;> simp

theorem pow_sub_pow_abs_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ k * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : |b ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hb
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    have hk : (0 : ℝ) ≤ (k : ℝ) * |a - b| := by positivity
    rw [e]
    calc |a * (a ^ k - b ^ k) + b ^ k * (a - b)|
        ≤ |a * (a ^ k - b ^ k)| + |b ^ k * (a - b)| := abs_add_le _ _
      _ = |a| * |a ^ k - b ^ k| + |b ^ k| * |a - b| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + 1 * |a - b| :=
          add_le_add (mul_le_mul ha ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right hbk (abs_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

theorem G3_lip (ε : Fin 3 → Bool) {x y : Fin 3 → ℝ} {δ : ℝ} (hx : ∀ k, |x k| ≤ 1)
    (hy : ∀ k, |y k| ≤ 1) (hxy : ∀ k, |y k - x k| ≤ δ) (d : Fin 3) :
    |G3 ε y d - G3 ε x d| ≤ 3 * (((d : ℕ) : ℝ) + 1) * δ := by
  have hterm : ∀ i : Fin 3,
      |esgn (ε i) * y i ^ ((d : ℕ) + 1) - esgn (ε i) * x i ^ ((d : ℕ) + 1)|
        ≤ (((d : ℕ) : ℝ) + 1) * δ := by
    intro i
    rw [← mul_sub, abs_mul, abs_esgn_box8, one_mul]
    calc |y i ^ ((d : ℕ) + 1) - x i ^ ((d : ℕ) + 1)|
        ≤ ((((d : ℕ) + 1 : ℕ)) : ℝ) * |y i - x i| := pow_sub_pow_abs_le (hy i) (hx i) _
      _ ≤ ((((d : ℕ) + 1 : ℕ)) : ℝ) * δ :=
          mul_le_mul_of_nonneg_left (hxy i) (Nat.cast_nonneg _)
      _ = (((d : ℕ) : ℝ) + 1) * δ := by push_cast; ring
  have h0 := abs_le.mp (hterm 0)
  have h1 := abs_le.mp (hterm 1)
  have h2 := abs_le.mp (hterm 2)
  simp only [G3, Fin.sum_univ_three]
  apply abs_le.mpr
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem ordReg_cube {h ρ η : ℝ} (hρ : h ≤ ρ) (hη : h ≤ η) {p : Fin 3 → ℝ} (hp : ordReg ρ η p) :
    ∀ x ∈ cube3 h p, ordReg (ρ / 2) (η / 2) x := by
  intro x hx
  simp only [cube3, Set.mem_univ_pi, Set.mem_Ico] at hx
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  obtain ⟨hp02, hp20, hp01⟩ := hp
  unfold ordReg
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem G3_image_cube (ε : Fin 3 → Bool) {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) {c w p : Fin 3 → ℝ}
    (hp : ∀ k, |p k| ≤ 1 / 2) (hbox : inBox c w (G3 ε p)) :
    G3 ε '' cube3 h p ⊆ Set.pi Set.univ fun d =>
      Set.Ico (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4)
        (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4 + (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [cube3, Set.mem_univ_pi, Set.mem_Ico] at hx
  -- each coordinate of the cube point is within h/4 of p, hence within [-1, 1]
  have hxp : ∀ k, |x k - p k| ≤ h / 4 := fun k => by
    rw [abs_le]; constructor <;> linarith [(hx k).1, (hx k).2]
  have hxb : ∀ k, |x k| ≤ 1 := fun k => by
    have := abs_le.mp (hp k)
    have := abs_le.mp (hxp k)
    rw [abs_le]; constructor <;> linarith
  have hlip := G3_lip ε (y := x) (x := p) (δ := h / 4) (fun k => hp k |>.trans (by norm_num))
    hxb hxp
  simp only [Set.mem_univ_pi, Set.mem_Ico]
  intro d
  have hd := abs_le.mp (hlip d)
  have hb := hbox d
  constructor <;> linarith [hd.1, hd.2, hb.1, hb.2]

end GwExponent.Algebra

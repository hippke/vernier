-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs

/-!
# Grover's iterate is a rotation by `2θ` (package `QgGroverAbstract`)

Statement. In a complex inner product space let `g, b` be orthonormal, `s = sin θ · g + cos θ · b`, and let `O` be
linear with `O g = -g`, `O b = b`.  With `D v = 2⟨s, v⟩ s - v` (`reflAbout s`),
`(D ∘ O)^[j] s = sin((2j+1)θ) · g + cos((2j+1)θ) · b` for every `j`.

Source: Grover (1996); Boyer, Brassard, Høyer, Tapp (1998), sect. 2 (the iterate acts on the plane of the marked and
unmarked uniform states as a rotation by `2θ`, `sin² θ = t/N`).

Proof plan.
1. One step from angle `φ`: for `v = sin φ · g + cos φ · b`, `O v = -sin φ · g + cos φ · b` (`map_add`, `map_smul`,
   `hOg`, `hOb`).  `⟨s, O v⟩ = -sin θ sin φ + cos θ cos φ = cos(θ + φ)` (`inner_add_left/right`, `inner_smul_left/right`,
   `inner_self_eq_norm_sq_to_K`, `hgb`, `inner_eq_zero_symm`, `Complex.conj_ofReal`; `Real.cos_add`).
2. `D (O v) = (2cos(θ+φ) sin θ + sin φ) · g + (2cos(θ+φ) cos θ - cos φ) · b`
   `= sin(φ + 2θ) · g + cos(φ + 2θ) · b` (`Real.sin_add`, `Real.cos_add`, `Real.cos_two_mul`-free: `ring_nf` after
   expanding `sin(φ+2θ)`, `cos(φ+2θ)`, `sin(2θ)`, `cos(2θ)`, `sin_sq_add_cos_sq`); push the real casts with `push_cast`.
3. Induction on `j` (`Function.iterate_succ_apply'`), with `φ = (2j+1)θ` and `(2j+1)θ + 2θ = (2(j+1)+1)θ`.
-/

namespace GwPaper.Qg

theorem grover_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g b : E) (hg : ‖g‖ = 1) (hb : ‖b‖ = 1) (hgb : inner ℂ g b = 0) (θ : ℝ)
    (O : E →ₗ[ℂ] E) (hOg : O g = -g) (hOb : O b = b) (j : ℕ) :
    (fun v => reflAbout ((Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b) (O v))^[j]
        ((Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b) =
      (Real.sin ((2 * j + 1) * θ) : ℂ) • g + (Real.cos ((2 * j + 1) * θ) : ℂ) • b := by
  have hgg : inner ℂ g g = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hg]; simp
  have hbb : inner ℂ b b = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have hbg : inner ℂ b g = (0 : ℂ) := inner_eq_zero_symm.mp hgb
  have hinner : ∀ x1 y1 x2 y2 : ℂ,
      inner ℂ (x1 • g + y1 • b) (x2 • g + y2 • b) = (starRingEnd ℂ) x1 * x2 + (starRingEnd ℂ) y1 * y2 := by
    intro x1 y1 x2 y2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hgg, hbb, hgb, hbg]
    ring
  have hO : ∀ x y : ℝ, O ((Real.sin x : ℂ) • g + (Real.cos x : ℂ) • b) = (-(Real.sin x : ℂ)) • g + (Real.cos x : ℂ) • b := by
    intro x y
    simp only [map_add, map_smul, hOg, hOb, smul_neg, neg_smul]
  have hr1 : ∀ φ : ℝ, 2 * (-(Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos φ) * Real.sin θ + Real.sin φ
      = Real.sin (φ + 2 * θ) := by
    intro φ
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-2 * Real.sin φ) * Real.sin_sq_add_cos_sq θ
  have hr2 : ∀ φ : ℝ, 2 * (-(Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos φ) * Real.cos θ - Real.cos φ
      = Real.cos (φ + 2 * θ) := by
    intro φ
    rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hstep : ∀ φ : ℝ,
      reflAbout ((Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b)
        (O ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b))
        = (Real.sin (φ + 2 * θ) : ℂ) • g + (Real.cos (φ + 2 * θ) : ℂ) • b := by
    intro φ
    rw [hO φ φ, reflAbout, hinner]
    simp only [Complex.conj_ofReal]
    have e1 := congrArg (fun r : ℝ => (r : ℂ)) (hr1 φ)
    have e2 := congrArg (fun r : ℝ => (r : ℂ)) (hr2 φ)
    push_cast at e1 e2
    linear_combination (norm := module) e1 • g + e2 • b
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have h2 := hstep ((2 * (k : ℝ) + 1) * θ)
    rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ by push_cast; ring]
    exact h2

end GwPaper.Qg

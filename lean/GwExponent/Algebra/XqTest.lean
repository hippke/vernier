-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqEigen
import GwExponent.Algebra.XqCoordFoot

/-!
# Part Xq: Thm CC (i) for a threshold test of an arbitrary symmetric quadratic form (package `XqTest`)

Source: `CROSSCORR.md` Thm CC (i) and "p ≤ p̂". Data `x ∼ γ d`, signal `v`, real
symmetric `A` (any signature, any rank; no normalisation needed here), split level `a0 ≥ 0`, Chernoff parameter
`t ≥ 0` with `4 t a0 ≤ 1`:
* `xq_null_le_proxy`: `γ d {η ≤ xᵀAx} ≤ p̂`;  `xq_proxy_pos`, `xq_proxy_le_one`: `0 < p̂ ≤ 1`.
* `xq_test_bound`: if `‖v‖² ≤ H`, `2ε ≤ H`, `0 < ε < Λ`, `e^{-Λ} ≤ p̂` and `v` is not in the footprint
  `xqFoot hA a0 t ε (ε²/(HΛ))`, then `γ d {η ≤ (x+v)ᵀA(x+v)} ≤ e^{5ε/2} p̂`.

Proof plan: rewrite with `xq_eigen_prob`, `xq_eigen_proxy`, `xq_eigen_norm` (and `qf A (x + 0)`, `add_zero`,
`xqCoord hA 0 = 0` by `inner_zero_right`, for the null form), then `xq_coord_bound` / `xq_coord_null` /
`xq_cproxy_pos` / `xq_cproxy_le_one` with `a = hA.eigenvalues`, `m = xqCoord hA v` (`xqFoot` unfolds to `xqCFoot`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

theorem xq_proxy_pos (hA : A.IsHermitian) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) (η : ℝ) :
    0 < xqProxy hA a0 t η := by
  rw [xq_eigen_proxy hA]
  exact xq_cproxy_pos hA.eigenvalues ht hta η

theorem xq_proxy_le_one (hA : A.IsHermitian) (a0 t η : ℝ) : xqProxy hA a0 t η ≤ 1 := by
  rw [xq_eigen_proxy hA]
  exact xq_cproxy_le_one hA.eigenvalues a0 t η

/-- The coordinates of the zero vector vanish. -/
private lemma xqCoord_zero (hA : A.IsHermitian) : xqCoord hA (0 : Sp d) = 0 := by
  funext i
  simp [xqCoord]

theorem xq_null_le_proxy (hA : A.IsHermitian) {a0 t : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (η : ℝ) :
    γ d {x | η ≤ qf A x} ≤ ENNReal.ofReal (xqProxy hA a0 t η) := by
  have h := xq_eigen_prob hA η (0 : Sp d)
  simp only [add_zero] at h
  rw [h, xqCoord_zero hA, xq_eigen_proxy hA]
  simp only [Pi.zero_apply, add_zero]
  exact xq_coord_null hA.eigenvalues ha0 ht hta

theorem xq_test_bound (hA : A.IsHermitian) {a0 t η ε H Λ : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ)
    (hp : Real.exp (-Λ) ≤ xqProxy hA a0 t η) {v : Sp d} (hv : ‖v‖ ^ 2 ≤ H)
    (hfoot : ¬ xqFoot hA a0 t ε (xqSStar ε H Λ) v) :
    γ d {x | η ≤ qf A (x + v)} ≤ ENNReal.ofReal (Real.exp (5 * ε / 2) * xqProxy hA a0 t η) := by
  rw [xq_eigen_prob hA, xq_eigen_proxy hA]
  rw [xq_eigen_proxy hA] at hp
  rw [xq_eigen_norm hA] at hv
  exact xq_coord_bound hA.eigenvalues (xqCoord hA v) ha0 ht hta hε hεH hεΛ hp hv hfoot

end GwExponent.Algebra

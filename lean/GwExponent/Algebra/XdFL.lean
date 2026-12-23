-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdTraceCoef

/-!
# Xd: correctness of Faddeev-LeVerrier (package `XdFL`)

Source: Faddeev-LeVerrier (standard): `B_0 = 1`, `c_k = -tr(A B_k)/(k+1)`, `B_(k+1) = A B_k + c_k I`; then
`c_k = χ_(n-1-k)` and `det A = (-1)^n c_(n-1)`. Numerics: `xd_numerics/out_test_xd.txt` item 7 (exact rationals,
random ±1 matrices, `n ≤ 6`).

Statements (`A : Matrix (Fin n) (Fin n) ℝ`, `χ_l = A.charpoly.coeff l`).
* `xd_FLB_eq` (`k < n`): `xdFLB A k = xdHorner A k`.
* `xd_FLc_eq` (`k < n`): `xdFLc A k = χ_(n-1-k)`.
* `xd_det_FL` (`1 ≤ n`): `A.det = (-1)^n * xdFLc A (n-1)`.

Proof plan (about 120 lines).
* Key step `hstep` (`k < n`, `xdFLB A k = H_k`): `xdFLc A k = χ_(n-(k+1))`.
  - If `k + 1 < n`: `xd_horner_succ`: `H_(k+1) = A H_k + χ_(n-(k+1)) • 1`, so `tr (A H_k) = tr H_(k+1) - n χ_(n-(k+1))`
    (`Matrix.trace_add`, `Matrix.trace_smul`, `Matrix.trace_one`, `Fintype.card_fin`), and
    `tr H_(k+1) = (n - (k+1)) χ_(n-(k+1))` (`xd_trace_coef A (k := k+1)`); hence `tr (A H_k) = -(k+1) χ_(n-(k+1))`
    and `xdFLc A k = -((k+1)⁻¹ * tr (A H_k)) = χ_(n-(k+1))` (`field_simp`; casts `Nat.cast_sub`).
  - If `k + 1 = n`: `xd_horner_CH`: `A H_(n-1) = -χ_0 • 1`, `tr = -n χ_0`, `xdFLc = χ_0` (`n - (k+1) = 0`).
* `xd_FLB_eq`: induction on `k`. `0`: `xdFLB A 0 = 1 = H_0` (`xd_horner_zero`). Step (`k + 1 < n`):
  `xdFLB A (k+1) = A B_k + xdFLc A k • 1` (unfold; the scalar in the definition is `xdFLc A k` by `rfl`)
  `= A H_k + χ_(n-(k+1)) • 1 = H_(k+1)` (`hstep`, `xd_horner_succ`).
* `xd_FLc_eq`: `hstep` with `xd_FLB_eq`; `n - (k+1) = n - 1 - k` (`omega`).
* `xd_det_FL`: `Matrix.det_eq_sign_charpoly_coeff A : det A = (-1)^(card) * χ_0`, `Fintype.card_fin`, and
  `xd_FLc_eq A (k := n-1)` with `n - 1 - (n-1) = 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {n : ℕ}

/-- Key step: if the Faddeev-LeVerrier matrix `B_k` equals the Horner matrix `H_k` (`k < n`), then
the scalar `c_k = xdFLc A k` equals the coefficient `χ_(n-(k+1))` of the characteristic polynomial. -/
private lemma xd_FL_step (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n)
    (hB : xdFLB A k = xdHorner A k) :
    xdFLc A k = A.charpoly.coeff (n - (k + 1)) := by
  unfold xdFLc
  rw [hB]
  by_cases h : k + 1 < n
  · -- generic case: `tr (A H_k) = tr H_(k+1) - n χ` and `tr H_(k+1) = (n - (k+1)) χ`
    have h1 := xd_horner_succ A k
    have h2 := xd_trace_coef A h
    have hcast : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by
      rw [Nat.cast_sub h.le]
      push_cast
      ring
    have htr : (A * xdHorner A k).trace =
        (xdHorner A (k + 1)).trace - (n : ℝ) * A.charpoly.coeff (n - (k + 1)) := by
      rw [h1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      ring
    have key : (A * xdHorner A k).trace = -((k : ℝ) + 1) * A.charpoly.coeff (n - (k + 1)) := by
      rw [htr, ← h2, hcast]
      ring
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [key]
    field_simp
  · -- boundary case `k + 1 = n`: Cayley-Hamilton gives `A H_(n-1) = -χ_0 • 1`
    have hkn : k = n - 1 := by omega
    have hn : 1 ≤ n := by omega
    subst hkn
    have hc0 : n - (n - 1 + 1) = 0 := by omega
    rw [hc0]
    have hCH := xd_horner_CH A hn
    have hA : A * xdHorner A (n - 1) = -((A.charpoly.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      eq_neg_of_add_eq_zero_left hCH
    have htr : (A * xdHorner A (n - 1)).trace = -((n : ℝ) * A.charpoly.coeff 0) := by
      rw [hA, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      ring
    have hnr : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn]
      push_cast
      ring
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact this.ne'
    rw [htr, hnr]
    field_simp

theorem xd_FLB_eq (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n) : xdFLB A k = xdHorner A k := by
  induction k with
  | zero =>
    rw [xd_horner_zero]
    rfl
  | succ k ih =>
    have hk' : k < n := by omega
    have hB : xdFLB A k = xdHorner A k := ih hk'
    have hc := xd_FL_step A hk' hB
    show A * xdFLB A k + xdFLc A k • (1 : Matrix (Fin n) (Fin n) ℝ) = xdHorner A (k + 1)
    rw [hc, hB, xd_horner_succ]

theorem xd_FLc_eq (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n) :
    xdFLc A k = A.charpoly.coeff (n - 1 - k) := by
  have h := xd_FL_step A hk (xd_FLB_eq A hk)
  have e : n - 1 - k = n - (k + 1) := by omega
  rw [h, e]

theorem xd_det_FL (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) :
    A.det = (-1) ^ n * xdFLc A (n - 1) := by
  have h := xd_FLc_eq A (k := n - 1) (by omega)
  rw [h, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

end GwExponent.Algebra

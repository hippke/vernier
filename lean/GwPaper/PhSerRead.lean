-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhSerTime
import GwPaper.PhCell
import GwPaper.PhSumReal

/-!
# Ph: serial light-travel floor for data access, `c T ≥ a (M^{4/3}/6 - 5M/4)`

Statement: in the serial (unpipelined, pointer-chasing) data-access model `SerRead`, reading `M` distinct values stored
at bounded density takes time `T` with `a · (M^{4/3}/6 - 5M/4) ≤ c · T`.

Source: the physical-limits notes sect. 2.2 item 4 ("3D memory, R ∝ m^{1/3}: t ≥ m · 2R(m)/c ∝ m^{4/3}, β = 4/3,
p = 2.82") and Table 3. The note's argument charges every read with the radius `R(m)` of the whole memory; that is not
valid (a read of a nearby value is fast); the correct argument sums the distances of the `M` values, which is
`≳ M^{4/3}` by packing (`sum_supDist_ge`). Same exponent, explicit constant.

Proof plan (~120 lines):
* `sum_roundtrips_le`: `∑ (reply i - issue i) ≤ T`; with `R.roundtrip`: `∑ 2 dist3 (site i) proc / c ≤ T`.
* `dist3_ge_cell P.a P.ha (site i) proc`: `2 dist3 ≥ a (d_i - 1)` with `d_i = supDistZ (cell (a/2) (site i)) (cell (a/2) proc)`.
* `cell_injective_of_separated P R.sep` and `sum_supDist_ge` (with `x = cell (a/2) proc`): `∑ d_i ≥ M^{4/3}/6 - M/4`.
* Combine: `c T ≥ ∑ 2 dist3 ≥ a (∑ d_i - M) ≥ a (M^{4/3}/6 - M/4 - M)` (`Finset.sum_div`, `Finset.mul_sum`,
  `Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_fin`, `le_div_iff₀` with `P.hc`), `linarith`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

/-- Serial light-travel floor: `a (M^{4/3}/6 - 5M/4) ≤ c T`. -/
theorem ser_read_floor (P : Phys) {M : ℕ} (R : SerRead P M) :
    P.a * ((M : ℝ) ^ ((4 : ℝ) / 3) / 6 - 5 * M / 4) ≤ P.c * R.T := by
  have hinj : Function.Injective (fun i => cell (P.a / 2) (R.site i)) :=
    cell_injective_of_separated P R.sep
  have hfloor : (M : ℝ) ^ ((4 : ℝ) / 3) / 6 - M / 4
      ≤ ∑ i : Fin M, (supDistZ (cell (P.a / 2) (R.site i)) (cell (P.a / 2) R.proc) : ℝ) :=
    sum_supDist_ge (fun i => cell (P.a / 2) (R.site i)) hinj (cell (P.a / 2) R.proc)
  have key : ∀ i : Fin M,
      P.a * ((supDistZ (cell (P.a / 2) (R.site i)) (cell (P.a / 2) R.proc) : ℝ) - 1)
        ≤ P.c * (R.reply i - R.issue i) := by
    intro i
    have h1 := dist3_ge_cell P.a P.ha (R.site i) R.proc
    have h2 := R.roundtrip i
    have h3 : 2 * dist3 (R.site i) R.proc / P.c ≤ R.reply i - R.issue i := by linarith
    have h4 : 2 * dist3 (R.site i) R.proc ≤ (R.reply i - R.issue i) * P.c :=
      (div_le_iff₀ P.hc).mp h3
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  have e1 : ∑ i : Fin M,
      P.a * ((supDistZ (cell (P.a / 2) (R.site i)) (cell (P.a / 2) R.proc) : ℝ) - 1)
        = P.a * ∑ i : Fin M, (supDistZ (cell (P.a / 2) (R.site i)) (cell (P.a / 2) R.proc) : ℝ)
          - P.a * M := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have e2 : ∑ i : Fin M, P.c * (R.reply i - R.issue i)
      = P.c * ∑ i : Fin M, (R.reply i - R.issue i) :=
    (Finset.mul_sum _ _ _).symm
  have hT := sum_roundtrips_le P R
  rw [e1, e2] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hfloor P.ha.le, mul_le_mul_of_nonneg_left hT P.hc.le]

end GwPaper.Ph

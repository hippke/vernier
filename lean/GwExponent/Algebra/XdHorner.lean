-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs

/-!
# Xd: Horner partial sums of the characteristic polynomial (package `XdHorner`)

Source: the Faddeev-LeVerrier algorithm (standard; e.g. Householder, *The theory of matrices in numerical
analysis*, sect. 6.7); CONJD.md / MSR.md cite Berkowitz (1984) for a polynomial-size division-free det circuit.
Our circuit model has real constants, so Faddeev-LeVerrier (which divides by the constants `1, …, n`) is admissible.

Notation: `A : Matrix (Fin n) (Fin n) ℝ`, `χ_l := A.charpoly.coeff l` (`χ_n = 1`),
`H_k := xdHorner A k = ∑_{i ≤ k} χ_(n-i) • A^(k-i)`.

Statements.
* `xd_charpoly_coeff_n`: `χ_n = 1`.
* `xd_horner_zero`: `H_0 = 1`.
* `xd_horner_succ`: `H_(k+1) = A * H_k + χ_(n-(k+1)) • 1`.
* `xd_horner_CH` (`1 ≤ n`): `A * H_(n-1) + χ_0 • 1 = 0` (Cayley-Hamilton).

Proof plan (about 100 lines).
* `xd_charpoly_coeff_n`: `Matrix.charpoly_monic A` and `Matrix.charpoly_natDegree_eq_dim A` (`Fintype.card_fin`):
  `Polynomial.Monic.coeff_natDegree`.
* `xd_horner_zero`: `unfold xdHorner; simp [xd_charpoly_coeff_n]` (`range 1 = {0}`, `pow_zero`).
* `xd_horner_succ`: `unfold xdHorner; rw [Finset.sum_range_succ]` (last term `i = k+1`: `χ_(n-(k+1)) • A^0`);
  the rest: `Finset.mul_sum`, `Matrix.mul_smul`, `← pow_succ'` with `k + 1 - i = (k - i) + 1` for `i ≤ k`
  (`Finset.sum_congr`, `Nat.sub_add_comm`).
* `xd_horner_CH`: `Matrix.aeval_self_charpoly A : aeval A A.charpoly = 0`; expand
  `aeval A p = ∑_{l ∈ range (natDegree p + 1)} χ_l • A^l` (`Polynomial.aeval_eq_sum_range`), `natDegree = n`.
  Split off `l = 0` (`Finset.sum_range_succ'`) and reindex `l = n - i` (`i ∈ range n`, `Finset.sum_range_reflect`):
  `∑_{l=1}^{n} χ_l A^l = A * ∑_{i<n} χ_(n-i) A^(n-1-i) = A * H_(n-1)`.
-/

open Finset

namespace GwExponent.Algebra

variable {n : ℕ}

theorem xd_charpoly_coeff_n (A : Matrix (Fin n) (Fin n) ℝ) : A.charpoly.coeff n = 1 := by
  have h := (Matrix.charpoly_monic A).coeff_natDegree
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h

theorem xd_horner_zero (A : Matrix (Fin n) (Fin n) ℝ) : xdHorner A 0 = 1 := by
  unfold xdHorner
  simp [xd_charpoly_coeff_n]

theorem xd_horner_succ (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    xdHorner A (k + 1) = A * xdHorner A k + (A.charpoly.coeff (n - (k + 1))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold xdHorner
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Matrix.mul_smul, ← pow_succ']
    congr 2
    omega
  · simp

theorem xd_horner_CH (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) :
    A * xdHorner A (n - 1) + (A.charpoly.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have h0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ'] at h0
  simp only [pow_zero] at h0
  have key : A * xdHorner A (n - 1) =
      ∑ l ∈ range n, A.charpoly.coeff (l + 1) • A ^ (l + 1) := by
    unfold xdHorner
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun l => A.charpoly.coeff (l + 1) • A ^ (l + 1)) n]
    refine Finset.sum_congr (by congr 1; omega) fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Matrix.mul_smul, ← pow_succ']
    have e2 : n - 1 - i + 1 = n - i := by omega
    rw [e2]
  rw [key]
  simpa [Algebra.smul_def] using h0

end GwExponent.Algebra

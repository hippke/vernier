-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdRankGen
import GwExponent.Algebra.XdBase
import GwExponent.Algebra.XdEntropy
import GwExponent.Algebra.XdWindow

/-!
# Xd: the determinant has exponential split rank (package `XdRank`; headline half 1)

Source: MSR.md sect. 3, Theorem D with `b = 8`, `k_L = 32`, `κ = 2⌊J/3⌋`, and Cor D.1; CONJD.md sect. 0 item 2
(tightness: `sr ≤ 3 binom(3m, m)` for the two-level row Laplace rule, Prop U; NOT formalised).

Statements (`48 ≤ J ≤ jhi`, `m := J / 3`, letters `ι` with `e : DLet J ↪ ι`, the cube function `xdDetFn e`):
* `xd_det_srRank_choose`: `binom(3m, m - 3) ≤ (m + 4) · srRank 8 jhi (xdDetFn e)`.
* `xd_det_srRank`: `27^m ≤ 27 (3m + 1)(m + 4) 4^m · srRank 8 jhi (xdDetFn e)`, i.e.
  `sr(det_J) ≥ (27/4)^⌊J/3⌋ / (27 (3m+1)(m+4)) = 2^((0.918 - o(1)) J)`.
`srRank 8 jhi` is exactly the notion of `srRank_lower_asymp` (SrMain; there `jhi = jHi (hPow a m) m`), for every
`jhi ≥ J`.

Proof plan (about 60 lines).
* `xd_det_srRank_choose`: `m ≥ 16` (`omega` from `48 ≤ J`), `3m ≤ J`, `2m < J`, `kLeaf 8 = 32 ≤ 2m` (`kLeaf`, `omega`).
  `hS := xd_srRank_ge (b := 8) (κ := 2m) (by norm_num) e (xdDetFn e) (xd_matchFull_det e) hJ _ _`:
  `J! ≤ sr · S`. `hW := xd_win_sum (by omega) h3m`: `binom · S ≤ (m+4) J!`. Then
  `binom · J! ≤ binom · sr · S = sr · (binom · S) ≤ sr · (m+4) · J!` (`Nat.mul_le_mul_left`, `mul_comm`, `mul_assoc`),
  cancel `J! > 0` (`Nat.le_of_mul_le_mul_right`, `Nat.factorial_pos`).
* `xd_det_srRank`: `xd_entropy m`, `xd_choose_shift (by omega)`, `xd_det_srRank_choose`; chain with
  `Nat.mul_le_mul_left` and `ring_nf`/`nlinarith` in `ℕ` (or `calc` with explicit `mul_assoc`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_det_srRank_choose (e : DLet J ↪ ι) {jhi : ℕ} (hJ48 : 48 ≤ J) (hJ : J ≤ jhi) :
    (3 * (J / 3)).choose (J / 3 - 3) ≤ (J / 3 + 4) * srRank 8 jhi (xdDetFn e) := by
  have hm : 16 ≤ J / 3 := by omega
  have h3m : 3 * (J / 3) ≤ J := Nat.mul_div_le J 3
  -- split rank bound at the middle level `κ = 2m`: `J! ≤ sr · S`
  have hS := xd_srRank_ge (b := 8) (κ := 2 * (J / 3)) (by norm_num) e (xdDetFn e)
    (xd_matchFull_det e) hJ (by unfold kLeaf; omega) (by omega)
  -- window sum bound: `binom(3m, m-3) · S ≤ (m+4) · J!`
  have hW := xd_win_sum (J := J) (m := J / 3) (by omega) h3m
  refine Nat.le_of_mul_le_mul_left (c := J.factorial) ?_ (Nat.factorial_pos J)
  calc J.factorial * (3 * (J / 3)).choose (J / 3 - 3)
      ≤ (srRank 8 jhi (xdDetFn e) * ∑ k ∈ dbarWin 8 8 (2 * (J / 3)),
          k.factorial * (J - k).factorial) * (3 * (J / 3)).choose (J / 3 - 3) :=
        Nat.mul_le_mul_right _ hS
    _ = srRank 8 jhi (xdDetFn e) * ((3 * (J / 3)).choose (J / 3 - 3) *
          ∑ k ∈ dbarWin 8 8 (2 * (J / 3)), k.factorial * (J - k).factorial) := by ring
    _ ≤ srRank 8 jhi (xdDetFn e) * ((J / 3 + 4) * J.factorial) :=
        Nat.mul_le_mul_left _ hW
    _ = J.factorial * ((J / 3 + 4) * srRank 8 jhi (xdDetFn e)) := by ring

theorem xd_det_srRank (e : DLet J ↪ ι) {jhi : ℕ} (hJ48 : 48 ≤ J) (hJ : J ≤ jhi) :
    27 ^ (J / 3) ≤
      27 * (3 * (J / 3) + 1) * (J / 3 + 4) * 4 ^ (J / 3) * srRank 8 jhi (xdDetFn e) := by
  have hm : 16 ≤ J / 3 := by omega
  have hent := xd_entropy (J / 3)
  have hshift := xd_choose_shift (m := J / 3) (by omega)
  have hch := xd_det_srRank_choose e hJ48 hJ
  calc 27 ^ (J / 3)
      ≤ (3 * (J / 3) + 1) * 4 ^ (J / 3) * (3 * (J / 3)).choose (J / 3) := hent
    _ ≤ (3 * (J / 3) + 1) * 4 ^ (J / 3) * (27 * (3 * (J / 3)).choose (J / 3 - 3)) :=
        Nat.mul_le_mul_left _ hshift
    _ ≤ (3 * (J / 3) + 1) * 4 ^ (J / 3) * (27 * ((J / 3 + 4) * srRank 8 jhi (xdDetFn e))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch)
    _ = 27 * (3 * (J / 3) + 1) * (J / 3 + 4) * 4 ^ (J / 3) * srRank 8 jhi (xdDetFn e) := by ring

end GwExponent.Algebra

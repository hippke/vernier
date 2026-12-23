-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDet
import GwExponent.Algebra.TenDetRow
import GwExponent.Algebra.TenChirp

/-!
# Sums of row-coloured determinants for the chirp (package `TenDetChirp`)

`q = |T|` determinants of size `j ≥ 1`. Determinant `t` has its own pairwise disjoint row classes `C t r` (colourings of
different determinants arbitrary), entries `F t r c` functions of `x_{C t r}` of degree `≤ k0` (any such functions:
matched filters or partial scores on class `r`, low-degree gates). If `p = ∑_t det(F t)` is a `(c, K)`-spread detector for
the chirp with `c > 0`, `Var₀ p > 0` and root cancellation constant `N0 > 0`, then
  `9/(16K) · log(1 + (c/(4 N0))²)⁸ ≤ q · j⁹ · j⁸ · k0¹⁵ · (729 Cbox8/m⁶) · ∑_{k=1}^{k0} (h^{2k}/k!)⁸`.
No hypothesis on the chirp. Covers `det_j` itself and every matching-supported polynomial with rows on letter rows
(via `tensor_sum_lower_chirp` directly).
Source: DETQ.md sect. 1, Thm S, Instances (first item, `d = j`); sect. 3.

Proof plan. For every `t ∈ T` and row `r`, `ten_det_row` applied to `a = F t r` gives `R t r ≤ j` and `v t r` with
`OrthRow (C t r) k0 (v t r)` and `F t r c ∈ rowSpace (v t r)` (choose with `Classical.choose` on
`∀ t r, ∃ R v, t ∈ T → …`, using `by_cases ht : t ∈ T` and a dummy `R = 0` otherwise). Then
`detFun (F t) ∈ tenSpan univ (fun r => rowSpace (v t r))` (`detFun_mem_tenSpan`), and `tensor_sum_lower_chirp` with
`s t = univ`, `J = d = j`, `(univ : Finset (Fin j)).card = j` (`Finset.card_univ`, `Fintype.card_fin`),
`Φ t = detFun (F t)`. The right side matches after `ring` (`j⁹ · j⁸`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {π : Type*} [DecidableEq π]

theorem det_sum_lower_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j k0 : ℕ} (hj : 1 ≤ j) (T : Finset π)
    (F : π → Fin j → Fin j → (CIdx m → Bool) → ℝ) (C : π → Fin j → Finset (CIdx m))
    (hdisj : ∀ t ∈ T, ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint (C t))
    (hdep : ∀ t ∈ T, ∀ r c, DepOn (C t r) (F t r c)) (hdeg : ∀ t ∈ T, ∀ r c, DegLe k0 (F t r c))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, detFun (F t) x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (detFun (F t))) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (j : ℝ) ^ 17 * (k0 : ℝ) ^ 15 * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
        ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8 := by
  -- Each row `r` of determinant `t` gets an orthonormal centred basis `v t r` of its row span (`ten_det_row`),
  -- with at most `j` vectors. Rows of `t ∉ T` are irrelevant and get the empty basis.
  have key : ∀ (t : π) (r : Fin j), ∃ (R : ℕ) (v : Fin R → (CIdx m → Bool) → ℝ), t ∈ T →
      R ≤ j ∧ OrthRow (C t r) k0 v ∧ ∀ c, F t r c ∈ rowSpace v := by
    intro t r
    by_cases ht : t ∈ T
    · obtain ⟨R, v, hR, hO, hmem⟩ := ten_det_row (C := C t r) (k0 := k0) (M := j) (fun c => F t r c)
        (fun c => hdep t ht r c) (fun c => hdeg t ht r c)
      exact ⟨R, v, fun _ => ⟨hR, hO, hmem⟩⟩
    · exact ⟨0, fun i => Fin.elim0 i, fun h' => absurd h' ht⟩
  choose R v hRv using key
  have hv : ∀ t ∈ T, ∀ r ∈ (univ : Finset (Fin j)), OrthRow (C t r) k0 (v t r) :=
    fun t ht r _ => (hRv t r ht).2.1
  have hR : ∀ t ∈ T, ∀ r ∈ (univ : Finset (Fin j)), R t r ≤ j :=
    fun t ht r _ => (hRv t r ht).1
  have hJ : ∀ t ∈ T, (univ : Finset (Fin j)).card ≤ j :=
    fun _ _ => le_of_eq (by simp)
  have hΦ : ∀ t ∈ T, detFun (F t) ∈ tenSpan (univ : Finset (Fin j)) (fun r => rowSpace (v t r)) :=
    fun t ht => detFun_mem_tenSpan (F t) (fun r => rowSpace (v t r)) (fun r c => (hRv t r ht).2.2 c)
  have hmain := tensor_sum_lower_chirp m hm h (k0 := k0) (d := j) (J := j) hj T (fun _ => univ) C hdisj
    R v hv hR hJ (fun t => detFun (F t)) hΦ p hp hc hN0 hσ hroot hsp
  refine le_trans hmain (le_of_eq ?_)
  ring

end GwExponent.Algebra

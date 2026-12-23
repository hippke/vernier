-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxMode

/-!
# Rmx: orthogonal telescoping of mode projections (package 2)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (iii). If every single mode projection moves `T` by at most `δ`
(`rmxN2 (T - P_c T) ≤ δ2`), then the composite of the projections of a list `l` moves it by at most
`length l · δ2` (squared), and the difference is the sum of the `length l` telescoping pieces `rmxTele`.

## Proof plan (induction on `l`)
* `rmxTele_length`: `simp [rmxTele, List.length_map]` with the induction hypothesis.
* `rmxTele_sum`: `rmxTele (c :: l) T = (T - P_c T) :: map P_c (rmxTele l T)`; `List.sum_cons`; the sum of the map is
  `P_c (sum (rmxTele l T)) = P_c (T - P_l T)` (prove `P_c` commutes with list sums: `rmxMode_sub` and
  `rmxMode c a 0 = 0`, or an auxiliary induction with `rmxMode_add`, proved like `rmxMode_sub`), so the total is
  `T - P_c T + P_c T - P_c (P_l T)`; `abel`/`ring` after `rmxMode_sub`.
* `rmxN2_sub_projList`: `T - P_c (P_l T) = (T - P_c T) + P_c (T - P_l T)` (by `rmxMode_sub`, `funext`, `ring`);
  the two summands are orthogonal by `rmxIn_sub_mode`; `rmxN2_add_of_orth`; then `rmxN2 (P_c (T - P_l T)) ≤
  rmxN2 (T - P_l T)` (`rmxN2_mode_le`) and the induction hypothesis; `push_cast; linarith`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]

/-- The zero tensor is killed by a mode operator. -/
private theorem rmxMode_zero' (c : ι) (a : V c → ℝ) :
    rmxMode c a (0 : (∀ j, V j) → ℝ) = 0 := by
  funext x
  simp [rmxMode]

/-- The mode operator is additive. -/
private theorem rmxMode_add' (c : ι) (a : V c → ℝ) (T S : (∀ j, V j) → ℝ) :
    rmxMode c a (T + S) = rmxMode c a T + rmxMode c a S := by
  funext x
  simp only [rmxMode, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The mode operator commutes with finite sums of tensors. -/
private theorem rmxMode_list_sum (c : ι) (a : V c → ℝ) (L : List ((∀ j, V j) → ℝ)) :
    (L.map (rmxMode c a)).sum = rmxMode c a L.sum := by
  induction L with
  | nil => simp [rmxMode_zero']
  | cons S L ih => simp [List.sum_cons, rmxMode_add', ih]

theorem rmxTele_length (a : ∀ c, V c → ℝ) (l : List ι) (T : (∀ j, V j) → ℝ) :
    (rmxTele a l T).length = l.length := by
  induction l with
  | nil => simp [rmxTele]
  | cons c l ih => simp [rmxTele, ih]

theorem rmxTele_sum (a : ∀ c, V c → ℝ) (l : List ι) (T : (∀ j, V j) → ℝ) :
    (rmxTele a l T).sum = T - rmxProjList a l T := by
  induction l with
  | nil => simp [rmxTele, rmxProjList]
  | cons c l ih =>
    simp only [rmxTele, rmxProjList, List.sum_cons]
    rw [rmxMode_list_sum, ih, rmxMode_sub]
    ring

theorem rmxN2_sub_projList (a : ∀ c, V c → ℝ) (ha : ∀ c, RmxUnit (a c)) (l : List ι) (T : (∀ j, V j) → ℝ)
    (δ2 : ℝ) (hδ : ∀ c ∈ l, rmxN2 (T - rmxMode c (a c) T) ≤ δ2) :
    rmxN2 (T - rmxProjList a l T) ≤ (l.length : ℝ) * δ2 := by
  induction l with
  | nil => simp [rmxProjList, rmxN2]
  | cons c l ih =>
    have hdec : T - rmxProjList a (c :: l) T
        = (T - rmxMode c (a c) T) + rmxMode c (a c) (T - rmxProjList a l T) := by
      simp only [rmxProjList]
      rw [rmxMode_sub]
      ring
    have horth : rmxIn (T - rmxMode c (a c) T) (rmxMode c (a c) (T - rmxProjList a l T)) = 0 :=
      rmxIn_sub_mode c (a c) (ha c) T (T - rmxProjList a l T)
    have h1 : rmxN2 (T - rmxMode c (a c) T) ≤ δ2 := hδ c (List.mem_cons_self ..)
    have h2 : rmxN2 (rmxMode c (a c) (T - rmxProjList a l T)) ≤ rmxN2 (T - rmxProjList a l T) :=
      rmxN2_mode_le c (a c) (ha c) (T - rmxProjList a l T)
    have h3 : rmxN2 (T - rmxProjList a l T) ≤ (l.length : ℝ) * δ2 :=
      ih (fun d hd => hδ d (List.mem_cons_of_mem c hd))
    rw [hdec, rmxN2_add_of_orth _ _ horth, List.length_cons]
    push_cast
    nlinarith

end GwExponent.Algebra

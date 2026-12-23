-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrSetEval
import GwExponent.Algebra.SrPartition
import GwExponent.Algebra.TreeMultinom

/-!
# Schur restrictions decompose and contract (package `SrDecomp`; BLOCKSYS Lemma 1 for 0/1 weights, size form)

Source: BLOCKSYS.md sect. 2, Lemma 1 (i)-(iii) with `w_π = 1_{Ω_π}` and Thm 2 (B1), (B3).
* `sr_decomp`: for an admissible rule, `kLeaf b ≤ k ≤ jhi` and `x ∈ setSub k`: the decomposition identity of
  `SplitSys` with the Schur maps, `x(y^{⊗k}) = ∑_{f ∈ [b,b+6]} w1 k f (srD1 x)(y^{⊗k}) +
  ∑_{f < b} ∑_{k1} w2 k f k1 (srD2 x)(y^{⊗k})`.
* `sr_norm1` / `sr_norm2`: `w1 k f ‖srD1 x‖² ≤ ‖x‖²` (`f ≤ k`), `w2 k f k1 ‖srD2 x‖² ≤ ‖x‖²` (`f + k1 ≤ k`),
  for every rule (no admissibility needed): Lemma 1 (iii), `sqrt(ω(π)) ‖D_π x‖ ≤ ‖x‖`, so `N_b = 1`.

Proof plan. `obtain ⟨g, hg⟩ := hx`.
* `sr_decomp`: `srSet_tEval hg y` on the left. On the right, `srD1 δ k f = srMask δ k f (k - f)` (`rfl`) and
  `srMask_tEval δ (h : f + ((k - f) + 0) = k) hg y` (`f ≤ b + 6 < kLeaf b ≤ k`), `w1_mul` (TreeMultinom) and
  `Nat.factorial_zero` turn `w1 k f · f! (k-f)! 0!` into `k!`; `srMask_tEval δ (h : f + (k1 + (k - f - k1)) = k)`
  with `w2_mul` turn each case-2 term into `k! ∑_M [class] g M y^M` (`f + k1 ≤ k` from `k1 ≤ k - f - 8` and
  `8 ≤ k1`: if `k - f - 8 < 8` the index set is empty). Exchange sums (`Finset.sum_comm`, `Finset.mul_sum`), collect
  `∑_M g M y^M · (∑ indicators)` (`ite_mul`/`Finset.sum_ite`-type rewrites: `[c] a = a · [c]`) and use
  `srClass_partition` for each `M ∈ powersetCard k univ` (`mem_powersetCard`: `M.card = k`; admissibility from `hδ`).
* `sr_norm1`/`sr_norm2`: `srMask_tNormSq` and `srSet_tNormSq`; `w·f!k1!k2! = k!` (`w1_mul`, `w2_mul`); then
  `∑_M [class] g M² ≤ ∑_M g M²` termwise (`Finset.sum_le_sum`, `split_ifs`, `sq_nonneg`), times `k! ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Case-1 term: `w1 k f` times the evaluation of `srD1` is `k!` times the class-restricted sum over `|M| = k`. -/
private lemma case1_eval (δ : Finset ι → SrDatum ι) {k f : ℕ} (hf : f ≤ k) {x : (Fin k → ι) → ℝ}
    {g : Finset ι → ℝ} (hx : SetForm x g) (y : ι → ℝ) :
    (w1 k f : ℝ) * tEval (srD1 δ k f x) y =
      (k.factorial : ℝ) * ∑ M ∈ (univ : Finset ι).powersetCard k,
        (if SrClass δ M f (k - f) 0 then g M * ∏ i ∈ M, y i else 0) := by
  have h : f + ((k - f) + 0) = k := by omega
  show (w1 k f : ℝ) * tEval (srMask δ k f (k - f) x) y = _
  rw [srMask_tEval δ h hx y, ← w1_mul hf]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  ring

open Classical in
/-- Case-2 term: `w2 k f k1` times the evaluation of `srD2` is `k!` times the class-restricted sum over `|M| = k`. -/
private lemma case2_eval (δ : Finset ι → SrDatum ι) {k f k1 : ℕ} (hf : f + k1 ≤ k) {x : (Fin k → ι) → ℝ}
    {g : Finset ι → ℝ} (hx : SetForm x g) (y : ι → ℝ) :
    (w2 k f k1 : ℝ) * tEval (srD2 δ k f k1 x) y =
      (k.factorial : ℝ) * ∑ M ∈ (univ : Finset ι).powersetCard k,
        (if SrClass δ M f k1 (k - f - k1) then g M * ∏ i ∈ M, y i else 0) := by
  have h : f + (k1 + (k - f - k1)) = k := by omega
  show (w2 k f k1 : ℝ) * tEval (srMask δ k f k1 x) y = _
  rw [srMask_tEval δ h hx y, ← w2_mul hf]
  ring

open Classical in
/-- Case-1 norm: `w1 k f ‖srD1 x‖²` is `k!` times a sub-sum of `∑ g²`, hence at most `‖x‖²`. -/
private lemma case1_norm_le (δ : Finset ι → SrDatum ι) {k f : ℕ} (hf : f ≤ k) {x : (Fin k → ι) → ℝ}
    {g : Finset ι → ℝ} (hx : SetForm x g) :
    (w1 k f : ℝ) * tNormSq (srD1 δ k f x) ≤ tNormSq x := by
  have h : f + ((k - f) + 0) = k := by omega
  show (w1 k f : ℝ) * tNormSq (srMask δ k f (k - f) x) ≤ tNormSq x
  rw [srMask_tNormSq δ h hx, srSet_tNormSq hx, ← w1_mul hf]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  have hsum : ∑ M ∈ (univ : Finset ι).powersetCard k,
      (if SrClass δ M f (k - f) 0 then g M ^ 2 else 0) ≤
      ∑ M ∈ (univ : Finset ι).powersetCard k, g M ^ 2 :=
    Finset.sum_le_sum fun M _ => by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have hpos : (0 : ℝ) ≤ (w1 k f : ℝ) * ((f.factorial : ℝ) * ((k - f).factorial : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hpos]

open Classical in
/-- Case-2 norm: `w2 k f k1 ‖srD2 x‖²` is `k!` times a sub-sum of `∑ g²`, hence at most `‖x‖²`. -/
private lemma case2_norm_le (δ : Finset ι → SrDatum ι) {k f k1 : ℕ} (hf : f + k1 ≤ k)
    {x : (Fin k → ι) → ℝ} {g : Finset ι → ℝ} (hx : SetForm x g) :
    (w2 k f k1 : ℝ) * tNormSq (srD2 δ k f k1 x) ≤ tNormSq x := by
  have h : f + (k1 + (k - f - k1)) = k := by omega
  show (w2 k f k1 : ℝ) * tNormSq (srMask δ k f k1 x) ≤ tNormSq x
  rw [srMask_tNormSq δ h hx, srSet_tNormSq hx, ← w2_mul hf]
  have hsum : ∑ M ∈ (univ : Finset ι).powersetCard k,
      (if SrClass δ M f k1 (k - f - k1) then g M ^ 2 else 0) ≤
      ∑ M ∈ (univ : Finset ι).powersetCard k, g M ^ 2 :=
    Finset.sum_le_sum fun M _ => by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have hpos : (0 : ℝ) ≤ (w2 k f k1 : ℝ) *
      ((f.factorial : ℝ) * ((k1.factorial : ℝ) * ((k - f - k1).factorial : ℝ))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hpos]

open Classical in
/-- On one letter set `M` of size `k`, the class-restricted contributions of all split classes add up to `g M ∏ y`. -/
private lemma sum_classes_eq {δ : Finset ι → SrDatum ι} {b jhi k : ℕ} (hδ : IsSrRule b jhi δ)
    (hk : kLeaf b ≤ k) (hkj : k ≤ jhi) (g : Finset ι → ℝ) (y : ι → ℝ) {M : Finset ι}
    (hM : M ∈ (univ : Finset ι).powersetCard k) :
    (∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then g M * ∏ i ∈ M, y i else 0)) +
      ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        (if SrClass δ M f k1 (k - f - k1) then g M * ∏ i ∈ M, y i else 0) = g M * ∏ i ∈ M, y i := by
  have hMk : M.card = k := (mem_powersetCard.mp hM).2
  have hadm : SrAdm b M (δ M) := hδ M (by rw [hMk]; exact hk) (by rw [hMk]; exact hkj)
  have hp := srClass_partition δ hMk hadm
  calc _ = (g M * ∏ i ∈ M, y i) * ((∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then (1 : ℝ) else 0)) +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (if SrClass δ M f k1 (k - f - k1) then (1 : ℝ) else 0)) := by
        simp only [mul_add, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    _ = g M * ∏ i ∈ M, y i := by rw [hp, mul_one]

open Classical in
theorem sr_decomp {δ : Finset ι → SrDatum ι} {b jhi k : ℕ} (hδ : IsSrRule b jhi δ) (hk : kLeaf b ≤ k)
    (hkj : k ≤ jhi) {x : (Fin k → ι) → ℝ} (hx : x ∈ setSub k) (y : ι → ℝ) :
    tEval x y =
      ∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * tEval (srD1 δ k f x) y +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (w2 k f k1 : ℝ) * tEval (srD2 δ k f k1 x) y := by
  obtain ⟨g, hg⟩ := hx
  have hk' : 2 * b + 16 ≤ k := hk
  rw [srSet_tEval hg y, Finset.sum_congr rfl fun f hf => case1_eval δ (by have := mem_Icc.mp hf; omega) hg y,
    Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun k1 hk1 =>
      case2_eval δ (by have := mem_range.mp hf; have := mem_Icc.mp hk1; omega) hg y]
  have hfin : ∑ M ∈ (univ : Finset ι).powersetCard k, g M * ∏ i ∈ M, y i =
      ∑ M ∈ (univ : Finset ι).powersetCard k,
        ((∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then g M * ∏ i ∈ M, y i else 0)) +
          ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
            (if SrClass δ M f k1 (k - f - k1) then g M * ∏ i ∈ M, y i else 0)) :=
    Finset.sum_congr rfl fun M hM => (sum_classes_eq hδ hk hkj g y hM).symm
  have hswap1 : ∑ M ∈ (univ : Finset ι).powersetCard k, ∑ f ∈ Icc b (b + 6),
      (if SrClass δ M f (k - f) 0 then g M * ∏ i ∈ M, y i else 0) =
      ∑ f ∈ Icc b (b + 6), ∑ M ∈ (univ : Finset ι).powersetCard k,
        (if SrClass δ M f (k - f) 0 then g M * ∏ i ∈ M, y i else 0) := Finset.sum_comm
  have hswap2 : ∑ M ∈ (univ : Finset ι).powersetCard k, ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
      (if SrClass δ M f k1 (k - f - k1) then g M * ∏ i ∈ M, y i else 0) =
      ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), ∑ M ∈ (univ : Finset ι).powersetCard k,
        (if SrClass δ M f k1 (k - f - k1) then g M * ∏ i ∈ M, y i else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
  rw [hfin, Finset.sum_add_distrib, hswap1, hswap2]
  simp only [mul_add, Finset.mul_sum]

open Classical in
theorem sr_norm1 (δ : Finset ι → SrDatum ι) {k f : ℕ} (hf : f ≤ k) {x : (Fin k → ι) → ℝ}
    (hx : x ∈ setSub k) : (w1 k f : ℝ) * tNormSq (srD1 δ k f x) ≤ tNormSq x := by
  obtain ⟨g, hg⟩ := hx
  exact case1_norm_le δ hf hg

open Classical in
theorem sr_norm2 (δ : Finset ι → SrDatum ι) {k f k1 : ℕ} (hf : f + k1 ≤ k) {x : (Fin k → ι) → ℝ}
    (hx : x ∈ setSub k) : (w2 k f k1 : ℝ) * tNormSq (srD2 δ k f k1 x) ≤ tNormSq x := by
  obtain ⟨g, hg⟩ := hx
  exact case2_norm_le δ hf hg

end GwExponent.Algebra

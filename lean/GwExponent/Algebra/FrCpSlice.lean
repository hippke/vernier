-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrCpTransv
import GwExponent.Algebra.StrMask

/-!
# Slices of a placed colour product under the halving rule (package `FrCpSlice`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "the K_1-marginal of D_pi applied to ∑_θ c_θ ∏_{c ∈ T} l_(θ,c) is
spanned by {∏_{c ∈ T_1} l_(θ,c) : θ}" — here exactly, per generator, as a scalar multiple of the child product.

Statements (`x = cpTen col a0 lo hi k`, `k = hi - lo ≥ 16`, `mid = lo + (k + 1)/2`, any fallback `δ0`).
* `cpTen_eq_zero_of_ne`: `k ≠ hi - lo` ⇒ `cpTen col a0 lo hi k = 0`.
* `cp_slice1_zero`: `1 ≤ f` ⇒ `srD1 (cpRule col δ0) k f x = 0` (the rule has no free letters on transversals).
* `cp_slice2_left`: for `h : f + (k1 + k2) = k`, `u`, `v2`: the slice `v1 ↦ srD2 (cpRule col δ0) k f k1 x
  (catW h u (Fin.append v1 v2))` equals `(if f = 0 ∧ k1 = (k+1)/2 then cpTen col a0 mid hi k2 v2 else 0) •
  cpTen col a0 lo mid k1`.
* `cp_slice2_right`: the slice in `v2` at fixed `v1` equals `(if f = 0 ∧ k1 = (k+1)/2 then cpTen col a0 lo mid k1 v1
  else 0) • cpTen col a0 mid hi k2`.

Proof plan. Write `w = catW h u (Fin.append v1 v2)`. `srD1`/`srD2` are masks (`srMask`, `LinearMap.pi_apply`,
`LinearMap.proj_apply`): value `= if srMaskP … w then x w else 0`. Key fact: if `x w ≠ 0` then `w` is injective and
`M := univ.image w` is a transversal of `[lo, hi)` (`unfold cpTen cpCoef`, `split_ifs`), so by `cp_transv_rule`
`cpRule col δ0 M = ⟨∅, cpFirst col M, M \ cpFirst col M⟩`.
* `cpTen_eq_zero_of_ne`: for injective `w`, `(univ.image w).card = k` (`card_image_of_injective`, `card_fin`), so the
  first conjunct of `IsTransv` fails.
* `cp_slice1_zero`: if the mask held with `x w ≠ 0`, then `∅ = (srRows k 0 f).image w`, but row `0` lies in
  `srRows k 0 f` (`1 ≤ f ≤ k`; if `f > k` the class is empty anyway: `srRows k 0 f` still contains `⟨0, _⟩` as
  `k ≥ 16`), contradiction (`Finset.image_nonempty`). So every entry is `0` (`funext`, `LinearMap.ext`).
* `cp_slice2_left` (`funext v1`, `Pi.smul_apply`, `smul_eq_mul`). Case `f = 0 ∧ k1 = (k+1)/2` (`subst`): `catW h u`
  with `f = 0` is `Fin.append v1 v2` up to `Fin.cast` (StrMask's `image_catW`, `injective_catW` / `image_append`,
  `injective_append`). (a) If `v1`, `v2` are injective transversals of `[lo, mid)`, `[mid, hi)`: `cp_transv_union`
  gives that `w` is injective (disjoint images) with `M = img v1 ∪ img v2` a transversal and
  `cpFirst col M = M.filter (col · < mid) = img v1` (`cp_transv_rule`, `cp_transv_union`), so the mask holds
  (rows `[0,0)` empty, rows `[0,k1)` ↦ `img v1`, rows `[k1,k)` ↦ `img v2`), and `x w = ∏_M a0 = (∏_{img v1} a0) *
  (∏_{img v2} a0)` (`prod_union`), which is the right side. (b) Otherwise the right side is `0`; if `x w ≠ 0` and
  the mask held, then `img v1 = cpFirst col M` and `img v2 = M \ cpFirst col M` (mask), both transversals by
  `cp_transv_rule`, and `v1`, `v2` injective (restrictions of the injective `w`), contradicting (b).
  Case `¬(f = 0 ∧ k1 = (k+1)/2)`: if the mask held with `x w ≠ 0`, then `f = 0` (as in `cp_slice1_zero`) and
  `k1 = |img v1| = |cpFirst col M| = (k+1)/2` (`cp_transv_rule`, `IsTransv.1`), contradiction; so both sides `0`.
* `cp_slice2_right`: the same computation with the roles of `v1` and `v2` exchanged.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mask evaluation where the mask holds: `srMask` returns the entry. -/
private theorem srMask_apply_pos {δ : Finset ι → SrDatum ι} {k f k1 : ℕ} {x : (Fin k → ι) → ℝ}
    {w : Fin k → ι} (h : srMaskP δ k f k1 w) : srMask δ k f k1 x w = x w := by
  unfold srMask
  simp only [LinearMap.pi_apply, if_pos h, LinearMap.proj_apply]

/-- Mask evaluation where the mask fails: `srMask` returns `0`. -/
private theorem srMask_apply_neg {δ : Finset ι → SrDatum ι} {k f k1 : ℕ} {x : (Fin k → ι) → ℝ}
    {w : Fin k → ι} (h : ¬ srMaskP δ k f k1 w) : srMask δ k f k1 x w = 0 := by
  unfold srMask
  simp only [LinearMap.pi_apply, if_neg h, LinearMap.zero_apply]

/-- A nonzero placed product lives on an injective word whose image is a transversal of `[lo, hi)`. -/
private theorem cpTen_ne_zero {col : ι → ℕ} {a0 : ι → ℝ} {lo hi k : ℕ} {w : Fin k → ι}
    (h : cpTen col a0 lo hi k w ≠ 0) : Function.Injective w ∧ IsTransv col lo hi (univ.image w) := by
  by_contra hc
  apply h
  unfold cpTen cpCoef
  by_cases hinj : Function.Injective w
  · by_cases ht : IsTransv col lo hi (univ.image w)
    · exact absurd ⟨hinj, ht⟩ hc
    · simp [hinj, ht]
  · simp [hinj]

/-- On an injective word with transversal image the placed product is the product of the weights. -/
private theorem cpTen_of_transv {col : ι → ℕ} {a0 : ι → ℝ} {lo hi k : ℕ} {v : Fin k → ι}
    (hinj : Function.Injective v) (hT : IsTransv col lo hi (univ.image v)) :
    cpTen col a0 lo hi k v = ∏ i ∈ univ.image v, a0 i := by
  show (if Function.Injective v then cpCoef col lo hi a0 (univ.image v) else 0) = _
  rw [if_pos hinj]
  unfold cpCoef
  rw [if_pos hT]

/-- A transversal of `[a, b)` indexed by `Fin k'` with `b - a = k'` is injective. -/
private theorem inj_of_transv {col : ι → ℕ} {a b k' : ℕ} {v : Fin k' → ι}
    (hT : IsTransv col a b (univ.image v)) (hc : b - a = k') : Function.Injective v := by
  have hcard : (univ.image v).card = (univ : Finset (Fin k')).card := by
    rw [hT.1, card_univ, Fintype.card_fin, hc]
  have hinj := card_image_iff.mp hcard
  intro x y hxy
  exact hinj (mem_coe.2 (mem_univ x)) (mem_coe.2 (mem_univ y)) hxy

theorem cpTen_eq_zero_of_ne (col : ι → ℕ) (a0 : ι → ℝ) {lo hi k : ℕ} (hk : k ≠ hi - lo) :
    cpTen col a0 lo hi k = 0 := by
  funext w
  simp only [Pi.zero_apply]
  by_contra hw
  obtain ⟨hinj, ht⟩ := cpTen_ne_zero hw
  apply hk
  have hc : (univ.image w).card = hi - lo := ht.1
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hc
  exact hc

theorem cp_slice1_zero (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (hf : 1 ≤ f) :
    srD1 (cpRule col δ0) k f (cpTen col a0 lo hi k) = 0 := by
  unfold srD1
  funext w
  simp only [Pi.zero_apply]
  by_cases hm : srMaskP (cpRule col δ0) k f (k - f) w
  · rw [srMask_apply_pos hm]
    by_contra hx
    obtain ⟨-, ht⟩ := cpTen_ne_zero hx
    obtain ⟨-, hδ⟩ := hm
    obtain ⟨-, -, -, hrule⟩ := cp_transv_rule col δ0 ht (by omega)
    rw [hrule] at hδ
    have hF : (∅ : Finset ι) = (srRows k 0 f).image w := congrArg SrDatum.F hδ
    have hmem : w ⟨0, by omega⟩ ∈ (srRows k 0 f).image w :=
      mem_image_of_mem w (by simp only [srRows, mem_filter, mem_univ, true_and]; omega)
    rw [← hF] at hmem
    simp at hmem
  · rw [srMask_apply_neg hm]

/-- Under the mask, a nonzero placed product forces `f = 0`, `k1 = (k+1)/2`, and the two children are
transversals of the two colour halves. -/
private theorem cp_mask_facts (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f k1 k2 : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι)
    (hm : srMaskP (cpRule col δ0) k f k1 (catW h u (Fin.append v1 v2)))
    (hx : cpTen col a0 lo hi k (catW h u (Fin.append v1 v2)) ≠ 0) :
    f = 0 ∧ k1 = (k + 1) / 2 ∧ IsTransv col lo (lo + (k + 1) / 2) (univ.image v1) ∧
      IsTransv col (lo + (k + 1) / 2) hi (univ.image v2) := by
  obtain ⟨hinj, hT⟩ := cpTen_ne_zero hx
  obtain ⟨-, hδ⟩ := hm
  obtain ⟨hF, hA, hB, hrule⟩ := cp_transv_rule col δ0 hT (by omega)
  rw [hrule] at hδ
  have hF0 : (∅ : Finset ι) = (srRows k 0 f).image (catW h u (Fin.append v1 v2)) :=
    congrArg SrDatum.F hδ
  have hA' : cpFirst col (univ.image (catW h u (Fin.append v1 v2))) =
      (srRows k f (f + k1)).image (catW h u (Fin.append v1 v2)) := congrArg SrDatum.A hδ
  have hB' : univ.image (catW h u (Fin.append v1 v2)) \
      cpFirst col (univ.image (catW h u (Fin.append v1 v2))) =
      (srRows k (f + k1) k).image (catW h u (Fin.append v1 v2)) := congrArg SrDatum.B hδ
  have hmid : lo + (hi - lo + 1) / 2 = lo + (k + 1) / 2 := by omega
  rw [hmid] at hA hB
  have hf0 : f = 0 := by
    by_contra hf
    have hmem : (catW h u (Fin.append v1 v2)) ⟨0, by omega⟩ ∈
        (srRows k 0 f).image (catW h u (Fin.append v1 v2)) :=
      mem_image_of_mem _ (by simp only [srRows, mem_filter, mem_univ, true_and]; omega)
    rw [← hF0] at hmem
    simp at hmem
  have hA1 : (srRows k f (f + k1)).image (catW h u (Fin.append v1 v2)) = univ.image v1 :=
    rowsIco_image_catW2 h u v1 v2
  have hB1 : (srRows k (f + k1) k).image (catW h u (Fin.append v1 v2)) = univ.image v2 := by
    have hset : srRows k (f + k1) k = rowsGe k (f + k1) := by
      ext r
      simp only [srRows, rowsGe, mem_filter, mem_univ, true_and]
      exact ⟨fun hr => hr.1, fun hr => ⟨hr, r.isLt⟩⟩
    rw [hset]
    exact rowsGe_image_catW2 h u v1 v2
  rw [hA1] at hA'
  rw [hA'] at hA
  rw [hB1] at hB'
  rw [hB'] at hB
  have hinj1 : Function.Injective v1 :=
    ((injective_append v1 v2).mp ((injective_catW h u (Fin.append v1 v2)).mp hinj).2.1).1
  have hk1 : k1 = (k + 1) / 2 := by
    have hc : (univ.image v1).card = lo + (k + 1) / 2 - lo := hA.1
    rw [card_image_of_injective _ hinj1, card_univ, Fintype.card_fin] at hc
    omega
  exact ⟨hf0, hk1, hA, hB⟩

/-- Off the case `f = 0`, `k1 = (k+1)/2` the slice map vanishes. -/
private theorem cp_core_neg (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f k1 k2 : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) (hc : ¬(f = 0 ∧ k1 = (k + 1) / 2)) :
    srD2 (cpRule col δ0) k f k1 (cpTen col a0 lo hi k) (catW h u (Fin.append v1 v2)) = 0 := by
  unfold srD2
  by_cases hm : srMaskP (cpRule col δ0) k f k1 (catW h u (Fin.append v1 v2))
  · rw [srMask_apply_pos hm]
    by_contra hx
    obtain ⟨h0, h1, -⟩ := cp_mask_facts col δ0 a0 hk h16 h u v1 v2 hm hx
    exact hc ⟨h0, h1⟩
  · rw [srMask_apply_neg hm]

/-- On the case `f = 0`, `k1 = (k+1)/2` the slice map is the product of the two placed children. -/
private theorem cp_core_pos (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f k1 k2 : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) (hc : f = 0 ∧ k1 = (k + 1) / 2) :
    srD2 (cpRule col δ0) k f k1 (cpTen col a0 lo hi k) (catW h u (Fin.append v1 v2)) =
      cpTen col a0 (lo + (k + 1) / 2) hi k2 v2 * cpTen col a0 lo (lo + (k + 1) / 2) k1 v1 := by
  obtain ⟨hf, hk1⟩ := hc
  subst hf
  subst hk
  have hmid_le : lo ≤ lo + (hi - lo + 1) / 2 := Nat.le_add_right _ _
  have hmid_le' : lo + (hi - lo + 1) / 2 ≤ hi := by omega
  by_cases hT : IsTransv col lo (lo + (hi - lo + 1) / 2) (univ.image v1) ∧
      IsTransv col (lo + (hi - lo + 1) / 2) hi (univ.image v2)
  · obtain ⟨hT1, hT2⟩ := hT
    have hinj1 : Function.Injective v1 := inj_of_transv hT1 (by omega)
    have hinj2 : Function.Injective v2 := inj_of_transv hT2 (by omega)
    obtain ⟨hdisj, hUT, -⟩ := cp_transv_union hmid_le hmid_le' hT1 hT2
    have hwinj : Function.Injective (catW h u (Fin.append v1 v2)) := by
      rw [injective_catW]
      refine ⟨by intro a; exact a.elim0, (injective_append v1 v2).mpr ⟨hinj1, hinj2, hdisj⟩, ?_⟩
      simp
    have himg : univ.image (catW h u (Fin.append v1 v2)) = univ.image v1 ∪ univ.image v2 := by
      rw [image_catW, image_append]
      simp
    have hUT' : IsTransv col lo hi (univ.image (catW h u (Fin.append v1 v2))) := by
      rw [himg]; exact hUT
    have hx : cpTen col a0 lo hi (hi - lo) (catW h u (Fin.append v1 v2)) =
        ∏ i ∈ univ.image v1 ∪ univ.image v2, a0 i := by
      rw [cpTen_of_transv hwinj hUT', himg]
    have hcf : cpFirst col (univ.image (catW h u (Fin.append v1 v2))) = univ.image v1 := by
      rw [(cp_transv_rule col δ0 hUT' (by omega)).1, himg, cp_transv_union hmid_le hmid_le' hT1 hT2 |>.2.2]
    have hBr : univ.image (catW h u (Fin.append v1 v2)) \
        cpFirst col (univ.image (catW h u (Fin.append v1 v2))) = univ.image v2 := by
      rw [hcf, himg, union_sdiff_cancel_left hdisj]
    have hE0 : (srRows (hi - lo) 0 0).image (catW h u (Fin.append v1 v2)) = ∅ := by
      simp [srRows]
    have hA1 : (srRows (hi - lo) 0 (0 + k1)).image (catW h u (Fin.append v1 v2)) = univ.image v1 :=
      rowsIco_image_catW2 h u v1 v2
    have hB1 : (srRows (hi - lo) (0 + k1) (hi - lo)).image (catW h u (Fin.append v1 v2)) =
        univ.image v2 := by
      have hset : srRows (hi - lo) (0 + k1) (hi - lo) = rowsGe (hi - lo) (0 + k1) := by
        ext r
        simp only [srRows, rowsGe, mem_filter, mem_univ, true_and]
        exact ⟨fun hr => hr.1, fun hr => ⟨hr, r.isLt⟩⟩
      rw [hset]
      exact rowsGe_image_catW2 h u v1 v2
    have hmask : srMaskP (cpRule col δ0) (hi - lo) 0 k1 (catW h u (Fin.append v1 v2)) := by
      unfold srMaskP
      refine ⟨hwinj, ?_⟩
      rw [(cp_transv_rule col δ0 hUT' (by omega)).2.2.2, hBr, hcf, hE0, hA1, hB1]
    unfold srD2
    rw [srMask_apply_pos hmask, hx, prod_union hdisj, cpTen_of_transv hinj2 hT2,
      cpTen_of_transv hinj1 hT1]
    exact mul_comm _ _
  · have hR : cpTen col a0 (lo + (hi - lo + 1) / 2) hi k2 v2 *
        cpTen col a0 lo (lo + (hi - lo + 1) / 2) k1 v1 = 0 := by
      by_contra hne
      obtain ⟨h2, h1⟩ := mul_ne_zero_iff.mp hne
      exact hT ⟨(cpTen_ne_zero h1).2, (cpTen_ne_zero h2).2⟩
    rw [hR]
    unfold srD2
    by_cases hm : srMaskP (cpRule col δ0) (hi - lo) 0 k1 (catW h u (Fin.append v1 v2))
    · rw [srMask_apply_pos hm]
      by_contra hx
      obtain ⟨-, -, h3, h4⟩ := cp_mask_facts col δ0 a0 rfl h16 h u v1 v2 hm hx
      exact hT ⟨h3, h4⟩
    · rw [srMask_apply_neg hm]

theorem cp_slice2_left (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f k1 k2 : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (h : f + (k1 + k2) = k) (u : Fin f → ι) (v2 : Fin k2 → ι) :
    (fun v1 => srD2 (cpRule col δ0) k f k1 (cpTen col a0 lo hi k) (catW h u (Fin.append v1 v2))) =
      (if f = 0 ∧ k1 = (k + 1) / 2 then cpTen col a0 (lo + (k + 1) / 2) hi k2 v2 else 0) •
        cpTen col a0 lo (lo + (k + 1) / 2) k1 := by
  funext v1
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hc : f = 0 ∧ k1 = (k + 1) / 2
  · rw [if_pos hc]
    exact cp_core_pos col δ0 a0 hk h16 h u v1 v2 hc
  · rw [if_neg hc, zero_mul]
    exact cp_core_neg col δ0 a0 hk h16 h u v1 v2 hc

theorem cp_slice2_right (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (a0 : ι → ℝ) {lo hi k f k1 k2 : ℕ}
    (hk : k = hi - lo) (h16 : 16 ≤ k) (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι) :
    (fun v2 => srD2 (cpRule col δ0) k f k1 (cpTen col a0 lo hi k) (catW h u (Fin.append v1 v2))) =
      (if f = 0 ∧ k1 = (k + 1) / 2 then cpTen col a0 lo (lo + (k + 1) / 2) k1 v1 else 0) •
        cpTen col a0 (lo + (k + 1) / 2) hi k2 := by
  funext v2
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hc : f = 0 ∧ k1 = (k + 1) / 2
  · rw [if_pos hc, cp_core_pos col δ0 a0 hk h16 h u v1 v2 hc, mul_comm]
  · rw [if_neg hc, zero_mul]
    exact cp_core_neg col δ0 a0 hk h16 h u v1 v2 hc

end GwExponent.Algebra

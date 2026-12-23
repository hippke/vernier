-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrFinal1
import GwExponent.Algebra.StrFinal2
import GwExponent.Algebra.StrTen
import GwExponent.Algebra.StrMask

/-!
# Ranges of Thm 1's split maps (package `StrRange`)

`strD1 x ∈ H_f ⊗ V_{k-f}` and `strD2 x ∈ H_f ⊗ V_{k1} ⊗ V_{k-f-k1}` for `x ∈ V_k` (SPLIT Thm 1: `P_{Ω_π} V(R) ⊆ W_π`).

Proof plan. Linearity: `x = ∑_g c_g gateTen C k g`, `map_sum`/`map_smul` of `strD1`; `IsSplit1` is closed under finite
linear combinations (add the `Q`'s; `h` is unique up to proof irrelevance). For one gate `g` and a free word `u`:
if `u` is not injective, `Q _ u := 0` (the word `catW h u v` is not injective: `injective_catW`). Otherwise
`F := univ.image u` (`|F| = f`); `final1 hS … g F` gives `q^F`; put `Q g' u := q^F g'`. For each `v`:
`strD1 (gateTen g) (catW h u v) = [inj ∧ IsD1 (F ∪ image v) (image v)] sqVal g (F ∪ image v)` (`maskL_apply`, `gateTen_eq`,
`image_catW`, `rowsGe_image_catW`); if `v` is injective this is `final1`'s left side at `A = image v` (`|A| = k - f`)
with `injective_catW` turning injectivity into disjointness, and `gateTen (k-f) g' v = sqVal g' (image v)`; if `v` is not
injective both sides are `0`. Sum over `g' ∈ range C.size` = sum over `Fin C.size` (`Finset.sum_range`).
Case 2 identically with `final2`, `rowsIco_image_catW2`, `rowsGe_image_catW2`, `injective_append`, `image_append`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value of `strD1` at a word that satisfies its mask condition: the tensor itself. -/
private theorem strD1_apply_pos {sp : Finset ι → Finset ι} {b k f : ℕ} {x : (Fin k → ι) → ℝ} {w : Fin k → ι}
    (hw : Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w)) :
    strD1 sp b k f x w = x w := by
  simp only [strD1, maskL, LinearMap.pi_apply, LinearMap.proj_apply, if_pos hw]

/-- Value of `strD1` at a word that fails its mask condition: `0`. -/
private theorem strD1_apply_neg {sp : Finset ι → Finset ι} {b k f : ℕ} {x : (Fin k → ι) → ℝ} {w : Fin k → ι}
    (hw : ¬ (Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w))) :
    strD1 sp b k f x w = 0 := by
  simp only [strD1, maskL, LinearMap.pi_apply, LinearMap.zero_apply, if_neg hw]

/-- Value of `strD2` at a word that satisfies its mask condition: the tensor itself. -/
private theorem strD2_apply_pos {sp : Finset ι → Finset ι} {b k f k1 : ℕ} {x : (Fin k → ι) → ℝ} {w : Fin k → ι}
    (hw : Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
      ((rowsGe k (f + k1)).image w)) :
    strD2 sp b k f k1 x w = x w := by
  simp only [strD2, maskL, LinearMap.pi_apply, LinearMap.proj_apply, if_pos hw]

/-- Value of `strD2` at a word that fails its mask condition: `0`. -/
private theorem strD2_apply_neg {sp : Finset ι → Finset ι} {b k f k1 : ℕ} {x : (Fin k → ι) → ℝ} {w : Fin k → ι}
    (hw : ¬ (Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
      ((rowsGe k (f + k1)).image w))) :
    strD2 sp b k f k1 x w = 0 := by
  simp only [strD2, maskL, LinearMap.pi_apply, LinearMap.zero_apply, if_neg hw]

/-- Pointwise linearity of `strD1` on a linear combination of gate tensors. -/
private theorem strD1_span {C : Circuit ι} {sp : Finset ι → Finset ι} {b k f : ℕ} (x : (Fin k → ι) → ℝ)
    (c : Fin C.size → ℝ) (hx : ∀ w, x w = ∑ g, c g * gateTen C k g w) (w : Fin k → ι) :
    strD1 sp b k f x w = ∑ g, c g * strD1 sp b k f (gateTen C k g) w := by
  by_cases hw : Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w)
  · simp only [strD1_apply_pos hw, hx]
  · simp only [strD1_apply_neg hw, mul_zero, Finset.sum_const_zero]

/-- Pointwise linearity of `strD2` on a linear combination of gate tensors. -/
private theorem strD2_span {C : Circuit ι} {sp : Finset ι → Finset ι} {b k f k1 : ℕ} (x : (Fin k → ι) → ℝ)
    (c : Fin C.size → ℝ) (hx : ∀ w, x w = ∑ g, c g * gateTen C k g w) (w : Fin k → ι) :
    strD2 sp b k f k1 x w = ∑ g, c g * strD2 sp b k f k1 (gateTen C k g) w := by
  by_cases hw : Function.Injective w ∧
      IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w) ((rowsGe k (f + k1)).image w)
  · simp only [strD2_apply_pos hw, hx]
  · simp only [strD2_apply_neg hw, mul_zero, Finset.sum_const_zero]

open Classical in
/-- One gate's case-1 restriction at a concatenated word `catW u v`: the mask keeps the word exactly when the
free letters `u` and the child letters `v` are injective and disjoint and the datum `IsD1` holds. -/
private theorem strD1_gate_catW {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ}
    (hf : f ≤ k) (g : Fin C.size) (u : Fin f → ι) (v : Fin (k - f) → ι) :
    strD1 sp b k f (gateTen C k g) (catW (Nat.add_sub_of_le hf) u v) =
      if (Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v)) ∧
          IsD1 sp (k - b) (univ.image u ∪ univ.image v) (univ.image v)
        then sqVal C g (univ.image u ∪ univ.image v) else 0 := by
  by_cases hc : (Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v)) ∧
      IsD1 sp (k - b) (univ.image u ∪ univ.image v) (univ.image v)
  · have hinj : Function.Injective (catW (Nat.add_sub_of_le hf) u v) :=
      (injective_catW _ u v).mpr ⟨hc.1.1, hc.1.2.1, hc.1.2.2⟩
    rw [if_pos hc, strD1_apply_pos ⟨hinj, by rw [image_catW, rowsGe_image_catW]; exact hc.2⟩,
      gateTen_eq hS, if_pos hinj, image_catW]
  · rw [if_neg hc]
    apply strD1_apply_neg
    rintro ⟨hinj, hD⟩
    apply hc
    rw [image_catW, rowsGe_image_catW] at hD
    obtain ⟨h1, h2, h3⟩ := (injective_catW _ u v).mp hinj
    exact ⟨⟨h1, h2, h3⟩, hD⟩

open Classical in
/-- Case 1 for one gate and one free word: the restricted gate tensor is a combination of the child gate tensors,
with coefficients from `final1` (for an injective free word; `0` otherwise). -/
private theorem strD1_gate {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ}
    (hb : 8 ≤ b) (hk : kLeaf b ≤ k) (hf : f ≤ k) (g : Fin C.size) (u : Fin f → ι) :
    ∃ q : Fin C.size → ℝ, ∀ v : Fin (k - f) → ι,
      strD1 sp b k f (gateTen C k g) (catW (Nat.add_sub_of_le hf) u v) =
        ∑ g' : Fin C.size, q g' * gateTen C (k - f) g' v := by
  by_cases hu : Function.Injective u
  · have hF : (univ.image u).card = f := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]
    obtain ⟨q, hq⟩ := final1 hS hb hk hf g (univ.image u) hF
    refine ⟨fun g' => q g', fun v => ?_⟩
    rw [strD1_gate_catW hS hf g u v]
    by_cases hv : Function.Injective v
    · have hA : (univ.image v).card = k - f := by
        rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
      have hq' := hq (univ.image v) hA
      rw [Finset.sum_range] at hq'
      have hiff : ((Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v)) ∧
          IsD1 sp (k - b) (univ.image u ∪ univ.image v) (univ.image v)) ↔
          (Disjoint (univ.image u) (univ.image v) ∧
            IsD1 sp (k - b) (univ.image u ∪ univ.image v) (univ.image v)) := by
        constructor
        · rintro ⟨⟨_, _, h3⟩, h4⟩
          exact ⟨h3, h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨⟨hu, hv, h3⟩, h4⟩
      rw [if_congr hiff rfl rfl]
      simp only [gateTen_eq hS, if_pos hv]
      exact hq'
    · simp [hv, gateTen_eq hS]
  · refine ⟨fun _ => 0, fun v => ?_⟩
    rw [strD1_gate_catW hS hf g u v]
    simp [hu]

open Classical in
/-- Case 2, word level: the restricted gate tensor at `catW u (Fin.append v1 v2)` is the mask of `sqVal` on the
union of the three letter sets, under the injectivity and disjointness conditions of `final2`. -/
private theorem strD2_gate_catW {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f k1 : ℕ}
    (h2 : f + (k1 + (k - f - k1)) = k) (g : Fin C.size) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin (k - f - k1) → ι) :
    strD2 sp b k f k1 (gateTen C k g) (catW h2 u (Fin.append v1 v2)) =
      if (Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
          (Disjoint (univ.image u) (univ.image v1) ∧ Disjoint (univ.image u) (univ.image v2) ∧
            Disjoint (univ.image v1) (univ.image v2))) ∧
          IsD2 sp (k - b) (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) (univ.image v1) (univ.image v2)
        then sqVal C g (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) else 0 := by
  have hinjiff : Function.Injective (catW h2 u (Fin.append v1 v2)) ↔
      (Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
        (Disjoint (univ.image u) (univ.image v1) ∧ Disjoint (univ.image u) (univ.image v2) ∧
          Disjoint (univ.image v1) (univ.image v2))) := by
    rw [injective_catW, injective_append, image_append, Finset.disjoint_union_right]
    tauto
  by_cases hc : (Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
          (Disjoint (univ.image u) (univ.image v1) ∧ Disjoint (univ.image u) (univ.image v2) ∧
            Disjoint (univ.image v1) (univ.image v2))) ∧
          IsD2 sp (k - b) (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) (univ.image v1) (univ.image v2)
  · have hinj := hinjiff.mpr hc.1
    rw [if_pos hc, strD2_apply_pos ⟨hinj, by
        rw [rowsIco_image_catW2 h2 u v1 v2, rowsGe_image_catW2 h2 u v1 v2, image_catW, image_append]
        exact hc.2⟩,
      gateTen_eq hS, if_pos hinj, image_catW, image_append]
  · rw [if_neg hc]
    apply strD2_apply_neg
    rintro ⟨hinj, hD⟩
    apply hc
    rw [rowsIco_image_catW2 h2 u v1 v2, rowsGe_image_catW2 h2 u v1 v2, image_catW, image_append] at hD
    exact ⟨hinjiff.mp hinj, hD⟩

open Classical in
/-- Case 2 for one gate and one free word: the restricted gate tensor is a bilinear combination of the two child
gate tensors, with coefficients from `final2` (for an injective free word; `0` otherwise). -/
private theorem strD2_gate {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f k1 : ℕ}
    (hb : 8 ≤ b) (hk : kLeaf b ≤ k) (hk1 : 8 ≤ k1) (hk2 : f + k1 + 8 ≤ k)
    (h2 : f + (k1 + (k - f - k1)) = k) (g : Fin C.size) (u : Fin f → ι) :
    ∃ q : Fin C.size → Fin C.size → ℝ, ∀ (v1 : Fin k1 → ι) (v2 : Fin (k - f - k1) → ι),
      strD2 sp b k f k1 (gateTen C k g) (catW h2 u (Fin.append v1 v2)) =
        ∑ g1 : Fin C.size, ∑ g2 : Fin C.size, q g1 g2 * gateTen C k1 g1 v1 * gateTen C (k - f - k1) g2 v2 := by
  by_cases hu : Function.Injective u
  · have hF : (univ.image u).card = f := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]
    obtain ⟨q, hq⟩ := final2 hS hb hk hk1 hk2 g (univ.image u) hF
    refine ⟨fun g1 g2 => q g1 g2, fun v1 v2 => ?_⟩
    rw [strD2_gate_catW hS h2 g u v1 v2]
    by_cases hv1 : Function.Injective v1
    · by_cases hv2 : Function.Injective v2
      · have hA : (univ.image v1).card = k1 := by
          rw [card_image_of_injective _ hv1, card_univ, Fintype.card_fin]
        have hB : (univ.image v2).card = k - f - k1 := by
          rw [card_image_of_injective _ hv2, card_univ, Fintype.card_fin]
        have hq' := hq (univ.image v1) (univ.image v2) hA hB
        simp only [Finset.sum_range] at hq'
        have hiff : ((Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
            (Disjoint (univ.image u) (univ.image v1) ∧ Disjoint (univ.image u) (univ.image v2) ∧
              Disjoint (univ.image v1) (univ.image v2))) ∧
            IsD2 sp (k - b) (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) (univ.image v1) (univ.image v2)) ↔
            (Disjoint (univ.image u) (univ.image v1) ∧ Disjoint (univ.image u) (univ.image v2) ∧
              Disjoint (univ.image v1) (univ.image v2) ∧
              IsD2 sp (k - b) (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) (univ.image v1) (univ.image v2)) := by
          constructor
          · rintro ⟨⟨_, _, _, h3⟩, h4⟩
            exact ⟨h3.1, h3.2.1, h3.2.2, h4⟩
          · rintro ⟨h3, h5, h6, h4⟩
            exact ⟨⟨hu, hv1, hv2, h3, h5, h6⟩, h4⟩
        rw [if_congr hiff rfl rfl]
        simp only [gateTen_eq hS, if_pos hv1, if_pos hv2]
        exact hq'
      · simp [hv2, gateTen_eq hS]
    · simp [hv1, gateTen_eq hS]
  · refine ⟨fun _ _ => 0, fun v1 v2 => ?_⟩
    rw [strD2_gate_catW hS h2 g u v1 v2]
    simp [hu]

theorem isSplit1_strD1 {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ} (hb : 8 ≤ b)
    (hk : kLeaf b ≤ k) (hf : f ≤ k) {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) :
    IsSplit1 f (gateTen C (k - f)) (strD1 sp b k f x) := by
  obtain ⟨c, hc⟩ := hx
  have key : ∀ (g : Fin C.size) (u : Fin f → ι), ∃ q : Fin C.size → ℝ, ∀ v : Fin (k - f) → ι,
      strD1 sp b k f (gateTen C k g) (catW (Nat.add_sub_of_le hf) u v) =
        ∑ g' : Fin C.size, q g' * gateTen C (k - f) g' v :=
    fun g u => strD1_gate hS hb hk hf g u
  choose q hq using key
  refine ⟨Nat.add_sub_of_le hf, fun g' u => ∑ g, c g * q g u g', fun u v => ?_⟩
  rw [strD1_span _ c hc]
  simp only [hq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => by ring

theorem isSplit2_strD2 {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f k1 : ℕ}
    (hb : 8 ≤ b) (hk : kLeaf b ≤ k) (hk1 : 8 ≤ k1) (hk2 : f + k1 + 8 ≤ k) {x : (Fin k → ι) → ℝ}
    (hx : InSpanG (gateTen C k) x) :
    IsSplit2 f (gateTen C k1) (gateTen C (k - f - k1)) (strD2 sp b k f k1 x) := by
  obtain ⟨c, hc⟩ := hx
  have h2 : f + (k1 + (k - f - k1)) = k := by omega
  have key : ∀ (g : Fin C.size) (u : Fin f → ι), ∃ q : Fin C.size → Fin C.size → ℝ,
      ∀ (v1 : Fin k1 → ι) (v2 : Fin (k - f - k1) → ι),
        strD2 sp b k f k1 (gateTen C k g) (catW h2 u (Fin.append v1 v2)) =
          ∑ g1 : Fin C.size, ∑ g2 : Fin C.size, q g1 g2 * gateTen C k1 g1 v1 * gateTen C (k - f - k1) g2 v2 :=
    fun g u => strD2_gate hS hb hk hk1 hk2 h2 g u
  choose q hq using key
  refine ⟨h2, fun g1 g2 u => ∑ g, c g * q g u g1 g2, fun u v1 v2 => ?_⟩
  rw [strD2_span _ c hc]
  simp only [hq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g2 _ => Finset.sum_congr rfl fun g _ => by ring

end GwExponent.Algebra

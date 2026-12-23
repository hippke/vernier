-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs
import GwExponent.Algebra.StrMask

/-!
# The Schur maps of `strRule` are Str's split maps (package `FrStrMask`)

Source: BLOCKSYS.md sect. 3, Prop 3 (a) proof ("D_pi comp[g][R] = A^pi_R(g)"): for the datum map of the circuit,
BLOCKSYS's Schur map `D_π = P_{Ω_π}` is SPLIT's split map. In size form: part Sr's `srD1`/`srD2` at the class
representative, for the rule `strRule sp b`, equal part Str's `strD1`/`strD2`.

Statements.
* `srD1_strRule`: `f + 8 ≤ k` ⇒ `srD1 (strRule sp b) k f = strD1 sp b k f`.
* `srD2_strRule`: `IsSplitRule sp`, `8 ≤ k1`, `f + k1 + 8 ≤ k` ⇒ `srD2 (strRule sp b) k f k1 = strD2 sp b k f k1`.

Proof plan. Both maps are masks (`srMask` = `LinearMap.pi (if P w then proj w else 0)`, `maskL` the same with Str's
predicate), so by `LinearMap.ext`/`funext` it suffices to show the two predicates are equivalent for every word
`w : Fin k → ι` (`unfold srD1 srMask strD1 maskL`, `simp only [LinearMap.pi_apply]`, `congr 1`/`split_ifs`).
Common facts for injective `w`: `M := univ.image w` has `|M| = k` (`Finset.card_image_of_injective`, `card_fin`), so
`M.card - b = k - b` (rewrite inside `strRule`); `srRows k a c = rowsIco k a c` (`rfl`), `srRows k f k = rowsGe k f`
(`Finset.ext`; `r.val < k` always); images of disjoint row sets under injective `w` are disjoint
(`Finset.disjoint_image`), `card` of `(rowsIco k a c).image w` is `c - a` for `c ≤ k` (`card_image_of_injective`,
StrMask's `card_rowsIco`/`card_rowsGe`), and `M = (srRows k 0 f).image w ∪ (rowsGe k f).image w`.
* `srD1_strRule`, (→): `srMaskP δ k f (k-f) w` says `δ M = ⟨rows[0,f).image w, rows[f,k).image w, rows[k,k).image w⟩`.
  The last set is `∅` (`srRows k k k = ∅`). If the `IsD2` branch of `strRule` were taken, its `B = K \ sp K` has
  `≥ 8` letters, contradiction (`SrDatum.mk.injEq`). So `δ M = ⟨M \ sel1, sel1, ∅⟩` and `sel1 = (rowsGe k f).image w`.
  `IsD1 sp (k-b) M ((rowsGe k f).image w)`: `A = sel1` (`.symm`); `8 ≤ |A| = k - f` (`f + 8 ≤ k`); the smallness
  disjunction from `¬ IsD2` (`IsD2` is `rfl ∧ rfl ∧ 8 ≤ _ ∧ 8 ≤ _`, `push_neg`, `omega`).
  (←): `IsD1` gives a part `< 8`, hence `¬ IsD2` (its last two conjuncts would give `≥ 8`), so the case-1 branch:
  `δ M = ⟨M \ sel1, sel1, ∅⟩` with `sel1 = A = (rowsGe k f).image w`; then `M \ A = (srRows k 0 f).image w`
  (`Finset.union_sdiff_cancel_right` with disjointness), `A = (srRows k f k).image w`, `∅ = (srRows k k k).image w`.
* `srD2_strRule`, (→): `δ M = ⟨rows[0,f), rows[f,f+k1), rows[f+k1,k)⟩.image w`; the third set has `k - f - k1 ≥ 8`
  letters, so the case-1 branch (`B = ∅`) is impossible; hence `IsD2 sp (k-b) M (sp K) (K \ sp K)` holds with
  `sp K = (rowsIco k f (f+k1)).image w`, `K \ sp K = (srRows k (f+k1) k).image w = (rowsGe k (f+k1)).image w`, which
  is Str's predicate after rewriting. (←): `IsD2 sp (k-b) M A B` with `A = sp K`, `B = K \ sp K` (its first two
  conjuncts; `subst`), so the case-2 branch is taken and `δ M = ⟨M \ K, A, B⟩`. `|K| ≥ |B| ≥ 8 ≥ 2`, so
  `hsp K` gives `sp K ⊆ K` and `K = A ∪ B = (rowsGe k f).image w`; therefore `M \ K = (srRows k 0 f).image w`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rows `a ≤ r < k` are the rows `a ≤ r` (every row is `< k`). -/
private theorem srRows_top (k a : ℕ) : srRows k a k = rowsGe k a := by
  ext r
  simp only [srRows, rowsGe, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, r.isLt⟩⟩
/-- The row set `k ≤ r < k` is empty. -/
private theorem srRows_self (k : ℕ) : srRows k k k = ∅ := by
  ext r
  simp only [srRows, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  omega
/-- Injective image of the rows `≥ a` has `k - a` letters. -/
private theorem card_image_rowsGe {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (a : ℕ) (h : a ≤ k) :
    ((rowsGe k a).image w).card = k - a := by
  rw [card_image_of_injective _ hw, card_rowsGe k a h]
/-- Injective image of the rows in `[a, c)` has `c - a` letters. -/
private theorem card_image_rowsIco {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (a c : ℕ)
    (h : a ≤ c) (h' : c ≤ k) : ((rowsIco k a c).image w).card = c - a := by
  rw [card_image_of_injective _ hw, card_rowsIco k a c h h']
/-- An injective word of length `k` has `k` letters. -/
private theorem card_univ_image {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) :
    (univ.image w).card = k := by
  rw [card_image_of_injective _ hw, card_univ, Fintype.card_fin]
/-- The rows `[f, f+k1)` and `≥ f+k1` together are the rows `≥ f` (images under any word). -/
private theorem image_rowsIco_union {k : ℕ} (w : Fin k → ι) (f k1 : ℕ) :
    (rowsIco k f (f + k1)).image w ∪ (rowsGe k (f + k1)).image w = (rowsGe k f).image w := by
  ext x
  simp only [rowsIco, rowsGe, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, by omega, rfl⟩
    · exact ⟨r, by omega, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    by_cases h : r.val < f + k1
    · exact Or.inl ⟨r, ⟨hr, h⟩, rfl⟩
    · exact Or.inr ⟨r, by omega, rfl⟩
/-- For an injective word, the letters outside the rows `≥ f` are the letters on the rows `< f`. -/
private theorem univ_image_sdiff {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (f : ℕ) :
    univ.image w \ (rowsGe k f).image w = (srRows k 0 f).image w := by
  ext x
  simp only [mem_sdiff, mem_image, mem_univ, true_and, rowsGe, srRows, mem_filter]
  constructor
  · rintro ⟨⟨r, rfl⟩, hnot⟩
    refine ⟨r, ⟨Nat.zero_le _, ?_⟩, rfl⟩
    by_contra h
    exact hnot ⟨r, by omega, rfl⟩
  · rintro ⟨r, ⟨_, hr⟩, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_⟩
    rintro ⟨a, ha, hwa⟩
    have := hw hwa
    subst this
    omega

/-- The split datum of `strRule` in case 2 (both children have at least `8` letters). -/
private theorem strRule_of_D2 (sp : Finset ι → Finset ι) (b : ℕ) (M : Finset ι)
    (h : 8 ≤ (sp (coreSet sp (M.card - b) M)).card ∧
      8 ≤ (coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)).card) :
    strRule sp b M = ⟨M \ coreSet sp (M.card - b) M, sp (coreSet sp (M.card - b) M),
      coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)⟩ := by
  unfold strRule
  have hD : IsD2 sp (M.card - b) M (sp (coreSet sp (M.card - b) M))
      (coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)) := by
    unfold IsD2
    exact ⟨rfl, rfl, h.1, h.2⟩
  rw [if_pos hD]

/-- The split datum of `strRule` in case 1 (some child of the core has fewer than `8` letters). -/
private theorem strRule_of_not_D2 (sp : Finset ι → Finset ι) (b : ℕ) (M : Finset ι)
    (h : ¬ (8 ≤ (sp (coreSet sp (M.card - b) M)).card ∧
      8 ≤ (coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)).card)) :
    strRule sp b M = ⟨M \ sel1 sp (M.card - b) M, sel1 sp (M.card - b) M, ∅⟩ := by
  unfold strRule
  have hD : ¬ IsD2 sp (M.card - b) M (sp (coreSet sp (M.card - b) M))
      (coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)) := by
    intro hI
    unfold IsD2 at hI
    exact h ⟨hI.2.2.1, hI.2.2.2⟩
  rw [if_neg hD]

/-- The image of the empty row set is empty. -/
private theorem image_srRows_self {k : ℕ} (w : Fin k → ι) : (srRows k k k).image w = ∅ := by
  rw [srRows_self, image_empty]

/-- Case-1 mask iff for `srD1`: the datum of `strRule` at an injective word is the case-1 datum with big child
`(rowsGe k f).image w`. -/
private theorem srMaskP_strRule_D1 (sp : Finset ι → Finset ι) (b : ℕ) {k f : ℕ} (hk : f + 8 ≤ k)
    (w : Fin k → ι) :
    srMaskP (strRule sp b) k f (k - f) w ↔
      (Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w)) := by
  by_cases hw : Function.Injective w
  · have hM : (univ.image w).card = k := card_univ_image w hw
    have hθ : k - b = (univ.image w).card - b := by rw [hM]
    have hfk : f + (k - f) = k := by omega
    have hYc : ((rowsGe k f).image w).card = k - f := card_image_rowsGe w hw f (by omega)
    rw [hθ]
    unfold srMaskP
    rw [hfk]
    constructor
    · rintro ⟨-, hδ⟩
      rw [srRows_top, image_srRows_self] at hδ
      by_cases hD : 8 ≤ (sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card ∧
          8 ≤ (coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card
      · rw [strRule_of_D2 sp b _ hD] at hδ
        have hB := congrArg SrDatum.B hδ
        dsimp only at hB
        have h0 := hD.2
        rw [hB, card_empty] at h0
        omega
      · rw [strRule_of_not_D2 sp b _ hD] at hδ
        have hA := congrArg SrDatum.A hδ
        dsimp only at hA
        refine ⟨hw, hA.symm, ?_, ?_⟩
        · rw [hYc]; omega
        · rcases not_and_or.mp hD with h | h
          · right; omega
          · left; omega
    · rintro ⟨-, hI⟩
      unfold IsD1 at hI
      obtain ⟨hA, -, hdis⟩ := hI
      have hnot : ¬ (8 ≤ (sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card ∧
          8 ≤ (coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card) := by
        rintro ⟨h1, h2⟩
        rcases hdis with h | h <;> omega
      refine ⟨hw, ?_⟩
      rw [strRule_of_not_D2 sp b _ hnot, srRows_top, image_srRows_self, ← hA,
        univ_image_sdiff w hw f]
  · constructor
    · rintro ⟨hw', -⟩
      exact absurd hw' hw
    · rintro ⟨hw', -⟩
      exact absurd hw' hw

/-- Case-2 mask iff for `srD2`. -/
private theorem srMaskP_strRule_D2 (sp : Finset ι → Finset ι) (b : ℕ) {k f k1 : ℕ}
    (hsp : IsSplitRule sp) (hk : f + k1 + 8 ≤ k) (w : Fin k → ι) :
    srMaskP (strRule sp b) k f k1 w ↔
      (Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
        ((rowsGe k (f + k1)).image w)) := by
  by_cases hw : Function.Injective w
  · have hM : (univ.image w).card = k := card_univ_image w hw
    have hθ : k - b = (univ.image w).card - b := by rw [hM]
    have hR : (srRows k (f + k1) k).image w = (rowsGe k (f + k1)).image w := by rw [srRows_top]
    have hRc : ((rowsGe k (f + k1)).image w).card = k - (f + k1) :=
      card_image_rowsGe w hw _ (by omega)
    rw [hθ]
    unfold srMaskP
    constructor
    · rintro ⟨-, hδ⟩
      rw [hR] at hδ
      by_cases hD : 8 ≤ (sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card ∧
          8 ≤ (coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card
      · rw [strRule_of_D2 sp b _ hD] at hδ
        have hA := congrArg SrDatum.A hδ
        have hB := congrArg SrDatum.B hδ
        dsimp only at hA hB
        refine ⟨hw, ?_⟩
        unfold IsD2
        have hA' : (rowsIco k f (f + k1)).image w = sp (coreSet sp ((univ.image w).card - b) (univ.image w)) :=
          hA.symm
        have hB' : (rowsGe k (f + k1)).image w =
            coreSet sp ((univ.image w).card - b) (univ.image w) \
              sp (coreSet sp ((univ.image w).card - b) (univ.image w)) := hB.symm
        refine ⟨hA', hB', ?_, ?_⟩
        · rw [hA']; exact hD.1
        · rw [hB']; exact hD.2
      · rw [strRule_of_not_D2 sp b _ hD] at hδ
        have hB := congrArg SrDatum.B hδ
        dsimp only at hB
        have h8 : 8 ≤ ((rowsGe k (f + k1)).image w).card := by rw [hRc]; omega
        rw [← hB, card_empty] at h8
        omega
    · rintro ⟨-, hI⟩
      unfold IsD2 at hI
      obtain ⟨hA, hB, h8A, h8B⟩ := hI
      have hD : 8 ≤ (sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card ∧
          8 ≤ (coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w))).card := by
        constructor
        · rw [← hA]; exact h8A
        · rw [← hB]; exact h8B
      have hKc : 2 ≤ (coreSet sp ((univ.image w).card - b) (univ.image w)).card := by
        have := card_le_card (Finset.sdiff_subset :
          coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w)) ⊆
            coreSet sp ((univ.image w).card - b) (univ.image w))
        omega
      have hsub := (hsp _ hKc).1
      have hKU : sp (coreSet sp ((univ.image w).card - b) (univ.image w)) ∪
          (coreSet sp ((univ.image w).card - b) (univ.image w) \
            sp (coreSet sp ((univ.image w).card - b) (univ.image w))) =
          coreSet sp ((univ.image w).card - b) (univ.image w) :=
        union_sdiff_of_subset hsub
      have hKY : coreSet sp ((univ.image w).card - b) (univ.image w) = (rowsGe k f).image w := by
        rw [← hKU, ← hB, ← hA, image_rowsIco_union]
      have hF : univ.image w \ coreSet sp ((univ.image w).card - b) (univ.image w) =
          (srRows k 0 f).image w := by
        rw [hKY]
        exact univ_image_sdiff w hw f
      have hA'' : sp (coreSet sp ((univ.image w).card - b) (univ.image w)) =
          (srRows k f (f + k1)).image w := hA.symm
      have hB'' : coreSet sp ((univ.image w).card - b) (univ.image w) \
          sp (coreSet sp ((univ.image w).card - b) (univ.image w)) = (rowsGe k (f + k1)).image w :=
        hB.symm
      refine ⟨hw, ?_⟩
      rw [strRule_of_D2 sp b _ hD, srRows_top, hF, hB'', hA'']
  · constructor
    · rintro ⟨hw', -⟩
      exact absurd hw' hw
    · rintro ⟨hw', -⟩
      exact absurd hw' hw

theorem srD1_strRule (sp : Finset ι → Finset ι) (b : ℕ) {k f : ℕ} (hk : f + 8 ≤ k) :
    srD1 (strRule sp b) k f = strD1 sp b k f := by
  apply LinearMap.ext
  intro x
  funext w
  simp only [srD1, srMask, strD1, maskL, LinearMap.pi_apply]
  by_cases h : srMaskP (strRule sp b) k f (k - f) w
  · rw [if_pos h, if_pos ((srMaskP_strRule_D1 sp b hk w).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((srMaskP_strRule_D1 sp b hk w).mpr h'))]

theorem srD2_strRule {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) (b : ℕ) {k f k1 : ℕ} (hk1 : 8 ≤ k1)
    (hk : f + k1 + 8 ≤ k) : srD2 (strRule sp b) k f k1 = strD2 sp b k f k1 := by
  apply LinearMap.ext
  intro x
  funext w
  simp only [srD2, srMask, strD2, maskL, LinearMap.pi_apply]
  by_cases h : srMaskP (strRule sp b) k f k1 w
  · rw [if_pos h, if_pos ((srMaskP_strRule_D2 sp b hsp hk w).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((srMaskP_strRule_D2 sp b hsp hk w).mpr h'))]

end GwExponent.Algebra

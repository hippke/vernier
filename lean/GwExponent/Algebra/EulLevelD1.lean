-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulPolRestrict
import GwExponent.Algebra.SpinePolHom
import GwExponent.Algebra.StabInterp
import GwExponent.Algebra.NuSymT

/-!
# At depth 1 every gate is perfectly conditioned: `ρ ≤ 1` (package `EulLevelD1`, CONJS sect. 4 "at d = 1, ρ ≡ 1")

Source: CONJS.md sect. 4 (definition of `ν^{(d-1)}`, remark `W_{(k_1)} = span{Pol g}` at `d = 1`), Lemma 0 at `d = 1`.
This is the satisfiability witness of the hypothesis `LevelDecomp` of Thm 1' / Cor 1 (vacuity check).

Statements.
* `eul_iseg_image`: `iseg j k = univ.image (i ↦ Fin.cast hkl (Fin.castAdd l i))`.
* `eul_bondGen_d1`: `bondGen C S [] h = polMap j (gpoly C h) S`.
* `eul_headShapes_d1`: for `j < 3k ≤ 2j`, `headShapes j 1 k = {[k]}`.
* `eul_level_d1`: for an admissible `k` (`j < 3k ≤ 2j`) and a gate `h < size`,
  `LevelDecomp C hkl 1 (Pol_k(g_h)) ‖Pol_k(g_h)‖` (so `ρ(h) ≤ 1`).

Proof plan.
* `eul_iseg_image`: `Finset.ext`, `iseg`, `mem_filter`, `mem_image`; values `c.val < k ↔ c = cast (castAdd ⟨c, _⟩)`.
* `eul_bondGen_d1`: unfold `bondGen spv`; the first component of the chain semantics is the polarised semantics
  (`Interp.val_map` with `Prod.fst`, as in `polI_val_eq`; or `stab_spI_opd_fst` with `o = .gate h` read at `h + 1`),
  then `polI_val_eq` and `gpoly`.
* `eul_headShapes_d1`: unfold `headShapes shapes chains chainsFrom`: depth-1 chains are `[S]` with `j < 3|S| ≤ 2j`; their
  shapes are `[|S|]`; `[k]` is realised by `S = iseg j k` (`card` of `iseg` = `k`, `k ≤ j`).
* `eul_level_d1`: `y [k] := polK k (gpoly C h)`, other shapes `0`. `LevelMem`: `c := Pi.single h 1`
  (`Finset.sum_ite_eq`), `canonChain j [k] = [iseg j k]` so the tail is `[]`; `eul_bondGen_d1`, `eul_iseg_image`,
  `eul_polMap_image` give `bondGen C (iseg j k) [] h z = polK k (gpoly C h) (headW hkl z)`. Sym: the sum over
  `headShapes = {[k]}` is `polK`, and `symT (polK) = polK` (`eul_polK_perm` inside `symT`, `card_perm`). Cost: equality.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in an initial segment `iseg j n`. -/
private theorem mem_iseg_d1 {j n : ℕ} (x : Fin j) : x ∈ iseg j n ↔ x.val < n := by
  simp [iseg]

/-- Initial segment of length `k` as the image of `Fin k` (`k + l = j`). -/
theorem eul_iseg_image {j k l : ℕ} (hkl : k + l = j) :
    iseg j k = univ.image (fun i : Fin k => Fin.cast hkl (Fin.castAdd l i)) := by
  ext c
  simp only [mem_iseg_d1, mem_image, mem_univ, true_and]
  constructor
  · intro hc
    exact ⟨⟨c.val, hc⟩, Fin.ext (by simp)⟩
  · rintro ⟨i, rfl⟩
    simp

/-- The initial segment `iseg j k` has `k` elements when `k ≤ j`. -/
private theorem card_iseg_d1 {j k : ℕ} (hk : k ≤ j) : (iseg j k).card = k := by
  rw [eul_iseg_image (l := j - k) (by omega), card_image_of_injective]
  · simp
  · intro a b hab
    simpa using hab

/-- Members of `chainsFrom 1 n0 U` are the singleton chains `[S]` with `n0 < 3|S| ≤ 2 n0`. -/
private theorem mem_chainsFrom_one_d1 {j : ℕ} (n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))) :
    c ∈ chainsFrom 1 n0 U ↔ ∃ S : Finset (Fin j), S ⊆ U ∧ n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0 ∧ c = [S] := by
  simp only [chainsFrom, mem_biUnion, mem_filter, mem_powerset, mem_image, mem_singleton]
  constructor
  · rintro ⟨S, ⟨h1, h2, h3⟩, a, rfl, rfl⟩
    exact ⟨S, h1, h2, h3, rfl⟩
  · rintro ⟨S, h1, h2, h3, rfl⟩
    exact ⟨S, ⟨h1, h2, h3⟩, [], rfl, rfl⟩

/-- Depth-one shapes are the one-entry lists `[|S|]` with `j < 3|S| ≤ 2j`. -/
private theorem mem_shapes_one_d1 {j : ℕ} (σ : List ℕ) :
    σ ∈ shapes j 1 ↔ ∃ S : Finset (Fin j), j < 3 * S.card ∧ 3 * S.card ≤ 2 * j ∧ σ = [S.card] := by
  simp only [shapes, chains, mem_image, mem_chainsFrom_one_d1, shapeOf]
  constructor
  · rintro ⟨c, ⟨S, -, h1, h2, rfl⟩, rfl⟩
    exact ⟨S, h1, h2, by simp⟩
  · rintro ⟨S, h1, h2, rfl⟩
    exact ⟨[S], ⟨S, subset_univ _, h1, h2, rfl⟩, by simp⟩

/-- At depth one the only head shape is `[k]`. -/
theorem eul_headShapes_d1 {j k : ℕ} (hk : j < 3 * k ∧ 3 * k ≤ 2 * j) : headShapes j 1 k = {[k]} := by
  have hkj : k ≤ j := by omega
  ext σ
  rw [mem_singleton, headShapes, mem_filter, mem_shapes_one_d1]
  constructor
  · rintro ⟨⟨S, h1, h2, rfl⟩, hh⟩
    have hS : S.card = k := by simpa using hh
    simp [hS]
  · rintro rfl
    refine ⟨⟨iseg j k, ?_, ?_, ?_⟩, by simp⟩
    · rw [card_iseg_d1 hkj]; omega
    · rw [card_iseg_d1 hkj]; omega
    · rw [card_iseg_d1 hkj]

/-- At depth one the chain value of a gate is its polarised component `Pol(g_h)` on the row set `S`. -/
theorem eul_bondGen_d1 (C : Circuit ι) {j : ℕ} (S : Finset (Fin j)) (h : ℕ) :
    bondGen C S [] h = polMap j (gpoly C h) S := by
  show ((spI j).val C.gates h).1 S = polMap j (gpoly C h) S
  rw [spI_val_fst, polI_val_eq]
  rfl

theorem eul_level_d1 (C : Circuit ι) {j k l : ℕ} (hkl : k + l = j) (hk : j < 3 * k ∧ 3 * k ≤ 2 * j) {h : ℕ}
    (hh : h < C.size) :
    LevelDecomp C hkl 1 (polK k (gpoly C h)) (tNorm (polK k (gpoly C h))) := by
  have hinj : Function.Injective (fun i : Fin k => Fin.cast hkl (Fin.castAdd l i)) := by
    intro a b hab
    simpa using hab
  refine ⟨fun σ => if σ = [k] then polK k (gpoly C h) else 0, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [eul_headShapes_d1 hk, mem_singleton] at hσ
    subst hσ
    dsimp only
    simp only [ite_true]
    unfold LevelMem
    refine ⟨fun h' => if h' = h then 1 else 0, fun z => ?_⟩
    show polK k (gpoly C h) (headW hkl z) =
      ∑ h' ∈ range C.size, (if h' = h then (1 : ℝ) else 0) * bondGen C (iseg j k) [] h' z
    simp [hh]
    rw [eul_bondGen_d1, eul_iseg_image hkl, eul_polMap_image _ hinj z]
    rfl
  · intro x
    simp only [eul_headShapes_d1 hk, sum_singleton, ite_true]
    unfold symT
    have hperm : ∀ π : Equiv.Perm (Fin k), polK k (gpoly C h) (x ∘ π) = polK k (gpoly C h) x :=
      fun π => eul_polK_perm k _ π x
    simp only [hperm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp only [eul_headShapes_d1 hk, sum_singleton, ite_true]
    simp

end GwExponent.Algebra

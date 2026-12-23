-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXGlue

/-!
# Letter-bond train lemma with position-indexed slots, uniform over the gluing (package `SpYGlue`)

Source: SPINE2.md Lemma 2.4 (last sentence: `E_t` does not depend on how the bonds connect the train blocks).
Reformulation of `letter_train_glue` (SpXGlue) in the indexing used by the pattern bridge: the slots of every block
are positions `Fin nD` (block `t` uses the slots `U t`, the final block `UF`), the gluing is ONE map
`β : Fin nD → Fin nD` (slot ↦ global bond index), injective on every `U t` and on `UF`; the bond letters are summed
only over the global indices that occur (`sumOn i0` over the bond set; other indices carry `i0`). Every occurring
global bond must meet at least two blocks. One exceptional set `E` serves all gluings `β` and all `T`.

Proof plan (pure reindexing, then `letter_train_glue`).
1. `mb t := (U t).card`, `mF := UF.card`; enumerations `eU t : Fin (mb t) ≃ U t` (`(U t).equivFin.symm`) and
   `eF`. Local test functions `g' θ t (a : Fin (mb t) → ι) := g θ t (ext a)` with `ext a r = a (eU⁻¹ r)` on `U t`,
   `i0` elsewhere. `hLF`: `sumOn i0 (U t) F = ∑_{a : Fin (mb t) → ι} F (ext a)` (bijection between
   `Fintype.piFinset (if r ∈ U t then univ else {i0})` and `Fin (mb t) → ι`: `Finset.sum_bij'`), using `hdep`.
2. `letter_train_glue` gives `E` (the mass bound is identical).
3. For a gluing `β`: the bond set `Bs` is enumerated, `nb := Bs.card`, `eB : Fin nb ≃ Bs`; the glue maps
   `β' t k := eB⁻¹ (β (eU t k))` are injective (`hinj`), coverage transfers (`Finset.card_image_of_injOn`).
   The sum `sumOn i0 Bs (asg ↦ lamG … (g θ t (asg ∘ β)) …)` equals `lamTot ℓ D' b (g' ∘ β') …` (bijection
   `asg|_Bs ↔ Fin nb → ι`; `hdep` to see that `g θ t (asg ∘ β)` only reads `asg` on `β '' U t ⊆ Bs`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Every finset of `Fin n` is the range of an injective enumeration `e : Fin m → Fin n`. -/
private theorem spy_emb {n : ℕ} (S : Finset (Fin n)) :
    ∃ (m : ℕ) (e : Fin m → Fin n), Function.Injective e ∧ ∀ x, x ∈ S ↔ ∃ k, e k = x := by
  refine ⟨S.card, S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).injective, fun x => ?_⟩
  constructor
  · intro hx
    have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hr
  · rintro ⟨k, rfl⟩
    exact Finset.orderEmbOfFin_mem S rfl k

/-- Summing over the letters of the bonds `S` (the other bonds carrying the dummy letter `i0`) is the sum over the
local letters, placed on `S` by an injective enumeration `e` of `S`. -/
private theorem spy_sumOn_ext {n m : ℕ} (i0 : ι) (S : Finset (Fin n)) (e : Fin m → Fin n)
    (he : Function.Injective e) (hS : ∀ x, x ∈ S ↔ ∃ k, e k = x) (F : (Fin n → ι) → ℝ) :
    sumOn i0 S F = ∑ a : Fin m → ι, F (Function.extend e a (fun _ => i0)) := by
  have hSe : S = univ.image e := by
    ext x
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact hS x
  subst hSe
  unfold sumOn
  have hleft : ∀ x : Fin n → ι,
      x ∈ Fintype.piFinset (fun b : Fin n => if b ∈ univ.image e then (univ : Finset ι) else {i0}) →
        Function.extend e (fun a => x (e a)) (fun _ => i0) = x := by
    intro x hx
    have hxb : ∀ b, b ∉ univ.image e → x b = i0 := fun b hb => by
      have := Fintype.mem_piFinset.1 hx b
      rw [if_neg hb, Finset.mem_singleton] at this
      exact this
    funext b
    by_cases hb : b ∈ univ.image e
    · obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 hb
      exact he.extend_apply _ _ a'
    · rw [Function.extend_apply' _ _ _ (fun ⟨a', ha'⟩ => hb (Finset.mem_image.2 ⟨a', Finset.mem_univ _, ha'⟩))]
      exact (hxb b hb).symm
  refine Finset.sum_nbij' (fun x => fun a => x (e a)) (fun a => Function.extend e a (fun _ => i0))
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro a _
    rw [Fintype.mem_piFinset]
    intro b
    by_cases hb : b ∈ univ.image e
    · rw [if_pos hb]
      exact Finset.mem_univ _
    · rw [if_neg hb, Finset.mem_singleton,
        Function.extend_apply' _ _ _ (fun ⟨a', ha'⟩ => hb (Finset.mem_image.2 ⟨a', Finset.mem_univ _, ha'⟩))]
  · intro x hx
    exact hleft x hx
  · intro a _
    funext a'
    exact he.extend_apply _ _ a'
  · intro x hx
    exact congrArg F (hleft x hx).symm

/-- Product of the block functions over the blocks `0, …, D` is unchanged when the block functions agree at the
(possibly different) letter assignments. -/
private theorem spy_prodG_congr {nb1 nb2 : ℕ} (ℓ : ℕ → ℕ) (g1 : (t : ℕ) → (Fin nb1 → ι) → (Fin (ℓ t) → ι) → ℝ)
    (g2 : (t : ℕ) → (Fin nb2 → ι) → (Fin (ℓ t) → ι) → ℝ) (asg1 : Fin nb1 → ι) (asg2 : Fin nb2 → ι) (D : ℕ)
    (h : ∀ t ≤ D, g1 t asg1 = g2 t asg2) : prodG ℓ g1 asg1 D = prodG ℓ g2 asg2 D := by
  induction D with
  | zero =>
    funext u
    exact congrFun (h 0 (Nat.zero_le _)) u
  | succ n ih =>
    funext u
    simp only [prodG]
    rw [ih (fun t ht => h t (by omega)), h (n + 1) le_rfl]

/-- `lamG` is unchanged when the block functions and the final function agree at the given letters. -/
private theorem spy_lamG_congr {nb1 nb2 : ℕ} (ℓ : ℕ → ℕ) (D b : ℕ)
    (g1 : (t : ℕ) → (Fin nb1 → ι) → (Fin (ℓ t) → ι) → ℝ)
    (g2 : (t : ℕ) → (Fin nb2 → ι) → (Fin (ℓ t) → ι) → ℝ)
    (gF1 : (Fin nb1 → ι) → (Fin b → ι) → ℝ) (gF2 : (Fin nb2 → ι) → (Fin b → ι) → ℝ)
    (asg1 : Fin nb1 → ι) (asg2 : Fin nb2 → ι) (T : (Fin (pl ℓ D + b) → ι) → ℝ)
    (h : ∀ t ≤ D, g1 t asg1 = g2 t asg2) (hF : gF1 asg1 = gF2 asg2) :
    lamG ℓ D b g1 gF1 asg1 T = lamG ℓ D b g2 gF2 asg2 T := by
  unfold lamG
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [spy_prodG_congr ℓ g1 g2 asg1 asg2 D h, hF]

theorem letter_train_pos {s D' b nD : ℕ} (i0 : ι) (ℓ : ℕ → ℕ)
    (g : Θ → (t : ℕ) → (Fin nD → ι) → (Fin (ℓ t) → ι) → ℝ) (gF : Θ → (Fin nD → ι) → (Fin b → ι) → ℝ)
    (U : ℕ → Finset (Fin nD)) (UF : Finset (Fin nD))
    (hdep : ∀ θ, ∀ t ≤ D', BondDep (U t) (g θ t)) (hdepF : ∀ θ, BondDep UF (gF θ))
    (K τ : ℕ → ℝ) (hK0 : ∀ t ≤ D', 0 ≤ K t) (hτ : ∀ t ≤ D', 0 < τ t)
    (hLF : ∀ t ≤ D', ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (U t) (fun a => wInner φ (g θ t a) ^ 2)) ≤ K t * tNormSq φ)
    {HF : ℝ} (hHF0 : 0 ≤ HF)
    (hHF : ∀ θ, ∀ z : (Fin b → ι) → ℝ, sumOn i0 UF (fun a => wInner z (gF θ a) ^ 2) ≤ HF * tNormSq z)
    (G : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (hG : ∀ t < D', ∀ g', ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, G (t + 1) g' (Fin.append u v) = ∑ g'', G t g'' u * R g'' v) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ∑ t ∈ range (D' + 1), s * K t / τ t ∧
      ∀ θ ∉ E, ∀ β : Fin nD → Fin nD,
        (∀ t ≤ D', Set.InjOn β (U t)) → Set.InjOn β UF →
        (∀ bd ∈ ((range (D' + 1)).biUnion (fun t => (U t).image β)) ∪ UF.image β,
          2 ≤ ((range (D' + 1)).filter (fun t => bd ∈ (U t).image β)).card +
            (if bd ∈ UF.image β then 1 else 0)) →
        ∀ T : (Fin (pl ℓ D' + b) → ι) → ℝ,
        (∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ g', G D' g' u * Q g' v) →
        |sumOn i0 (((range (D' + 1)).biUnion (fun t => (U t).image β)) ∪ UF.image β)
            (fun asg => lamG ℓ D' b (fun t asg' => g θ t (asg' ∘ β)) (fun asg' => gF θ (asg' ∘ β)) asg T)| ≤
          Real.sqrt (tNormSq T) * Real.sqrt HF * ∏ t ∈ range (D' + 1), Real.sqrt (τ t) := by
  -- enumerations of the blocks (empty above `D'`) and of the final block
  have he : ∀ t, ∃ (m : ℕ) (e : Fin m → Fin nD), Function.Injective e ∧
      ∀ x, (t ≤ D' ∧ x ∈ U t) ↔ ∃ k, e k = x := by
    intro t
    obtain ⟨m, e, hi, hr⟩ := spy_emb (if t ≤ D' then U t else ∅)
    refine ⟨m, e, hi, fun x => ?_⟩
    rw [← hr x]
    by_cases ht : t ≤ D' <;> simp [ht]
  choose mb e hei hen using he
  have hUe : ∀ t ≤ D', ∀ x, x ∈ U t ↔ ∃ k, e t k = x := fun t ht x =>
    ⟨fun h => (hen t x).1 ⟨ht, h⟩, fun h => ((hen t x).2 h).2⟩
  obtain ⟨mF, eF, heFi, heFr⟩ := spy_emb UF
  -- the local level functions, read through the enumerations
  have hLFloc : ∀ t ≤ D', ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => ∑ a : Fin (mb t) → ι, wInner φ (g θ t (Function.extend (e t) a (fun _ => i0))) ^ 2)
        ≤ K t * tNormSq φ := by
    intro t ht φ
    have key : ∀ θ, ∑ a : Fin (mb t) → ι, wInner φ (g θ t (Function.extend (e t) a (fun _ => i0))) ^ 2
        = sumOn i0 (U t) (fun x => wInner φ (g θ t x) ^ 2) := fun θ =>
      (spy_sumOn_ext i0 (U t) (e t) (hei t) (hUe t ht) (fun x => wInner φ (g θ t x) ^ 2)).symm
    simp only [key]
    exact hLF t ht φ
  have hHFloc : ∀ θ, ∀ z : (Fin b → ι) → ℝ,
      ∑ a : Fin mF → ι, wInner z (gF θ (Function.extend eF a (fun _ => i0))) ^ 2 ≤ HF * tNormSq z := by
    intro θ z
    have key : ∑ a : Fin mF → ι, wInner z (gF θ (Function.extend eF a (fun _ => i0))) ^ 2
        = sumOn i0 UF (fun x => wInner z (gF θ x) ^ 2) :=
      (spy_sumOn_ext i0 UF eF heFi heFr (fun x => wInner z (gF θ x) ^ 2)).symm
    rw [key]
    exact hHF θ z
  obtain ⟨E, hEcard, hE⟩ := letter_train_glue ℓ mb mF
    (fun θ t a => g θ t (Function.extend (e t) a (fun _ => i0)))
    (fun θ a => gF θ (Function.extend eF a (fun _ => i0))) K τ hK0 hτ hLFloc hHF0 hHFloc G hG
  refine ⟨E, hEcard, ?_⟩
  intro θ hθ β hInj hInjF hcov T hT
  -- the bond set and its enumeration
  set Bs : Finset (Fin nD) := ((range (D' + 1)).biUnion (fun t => (U t).image β)) ∪ UF.image β with hBs
  have hBsmem : ∀ t (k : Fin (mb t)), β (e t k) ∈ Bs := by
    intro t k
    have h := (hen t (e t k)).2 ⟨k, rfl⟩
    rw [hBs]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_le h.1), Finset.mem_image_of_mem β h.2⟩)
  have hBsF : ∀ k : Fin mF, β (eF k) ∈ Bs := by
    intro k
    rw [hBs]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem β ((heFr _).2 ⟨k, rfl⟩))
  obtain ⟨nb, ω, hωi, hωr⟩ : ∃ (nb : ℕ) (ω : Fin nb → Fin nD), Function.Injective ω ∧
      ∀ x, x ∈ Bs ↔ ∃ j, ω j = x := by
    obtain ⟨m, f, hf, hfr⟩ := spy_emb Bs
    exact ⟨m, f, hf, hfr⟩
  -- the glue maps: block letters and final letters placed on the global bonds
  choose β' hβ'eq using fun t (k : Fin (mb t)) => (hωr _).1 (hBsmem t k)
  choose βF hβFeq using fun k : Fin mF => (hωr _).1 (hBsF k)
  have hkey : ∀ t ≤ D', ∀ bd : Fin nb, bd ∈ Set.range (β' t) ↔ ω bd ∈ (U t).image β := by
    intro t ht bd
    constructor
    · rintro ⟨k, rfl⟩
      rw [hβ'eq t k]
      exact Finset.mem_image_of_mem β ((hUe t ht _).2 ⟨k, rfl⟩)
    · intro h
      obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 h
      obtain ⟨k, rfl⟩ := (hUe t ht y).1 hy
      refine ⟨k, hωi ?_⟩
      rw [hβ'eq t k]
      exact hyb
  have hkeyF : ∀ bd : Fin nb, bd ∈ Set.range βF ↔ ω bd ∈ UF.image β := by
    intro bd
    constructor
    · rintro ⟨k, rfl⟩
      rw [hβFeq k]
      exact Finset.mem_image_of_mem β ((heFr _).2 ⟨k, rfl⟩)
    · intro h
      obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 h
      obtain ⟨k, rfl⟩ := (heFr y).1 hy
      refine ⟨k, hωi ?_⟩
      rw [hβFeq k]
      exact hyb
  have hβ'inj : ∀ t ≤ D', Function.Injective (β' t) := by
    intro t ht k₁ k₂ h
    have h1 : β (e t k₁) = β (e t k₂) := by
      rw [← hβ'eq t k₁, ← hβ'eq t k₂, h]
    exact hei t (hInj t ht ((hUe t ht _).2 ⟨k₁, rfl⟩) ((hUe t ht _).2 ⟨k₂, rfl⟩) h1)
  have hβFinj : Function.Injective βF := by
    intro k₁ k₂ h
    have h1 : β (eF k₁) = β (eF k₂) := by
      rw [← hβFeq k₁, ← hβFeq k₂, h]
    exact heFi (hInjF ((heFr _).2 ⟨k₁, rfl⟩) ((heFr _).2 ⟨k₂, rfl⟩) h1)
  have hcov' : ∀ bd : Fin nb, 2 ≤ ((range (D' + 1)).filter (fun t => bd ∈ Set.range (β' t))).card +
      (if bd ∈ Set.range βF then 1 else 0) := by
    intro bd
    have h := hcov (ω bd) ((hωr _).2 ⟨bd, rfl⟩)
    have hfilt : (range (D' + 1)).filter (fun t => bd ∈ Set.range (β' t)) =
        (range (D' + 1)).filter (fun t => ω bd ∈ (U t).image β) :=
      Finset.filter_congr fun t ht => hkey t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) bd
    rw [hfilt, if_congr (hkeyF bd) rfl rfl]
    exact h
  have hmain := hE θ hθ nb β' βF hβ'inj hβFinj hcov' T hT
  -- the sum over the bonds is the sum over the glued letters
  have heq : sumOn i0 Bs (fun asg => lamG ℓ D' b (fun t asg' => g θ t (asg' ∘ β))
      (fun asg' => gF θ (asg' ∘ β)) asg T) =
      lamTot ℓ D' b (fun t asg => g θ t (Function.extend (e t) (asg ∘ β' t) (fun _ => i0)))
        (fun asg => gF θ (Function.extend eF (asg ∘ βF) (fun _ => i0))) T := by
    rw [spy_sumOn_ext i0 Bs ω hωi hωr]
    unfold lamTot
    refine Finset.sum_congr rfl fun y _ => spy_lamG_congr ℓ D' b _ _ _ _ _ _ T ?_ ?_
    · intro t ht
      refine hdep θ t ht (Function.extend ω y (fun _ => i0) ∘ β)
        (Function.extend (e t) (y ∘ β' t) (fun _ => i0)) ?_
      intro b' hb'
      obtain ⟨k, rfl⟩ := (hUe t ht b').1 hb'
      show Function.extend ω y (fun _ => i0) (β (e t k)) =
        Function.extend (e t) (y ∘ β' t) (fun _ => i0) (e t k)
      simp only [(hei t).extend_apply, Function.comp_apply, ← hβ'eq t k, hωi.extend_apply]
    · refine hdepF θ (Function.extend ω y (fun _ => i0) ∘ β)
        (Function.extend eF (y ∘ βF) (fun _ => i0)) ?_
      intro b' hb'
      obtain ⟨k, rfl⟩ := (heFr b').1 hb'
      show Function.extend ω y (fun _ => i0) (β (eF k)) =
        Function.extend eF (y ∘ βF) (fun _ => i0) (eF k)
      simp only [heFi.extend_apply, Function.comp_apply, ← hβFeq k, hωi.extend_apply]
  rw [heq]
  exact hmain

end GwExponent.Algebra

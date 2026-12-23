-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs
import GwExponent.Algebra.SpXContract

/-!
# Contracted generator spaces stay nested (package `SpYGen`)

Source: SPINE2.md Lemma 2.4 ("Let C_t contract the internal traces inside X_t ... W'_t := (C_1 ⊗ … ⊗ C_t) W_t,
T' := C T"; "inter-block pairings and internal traces preserve the train structure"). Statements on full words
`Fin D → ι` with prefix words embedded by `extW` (part Spine's convention, `prefix_rep`):
- `contrPC_eq`: `contrPC i0 P c = contrList i0 (traceSets P c)`;
- `contrList_perm`: pairwise disjoint trace sets can be contracted in any order;
- `contrList_rowsDep`: contraction inside `A` keeps dependence on the rows `A`;
- `contrList_rep`: if `F(extW (u ++ v)) = ∑_g U_g(extW u) R_g(v)` with `U_g` depending on the rows `< a` and the
  trace sets lie either in `[0, a)` or in `[a, a + b)`, then the contracted `F` has the same form with the contracted
  `U_g` (low traces) and new right factors (high traces). This is `W'_{t+1} ⊆ W'_t ⊗ (block t+1)` with the same
  generator index set `Fin s` (bond dimension still `≤ s`).
Proof plan. `contrPC_eq`: unfold `contrPC`, `traceSets`, `List.foldr_map`. `contrList_perm`: induction on
`List.Perm` (`List.Perm.rec`: `swap` needs the commutation `contr1 Z (contr1 Z' T) = contr1 Z' (contr1 Z T)` for
disjoint `Z, Z'`: unfold, `Finset.sum_comm`, the substituted words agree since `Z ∩ Z' = ∅`). `contrList_rowsDep`:
induction on `Zs`, unfold `contr1`, the substituted words agree on `A`. `contrList_rep`: induction on `Zs`; the step is
`contr1_nest_left` / `contr1_nest_right` (SpXContract) transported along `extW` (for `Z ⊆ iseg D a`:
`extW i0 (u ++ v)` with `l` on `Z` is `extW i0 ((u with l on Z') ++ v)`, `extW` lemmas of SpineWords/SpineBridge;
for `Z` in `[a, a+b)` the change is in `v`), carrying the low/high split through `List.filter`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- Contracting two disjoint sets `Z`, `Z'` in either order, evaluated at a word `w`. -/
private theorem spyg_contr1_apply (i0 : ι) {n : ℕ} {Z Z' : Finset (Fin n)} (hd : Disjoint Z Z')
    (T : (Fin n → ι) → ℝ) (w : Fin n → ι) :
    contr1 i0 Z (contr1 i0 Z' T) w = if (∀ a ∈ Z, w a = i0) ∧ (∀ a ∈ Z', w a = i0) then
      ∑ l : ι, ∑ k : ι, T (fun a => if a ∈ Z' then k else if a ∈ Z then l else w a) else 0 := by
  have hc : ∀ l : ι, (∀ a ∈ Z', (if a ∈ Z then l else w a) = i0) ↔ (∀ a ∈ Z', w a = i0) := by
    intro l
    refine forall₂_congr fun a ha => ?_
    have : a ∉ Z := fun h => Finset.disjoint_left.mp hd h ha
    simp [this]
  unfold contr1
  simp only [hc]
  by_cases h1 : ∀ a ∈ Z, w a = i0 <;> by_cases h2 : ∀ a ∈ Z', w a = i0
  · simp only [if_pos h1, if_pos h2, if_pos (And.intro h1 h2)]
  all_goals simp [h1, h2]

/-- Disjoint in-place contractions commute. -/
private theorem spyg_contr1_comm (i0 : ι) {n : ℕ} {Z Z' : Finset (Fin n)} (hd : Disjoint Z Z')
    (T : (Fin n → ι) → ℝ) :
    contr1 i0 Z (contr1 i0 Z' T) = contr1 i0 Z' (contr1 i0 Z T) := by
  funext w
  rw [spyg_contr1_apply i0 hd, spyg_contr1_apply i0 hd.symm]
  have hword : ∀ (l k : ι) (a : Fin n), (if a ∈ Z' then k else if a ∈ Z then l else w a)
      = (if a ∈ Z then l else if a ∈ Z' then k else w a) := by
    intro l k a
    by_cases h1 : a ∈ Z <;> by_cases h2 : a ∈ Z'
    · exact absurd h2 (Finset.disjoint_left.mp hd h1)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  by_cases h : (∀ a ∈ Z, w a = i0) ∧ (∀ a ∈ Z', w a = i0)
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    calc ∑ l : ι, ∑ k : ι, T (fun a => if a ∈ Z' then k else if a ∈ Z then l else w a)
        = ∑ l : ι, ∑ k : ι, T (fun a => if a ∈ Z then l else if a ∈ Z' then k else w a) := by
          simp only [hword]
      _ = ∑ k : ι, ∑ l : ι, T (fun a => if a ∈ Z then l else if a ∈ Z' then k else w a) := Finset.sum_comm
      _ = ∑ l : ι, ∑ k : ι, T (fun a => if a ∈ Z then k else if a ∈ Z' then l else w a) := rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

/-- Pairwise disjoint trace sets can be contracted in any order. -/
theorem contrList_perm (i0 : ι) {Zs Zs' : List (Finset (Fin D))} (h : Zs.Perm Zs') (hd : Zs.Pairwise Disjoint)
    (T : (Fin D → ι) → ℝ) : contrList i0 Zs T = contrList i0 Zs' T := by
  revert hd
  induction h with
  | nil => intro _; rfl
  | cons Z _ ih =>
    intro hd
    rw [List.pairwise_cons] at hd
    simp only [contrList, List.foldr_cons] at ih ⊢
    rw [ih hd.2]
  | swap x y l =>
    intro hd
    rw [List.pairwise_cons, List.pairwise_cons] at hd
    simp only [contrList, List.foldr_cons]
    exact spyg_contr1_comm i0 (hd.1 x (by simp)) _
  | trans h1 h2 ih1 ih2 =>
    intro hd
    exact (ih1 hd).trans (ih2 ((h1.pairwise_iff fun h => h.symm).mp hd))

/-- `contrPC` contracts exactly the trace sets `traceSets P c`, in list order. -/
theorem contrPC_eq (i0 : ι) (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) (T : (Fin D → ι) → ℝ) :
    contrPC i0 P c T = contrList i0 (traceSets P c) T := by
  unfold contrPC contrList traceSets
  rw [List.foldr_map]

/-- One contraction keeps the dependence on the rows `A` when `Z ⊆ A`. -/
private theorem spyg_contr1_rowsDep (i0 : ι) {A Z : Finset (Fin D)} (hZ : Z ⊆ A) {G : (Fin D → ι) → ℝ}
    (hG : RowsDep A G) : RowsDep A (contr1 i0 Z G) := by
  intro w w' hw
  have h1 : (∀ a ∈ Z, w a = i0) ↔ (∀ a ∈ Z, w' a = i0) := by
    constructor
    · intro h a ha; rw [← hw a (hZ ha)]; exact h a ha
    · intro h a ha; rw [hw a (hZ ha)]; exact h a ha
  unfold contr1
  by_cases h : ∀ a ∈ Z, w a = i0
  · rw [if_pos h, if_pos (h1.mp h)]
    apply Finset.sum_congr rfl
    intro l _
    apply hG
    intro c hc
    by_cases hcZ : c ∈ Z
    · simp [hcZ]
    · simp [hcZ, hw c hc]
  · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]

/-- Contracting traces inside `A` keeps the dependence on the rows `A`. -/
theorem contrList_rowsDep (i0 : ι) {A : Finset (Fin D)} {Zs : List (Finset (Fin D))} (hZ : ∀ Z ∈ Zs, Z ⊆ A)
    {F : (Fin D → ι) → ℝ} (hF : RowsDep A F) : RowsDep A (contrList i0 Zs F) := by
  induction Zs with
  | nil => exact hF
  | cons Z Zs ih =>
    have h1 := ih (fun Z' hZ' => hZ Z' (List.mem_cons_of_mem _ hZ'))
    exact spyg_contr1_rowsDep i0 (hZ Z List.mem_cons_self) h1

/-- Positions of a finite set of positions, as naturals. -/
private def spygVals (Z : Finset (Fin D)) : Finset ℕ := Z.image Fin.val

private theorem spyg_mem_vals (Z : Finset (Fin D)) (c : Fin D) : c.val ∈ spygVals Z ↔ c ∈ Z := by
  unfold spygVals
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, h⟩
    rwa [Fin.ext h] at hz
  · intro h
    exact ⟨c, h, rfl⟩

/-- Membership in the initial segment `iseg D a` is the bound `c < a`. -/
private theorem spyg_mem_iseg {a : ℕ} (c : Fin D) : c ∈ iseg D a ↔ c.val < a := by
  simp [iseg]

/-- The positions of `Z` lying in the block `[a, a + b)`, as a set of positions of the suffix word. -/
private def spyg_hi (a b : ℕ) (Z : Finset (Fin D)) : Finset (Fin b) :=
  univ.filter (fun k : Fin b => a + k.val ∈ spygVals Z)

private theorem spyg_mem_hi {a b : ℕ} (Z : Finset (Fin D)) (k : Fin b) :
    k ∈ spyg_hi a b Z ↔ a + k.val ∈ spygVals Z := by
  simp [spyg_hi]

/-- Extension of a word of length `n` evaluated at a position below `n`. -/
private theorem spyg_extW_of_lt {n : ℕ} (i0 : ι) (u : Fin n → ι) (c : Fin D) (hc : c.val < n) :
    extW (j := D) i0 u c = u ⟨c.val, hc⟩ := by
  simp only [extW]
  rw [dif_pos hc]

/-- Extension of a word of length `n` evaluated at a position at least `n`. -/
private theorem spyg_extW_beyond {n : ℕ} (i0 : ι) (u : Fin n → ι) (c : Fin D) (hc : ¬ c.val < n) :
    extW (j := D) i0 u c = i0 := by
  simp only [extW]
  rw [dif_neg hc]

/-- On the positions below `a`, the extension of an appended word is the extension of the prefix. -/
private theorem spyg_extW_low {a b : ℕ} (i0 : ι) (u : Fin a → ι) (v : Fin b → ι)
    (c : Fin D) (hc : c.val < a) :
    extW (j := D) i0 (Fin.append u v) c = extW (j := D) i0 u c := by
  have h1 : c.val < a + b := by omega
  rw [spyg_extW_of_lt i0 _ c h1, spyg_extW_of_lt i0 _ c hc]
  exact Fin.append_left u v ⟨c.val, hc⟩

/-- On the positions in `[a, a + b)`, the extension of an appended word reads the suffix. -/
private theorem spyg_extW_mid {a b : ℕ} (i0 : ι) (u : Fin a → ι) (v : Fin b → ι) (c : Fin D)
    (h1 : a ≤ c.val) (h2 : c.val < a + b) :
    extW (j := D) i0 (Fin.append u v) c = v ⟨c.val - a, by omega⟩ := by
  rw [spyg_extW_of_lt i0 _ c h2]
  have hk : (⟨c.val, h2⟩ : Fin (a + b)) = Fin.natAdd a ⟨c.val - a, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hk, Fin.append_right]

/-- On the positions at least `a`, the extension of an appended word does not depend on the prefix. -/
private theorem spyg_extW_high {a b : ℕ} (i0 : ι) (u u' : Fin a → ι) (v : Fin b → ι) (c : Fin D)
    (hc : ¬ c.val < a) :
    extW (j := D) i0 (Fin.append u v) c = extW (j := D) i0 (Fin.append u' v) c := by
  by_cases h2 : c.val < a + b
  · rw [spyg_extW_mid i0 u v c (by omega) h2, spyg_extW_mid i0 u' v c (by omega) h2]
  · rw [spyg_extW_beyond i0 _ c h2, spyg_extW_beyond i0 _ c h2]

/-- Substituting the letter `l` on the trace set `Z` of the prefix (`Z ⊆ iseg a`). -/
private theorem spyg_sub_low {a b : ℕ} (i0 : ι) {Z : Finset (Fin D)} (hZ : ∀ c ∈ Z, c.val < a)
    (l : ι) (u : Fin a → ι) (v : Fin b → ι) :
    (fun c : Fin D => if c ∈ Z then l else extW (j := D) i0 (Fin.append u v) c)
      = extW (j := D) i0 (Fin.append (fun k : Fin a => if k.val ∈ spygVals Z then l else u k) v) := by
  funext c
  by_cases hc : c.val < a
  · rw [spyg_extW_low i0 _ _ c hc, spyg_extW_of_lt i0 _ c hc, spyg_extW_low i0 _ _ c hc,
      spyg_extW_of_lt i0 _ c hc]
    by_cases hcZ : c ∈ Z
    · simp [hcZ, spyg_mem_vals]
    · simp [hcZ, spyg_mem_vals]
  · have hcZ : c ∉ Z := fun h => by have := hZ c h; omega
    simp only [hcZ, if_false]
    exact spyg_extW_high i0 u _ v c hc

/-- Substituting the letter `l` on the trace set `Z` of the prefix word (`Z ⊆ iseg a`), without appended part. -/
private theorem spyg_sub_low0 {a : ℕ} (i0 : ι) {Z : Finset (Fin D)} (hZ : ∀ c ∈ Z, c.val < a)
    (l : ι) (u : Fin a → ι) :
    (fun c : Fin D => if c ∈ Z then l else extW (j := D) i0 u c)
      = extW (j := D) i0 (fun k : Fin a => if k.val ∈ spygVals Z then l else u k) := by
  funext c
  by_cases hc : c.val < a
  · rw [spyg_extW_of_lt i0 _ c hc, spyg_extW_of_lt i0 _ c hc]
    by_cases hcZ : c ∈ Z
    · simp [hcZ, spyg_mem_vals]
    · simp [hcZ, spyg_mem_vals]
  · have hcZ : c ∉ Z := fun h => by have := hZ c h; omega
    simp only [hcZ, if_false]
    rw [spyg_extW_beyond i0 _ c hc, spyg_extW_beyond i0 _ c hc]

/-- Con
racting a trace inside the prefix commutes with the nesting representation. -/
private theorem spyg_contr1_low {a b s : ℕ} (i0 : ι) {Z : Finset (Fin D)}
    (hZ : ∀ c ∈ Z, c.val < a) (W : Fin s → (Fin D → ι) → ℝ) (R : Fin s → (Fin b → ι) → ℝ)
    (G : (Fin D → ι) → ℝ)
    (hG : ∀ (u : Fin a → ι) (v : Fin b → ι),
      G (extW (j := D) i0 (Fin.append u v)) = ∑ g, W g (extW (j := D) i0 u) * R g v)
    (u : Fin a → ι) (v : Fin b → ι) :
    contr1 i0 Z G (extW (j := D) i0 (Fin.append u v))
      = ∑ g, contr1 i0 Z (W g) (extW (j := D) i0 u) * R g v := by
  have hcond : (∀ c ∈ Z, extW (j := D) i0 (Fin.append u v) c = i0)
      ↔ (∀ c ∈ Z, extW (j := D) i0 u c = i0) := by
    have key : ∀ c ∈ Z, extW (j := D) i0 (Fin.append u v) c = extW (j := D) i0 u c :=
      fun c hc => spyg_extW_low i0 u v c (hZ c hc)
    constructor
    · intro h c hc; rw [← key c hc]; exact h c hc
    · intro h c hc; rw [key c hc]; exact h c hc
  unfold contr1
  by_cases hC : ∀ c ∈ Z, extW (j := D) i0 u c = i0
  · rw [if_pos (hcond.mpr hC)]
    simp only [if_pos hC, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [spyg_sub_low i0 hZ l u v, hG, spyg_sub_low0 i0 hZ l u]
  · rw [if_neg (fun h => hC (hcond.mp h))]
    simp only [if_neg hC, zero_mul, Finset.sum_const_zero]

/-- Contracting a trace inside the appended part: the contraction moves to the suffix factors. -/
private theorem spyg_contr1_high {a b s : ℕ} (hab : a + b ≤ D) (i0 : ι) {Z : Finset (Fin D)}
    (hZ : ∀ c ∈ Z, a ≤ c.val ∧ c.val < a + b) (W : Fin s → (Fin D → ι) → ℝ)
    (R : Fin s → (Fin b → ι) → ℝ) (G : (Fin D → ι) → ℝ)
    (hG : ∀ (u : Fin a → ι) (v : Fin b → ι),
      G (extW (j := D) i0 (Fin.append u v)) = ∑ g, W g (extW (j := D) i0 u) * R g v)
    (u : Fin a → ι) (v : Fin b → ι) :
    contr1 i0 Z G (extW (j := D) i0 (Fin.append u v))
      = ∑ g, W g (extW (j := D) i0 u) * contr1 i0 (spyg_hi a b Z) (R g) v := by
  have hcond : (∀ c ∈ Z, extW (j := D) i0 (Fin.append u v) c = i0)
      ↔ (∀ k ∈ spyg_hi a b Z, v k = i0) := by
    constructor
    · intro h k hk
      have hk' := (spyg_mem_hi Z k).mp hk
      have hkD : a + k.val < D := by have := k.isLt; omega
      have hcZ : (⟨a + k.val, hkD⟩ : Fin D) ∈ Z := (spyg_mem_vals Z _).mp hk'
      have h1 := h _ hcZ
      have hlt : a + k.val < a + b := by have := k.isLt; omega
      rw [spyg_extW_mid i0 u v _ (Nat.le_add_right a _) hlt] at h1
      simpa using h1
    · intro h c hc
      have hk : (⟨c.val - a, by have := hZ c hc; omega⟩ : Fin b) ∈ spyg_hi a b Z := by
        rw [spyg_mem_hi]
        have e : a + (c.val - a) = c.val := by have := hZ c hc; omega
        rw [e]
        exact (spyg_mem_vals Z c).mpr hc
      have h1 := h _ hk
      rw [spyg_extW_mid i0 u v c (hZ c hc).1 (hZ c hc).2]
      exact h1
  have hsub : ∀ l : ι, (fun c : Fin D => if c ∈ Z then l else extW (j := D) i0 (Fin.append u v) c)
      = extW (j := D) i0 (Fin.append u (fun k : Fin b => if k ∈ spyg_hi a b Z then l else v k)) := by
    intro l
    funext c
    by_cases h1 : c.val < a
    · have hcZ : c ∉ Z := fun h => by have := hZ c h; omega
      simp only [hcZ, if_false]
      rw [spyg_extW_low i0 u v c h1, spyg_extW_low i0 u _ c h1]
    · by_cases h2 : a + b ≤ c.val
      · have hcZ : c ∉ Z := fun h => by have := hZ c h; omega
        simp only [hcZ, if_false]
        rw [spyg_extW_beyond i0 _ c (by omega), spyg_extW_beyond i0 _ c (by omega)]
      · have hm : a ≤ c.val ∧ c.val < a + b := ⟨by omega, by omega⟩
        rw [spyg_extW_mid i0 u v c hm.1 hm.2, spyg_extW_mid i0 u _ c hm.1 hm.2]
        by_cases hcZ : c ∈ Z
        · have hk : (⟨c.val - a, by omega⟩ : Fin b) ∈ spyg_hi a b Z := by
            rw [spyg_mem_hi]
            have e : a + (c.val - a) = c.val := by omega
            rw [e]
            exact (spyg_mem_vals Z c).mpr hcZ
          simp [hcZ, hk]
        · have hk : (⟨c.val - a, by omega⟩ : Fin b) ∉ spyg_hi a b Z := by
            rw [spyg_mem_hi]
            have e : a + (c.val - a) = c.val := by omega
            rw [e, spyg_mem_vals]
            exact hcZ
          simp [hcZ, hk]
  unfold contr1
  by_cases hC : ∀ k ∈ spyg_hi a b Z, v k = i0
  · rw [if_pos (hcond.mpr hC)]
    simp only [if_pos hC, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [hsub l, hG]
  · rw [if_neg (fun h => hC (hcond.mp h))]
    simp only [if_neg hC, mul_zero, Finset.sum_const_zero]

/-- Contracting the traces `Zs` on the nested representation: the prefix traces stay with the prefix factors `U`,
the suffix traces are contracted on the right factors `R`. -/
theorem contrList_rep {a b s : ℕ} (hab : a + b ≤ D) (i0 : ι) (Zs : List (Finset (Fin D)))
    (hZd : Zs.Pairwise Disjoint) (hZ : ∀ Z ∈ Zs, Z ⊆ iseg D (a + b))
    (hsplit : ∀ Z ∈ Zs, Z ⊆ iseg D a ∨ Disjoint Z (iseg D a))
    (U : Fin s → (Fin D → ι) → ℝ) (hU : ∀ g, RowsDep (iseg D a) (U g))
    (F : (Fin D → ι) → ℝ) (hFd : RowsDep (iseg D (a + b)) F) (R : Fin s → (Fin b → ι) → ℝ)
    (hF : ∀ (u : Fin a → ι) (v : Fin b → ι), F (extW i0 (Fin.append u v)) = ∑ g, U g (extW i0 u) * R g v) :
    ∃ R' : Fin s → (Fin b → ι) → ℝ, ∀ (u : Fin a → ι) (v : Fin b → ι),
      contrList i0 Zs F (extW i0 (Fin.append u v)) =
        ∑ g, contrList i0 (Zs.filter (fun Z => decide (Z ⊆ iseg D a))) (U g) (extW i0 u) * R' g v := by
  have claim : ∀ L : List (Finset (Fin D)), (∀ Z ∈ L, Z ⊆ iseg D (a + b)) →
      (∀ Z ∈ L, Z ⊆ iseg D a ∨ Disjoint Z (iseg D a)) → ∀ (u : Fin a → ι) (v : Fin b → ι),
      contrList i0 L F (extW i0 (Fin.append u v)) =
        ∑ g, contrList i0 (L.filter (fun Z => decide (Z ⊆ iseg D a))) (U g) (extW i0 u) *
          contrList i0 ((L.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)) (R g) v := by
    intro L
    induction L with
    | nil =>
      intro _ _ u v
      exact hF u v
    | cons Z L ih =>
      intro hL hs u v
      have ih' := ih (fun Z' h => hL Z' (List.mem_cons_of_mem _ h))
        (fun Z' h => hs Z' (List.mem_cons_of_mem _ h))
      by_cases hlow : Z ⊆ iseg D a
      · have hZa : ∀ c ∈ Z, c.val < a := fun c hc => (spyg_mem_iseg c).mp (hlow hc)
        have hf1 : (Z :: L).filter (fun Z => decide (Z ⊆ iseg D a))
            = Z :: L.filter (fun Z => decide (Z ⊆ iseg D a)) :=
          List.filter_cons_of_pos (by simp [hlow])
        have hf2 : ((Z :: L).filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)
            = (L.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b) := by
          rw [List.filter_cons_of_neg (by simp [hlow])]
        rw [hf1, hf2]
        exact spyg_contr1_low i0 hZa
          (fun g => contrList i0 (L.filter (fun Z => decide (Z ⊆ iseg D a))) (U g))
          (fun g => contrList i0 ((L.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)) (R g))
          (contrList i0 L F) ih' u v
      · have hsp : Disjoint Z (iseg D a) := (hs Z List.mem_cons_self).resolve_left hlow
        have hZb : ∀ c ∈ Z, a ≤ c.val ∧ c.val < a + b := by
          intro c hc
          refine ⟨not_lt.mp (fun hlt => Finset.disjoint_left.mp hsp hc ((spyg_mem_iseg c).mpr hlt)), ?_⟩
          exact (spyg_mem_iseg (a := a + b) c).mp (hL Z List.mem_cons_self hc)
        have hf1 : (Z :: L).filter (fun Z => decide (Z ⊆ iseg D a))
            = L.filter (fun Z => decide (Z ⊆ iseg D a)) :=
          List.filter_cons_of_neg (by simp [hlow])
        have hf2 : ((Z :: L).filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)
            = spyg_hi a b Z :: (L.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b) := by
          rw [List.filter_cons_of_pos (by simp [hlow]), List.map_cons]
        rw [hf1, hf2]
        exact spyg_contr1_high hab i0 hZb
          (fun g => contrList i0 (L.filter (fun Z => decide (Z ⊆ iseg D a))) (U g))
          (fun g => contrList i0 ((L.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)) (R g))
          (contrList i0 L F) ih' u v
  exact ⟨fun g => contrList i0 ((Zs.filter (fun Z => decide (¬ Z ⊆ iseg D a))).map (spyg_hi a b)) (R g),
    fun u v => claim Zs hZ hsplit u v⟩

end GwExponent.Algebra

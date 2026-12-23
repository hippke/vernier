-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs

/-!
# In-place contraction of internal traces (package `SpXContract`)

Source: SPINE2.md Lemma 2.4 (the contractions `C_t`, `W'_t := (C_1 ⊗ … ⊗ C_t) W_t`, "C acts only on summed letters
that occur nowhere else, so Λ_{π,e}(T) = Λ'(T')") and Example 6.2 (why the contraction is needed).
A trace block `Z` (pattern block inside one train block with `e = 0`) contributes `blkF μ w Z 0 = [w constant on Z]`.
`contr1 i0 Z T` sums the common letter of `Z` and parks the dummy letter `i0` on `Z`, so the word space and the
prefix nesting are unchanged ("inter-block pairings preserve the train structure with the same bonds": the
contracted generators are nested with the same index set `Fin s`).

Statements.
- `trace_factor`: `blkF μ w Z 0 = [∃ l, w ≡ l on Z]` for nonempty `Z`.
- `contr1_lam`: for a test function `g'` that does not look at `Z`,
  `∑_w T w [w constant on Z] g'(w) = ∑_w contr1 i0 Z T w · g'(w)`.
- `contr1_nest_left` / `contr1_nest_right`: contraction of a trace in the prefix part / in the appended part commutes
  with the nesting representation `T (u ++ v) = ∑_g G g u Q g v`.
- `tNormSq_contr1_le`: `‖contr1 i0 Z T‖² ≤ |ι| ‖T‖²` (the worst case of Example 6.2; recorded, not used).

Proof plan.
1. `trace_factor`: `Fintype.sum_ite_eq`-style: for `Z` nonempty at most one `l` satisfies `∀ a ∈ Z, w a = l`.
2. `contr1_lam`: split the word sum by the restriction of `w` off `Z` and the letter on `Z`: the map
   `(w, l) ↦ (a ↦ if a ∈ Z then l else w a)` restricted to `{w = i0 on Z}` is a bijection onto words constant on `Z`
   (`Finset.sum_bij'` or `Fintype.sum_equiv`); `g'` is unchanged by `hg'`.
3. Nesting: `contr1` with `Z` the image of a set of positions under `Fin.castAdd` (resp. `Fin.natAdd`) only modifies
   the `u` part (resp. `v` part): `Fin.append_left`, `Fin.append_right`, `Finset.sum_congr`, `Finset.mul_sum`.
4. Norm: Cauchy-Schwarz over `l` (`Finset.sum_mul_sq_le_sq_mul_sq`), then the same bijection as in 2.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For nonempty `Z` the block factor at exponent `0` is the indicator that `w` is constant on `Z`. -/
theorem trace_factor {n : ℕ} (μ : ι → ℝ) (w : Fin n → ι) {Z : Finset (Fin n)} (hZ : Z.Nonempty) :
    blkF μ w Z 0 = if ∃ l, ∀ a ∈ Z, w a = l then 1 else 0 := by
  obtain ⟨a₀, ha₀⟩ := hZ
  unfold blkF
  simp only [pow_zero]
  by_cases h : ∃ l, ∀ a ∈ Z, w a = l
  · rw [if_pos h]
    obtain ⟨l, hl⟩ := h
    rw [Finset.sum_eq_single l]
    · rw [if_pos hl]
    · intro l' _ hl'
      exact if_neg (fun h' => hl' ((h' a₀ ha₀).symm.trans (hl a₀ ha₀)))
    · intro h'
      exact absurd (Finset.mem_univ l) h'
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun l _ => if_neg (fun hl => h ⟨l, hl⟩))

/-- Pointwise: the constant-on-`Z` indicator times `g'` is the sum over the letter `l` of the constant-`l` terms. -/
theorem contr1_lam {n : ℕ} (i0 : ι) {Z : Finset (Fin n)} (hZ : Z.Nonempty) (T g' : (Fin n → ι) → ℝ)
    (hg' : ∀ w w', (∀ a ∉ Z, w a = w' a) → g' w = g' w') :
    ∑ w, T w * ((if ∃ l, ∀ a ∈ Z, w a = l then 1 else 0) * g' w) = ∑ w, contr1 i0 Z T w * g' w := by
  obtain ⟨a₀, ha₀⟩ := hZ
  have hL : ∀ w : Fin n → ι, T w * ((if ∃ l, ∀ a ∈ Z, w a = l then (1 : ℝ) else 0) * g' w)
      = ∑ l : ι, if ∀ a ∈ Z, w a = l then T w * g' w else 0 := by
    intro w
    by_cases h : ∃ l, ∀ a ∈ Z, w a = l
    · obtain ⟨l, hl⟩ := h
      have hex : ∃ l, ∀ a ∈ Z, w a = l := ⟨l, hl⟩
      rw [if_pos hex, Finset.sum_eq_single l]
      · rw [if_pos hl, one_mul]
      · intro l' _ hl'
        exact if_neg (fun h' => hl' ((h' a₀ ha₀).symm.trans (hl a₀ ha₀)))
      · intro h'
        exact absurd (Finset.mem_univ l) h'
    · rw [if_neg h, zero_mul, mul_zero]
      symm
      exact Finset.sum_eq_zero (fun l _ => if_neg (fun hl => h ⟨l, hl⟩))
  have hR : ∀ w : Fin n → ι, contr1 i0 Z T w * g' w
      = ∑ l : ι, if ∀ a ∈ Z, w a = i0 then
          T (fun a => if a ∈ Z then l else w a) * g' (fun a => if a ∈ Z then l else w a) else 0 := by
    intro w
    unfold contr1
    by_cases hc : ∀ a ∈ Z, w a = i0
    · simp only [if_pos hc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [hg' w (fun a => if a ∈ Z then l else w a) (fun a ha => by simp [ha])]
    · simp only [if_neg hc, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun w _ => hL w), Finset.sum_congr rfl (fun w _ => hR w), Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v a => if a ∈ Z then i0 else v a) (fun w a => if a ∈ Z then l else w a)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro a ha
    simp [ha]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro a ha
    simp [ha]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    funext a
    by_cases ha : a ∈ Z
    · simp [ha, hv a ha]
    · simp [ha]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    funext a
    by_cases ha : a ∈ Z
    · simp [ha, hw a ha]
    · simp [ha]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have e : (fun a => if a ∈ Z then l else (if a ∈ Z then i0 else v a)) = v := by
      funext a
      by_cases ha : a ∈ Z
      · simp [ha, hv a ha]
      · simp [ha]
    dsimp only
    rw [e]

/-- Contraction of a trace in the prefix part commutes with the nesting `T (u ++ v) = ∑ k, G k u * Q k v`. -/
theorem contr1_nest_left {s a b : ℕ} (i0 : ι) (Z : Finset (Fin a)) (G : Fin s → (Fin a → ι) → ℝ)
    (Q : Fin s → (Fin b → ι) → ℝ) (T : (Fin (a + b) → ι) → ℝ)
    (hT : ∀ u v, T (Fin.append u v) = ∑ k, G k u * Q k v) :
    ∀ u v, contr1 i0 (Z.map (Fin.castAddEmb b)) T (Fin.append u v) = ∑ k, contr1 i0 Z (G k) u * Q k v := by
  intro u v
  have hmem : ∀ y : Fin a, Fin.castAdd b y ∈ Z.map (Fin.castAddEmb b) ↔ y ∈ Z := by
    intro y
    simp [Finset.mem_map]
  have hnot : ∀ y : Fin b, Fin.natAdd a y ∉ Z.map (Fin.castAddEmb b) := by
    intro y h
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
    have h1 := congrArg Fin.val hz
    simp at h1
    have := z.isLt
    omega
  have hcond : (∀ x ∈ Z.map (Fin.castAddEmb b), Fin.append u v x = i0) ↔ ∀ y ∈ Z, u y = i0 := by
    constructor
    · intro h y hy
      have := h (Fin.castAdd b y) ((hmem y).mpr hy)
      simpa using this
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simpa using h y hy
  -- the nested representation applied to the contracted prefix `u` (letters `l` on `Z`)
  have key : ∀ l : ι, T (fun x => if x ∈ Z.map (Fin.castAddEmb b) then l else Fin.append u v x)
      = ∑ k, G k (fun y => if y ∈ Z then l else u y) * Q k v := by
    intro l
    rw [← hT]
    congr 1
    funext x
    induction x using Fin.addCases with
    | left y => simp [Fin.append_left, hmem y]
    | right y => simp [Fin.append_right, hnot y]
  unfold contr1
  simp only [hcond]
  by_cases hc : ∀ y ∈ Z, u y = i0
  · simp only [if_pos hc, key, Finset.sum_mul]
    exact Finset.sum_comm
  · simp only [if_neg hc, zero_mul, Finset.sum_const_zero]

/-- Contraction of a trace in the appended part commutes with the nesting `T (u ++ v) = ∑ k, G k u * Q k v`. -/
theorem contr1_nest_right {s a b : ℕ} (i0 : ι) (Z : Finset (Fin b)) (G : Fin s → (Fin a → ι) → ℝ)
    (Q : Fin s → (Fin b → ι) → ℝ) (T : (Fin (a + b) → ι) → ℝ)
    (hT : ∀ u v, T (Fin.append u v) = ∑ k, G k u * Q k v) :
    ∀ u v, contr1 i0 (Z.map (Fin.natAddEmb a)) T (Fin.append u v) = ∑ k, G k u * contr1 i0 Z (Q k) v := by
  intro u v
  have hmem : ∀ y : Fin b, Fin.natAdd a y ∈ Z.map (Fin.natAddEmb a) ↔ y ∈ Z := by
    intro y
    simp [Finset.mem_map]
  have hnot : ∀ y : Fin a, Fin.castAdd b y ∉ Z.map (Fin.natAddEmb a) := by
    intro y h
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
    have h1 := congrArg Fin.val hz
    simp at h1
    have := y.isLt
    omega
  have hcond : (∀ x ∈ Z.map (Fin.natAddEmb a), Fin.append u v x = i0) ↔ ∀ y ∈ Z, v y = i0 := by
    constructor
    · intro h y hy
      have := h (Fin.natAdd a y) ((hmem y).mpr hy)
      simpa using this
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simpa using h y hy
  have key : ∀ l : ι, T (fun x => if x ∈ Z.map (Fin.natAddEmb a) then l else Fin.append u v x)
      = ∑ k, G k u * Q k (fun y => if y ∈ Z then l else v y) := by
    intro l
    rw [← hT]
    congr 1
    funext x
    induction x using Fin.addCases with
    | left y => simp [Fin.append_left, hnot y]
    | right y => simp [Fin.append_right, hmem y]
  unfold contr1
  simp only [hcond]
  by_cases hc : ∀ y ∈ Z, v y = i0
  · simp only [if_pos hc, key, Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [if_neg hc, mul_zero, Finset.sum_const_zero]

/-- Norm bound of one contraction for nonempty `Z` (the true version of `tNormSq_contr1_le`;
the frozen statement omits `Z.Nonempty` and is false for `Z = ∅`). -/
theorem tNormSq_contr1_le_of_nonempty {n : ℕ} (i0 : ι) {Z : Finset (Fin n)} (hZ : Z.Nonempty)
    (T : (Fin n → ι) → ℝ) :
    tNormSq (contr1 i0 Z T) ≤ Fintype.card ι * tNormSq T := by
  obtain ⟨a₀, ha₀⟩ := hZ
  classical
  set A : Finset (Fin n → ι) := univ.filter (fun w => ∀ a ∈ Z, w a = i0) with hA
  set φ : ι × (Fin n → ι) → (Fin n → ι) := fun p => fun a => if a ∈ Z then p.1 else p.2 a with hφ
  have h1 : tNormSq (contr1 i0 Z T) = ∑ w ∈ A, (∑ l : ι, T (φ (l, w))) ^ 2 := by
    unfold tNormSq contr1
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : ∀ a ∈ Z, w a = i0 <;> simp [h, hφ]
  have h2 : ∀ w, (∑ l : ι, T (φ (l, w))) ^ 2 ≤ Fintype.card ι * ∑ l : ι, T (φ (l, w)) ^ 2 := by
    intro w
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun l => T (φ (l, w)))
    simpa using this
  have h3 : ∑ p ∈ (univ : Finset ι) ×ˢ A, T (φ p) ^ 2 ≤ tNormSq T := by
    have hinj : Set.InjOn φ ↑((univ : Finset ι) ×ˢ A) := by
      rintro ⟨l, w⟩ hp ⟨l', w'⟩ hp' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and,
        hA, Finset.mem_filter] at hp hp'
      have hl : l = l' := by
        have := congrFun he a₀
        simpa [hφ, ha₀] using this
      subst hl
      refine Prod.ext rfl (funext fun a => ?_)
      by_cases ha : a ∈ Z
      · show w a = w' a; rw [hp a ha, hp' a ha]
      · have := congrFun he a
        simpa [hφ, ha] using this
    rw [← Finset.sum_image (f := fun v => T v ^ 2) hinj]
    unfold tNormSq
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc tNormSq (contr1 i0 Z T) = ∑ w ∈ A, (∑ l : ι, T (φ (l, w))) ^ 2 := h1
    _ ≤ ∑ w ∈ A, (Fintype.card ι * ∑ l : ι, T (φ (l, w)) ^ 2) := Finset.sum_le_sum fun w _ => h2 w
    _ = Fintype.card ι * ∑ p ∈ (univ : Finset ι) ×ˢ A, T (φ p) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product_right, Finset.sum_comm]
    _ ≤ Fintype.card ι * tNormSq T := by
        gcongr

/-- Norm bound of one contraction (Example 6.2). Recorded, not used. -/
theorem tNormSq_contr1_le {n : ℕ} (i0 : ι) (Z : Finset (Fin n)) (hZ : Z.Nonempty) (T : (Fin n → ι) → ℝ) :
    tNormSq (contr1 i0 Z T) ≤ Fintype.card ι * tNormSq T := by
  exact tNormSq_contr1_le_of_nonempty i0 hZ T

end GwExponent.Algebra

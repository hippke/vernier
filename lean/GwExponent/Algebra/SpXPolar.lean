-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import GwExponent.Algebra.SpinePolHom
import GwExponent.Algebra.SpineChainSupp
import GwExponent.Algebra.CircBGradHom
import GwExponent.Algebra.CircBRowSum
import GwExponent.Algebra.CircRows

/-!
# Polarisation identity without H1 (package `SpXPolar`)

Source: SPINE2.md Lemma 1.1: `⟨P_D, y^{⊗D}⟩ = D! p_D(y)` for every polynomial `p` and `D ≥ 0`
(this corrects the remark after MLS.md Lemma 2.1, which claims `∑_α c_α (D!/α!) y^α`).
Here `P_D = polTensor C D` (part `Spine`), `p = toPoly C`, `p_D` its homogeneous component of degree `D`.

Proof plan (row-evaluation homomorphism, as CircB's `polar_colEval`, but for Spine's `polI`).
1. Row evaluation with a probability weight `ν : ι → ℝ`, `∑ ν = 1`:
   `rowEv y ν P I := ∑_w P I w ∏_{k ∈ I} y (w k) ∏_{k ∉ I} ν (w k)`. For `P` with `RowsDep I (P I)` (SpineChainSupp
   `polI_val_rowsDep`), the factor `∏_{k ∉ I} ν` sums to `1`.
2. `rowEv` maps `polI D` to `gradI D y` (CircBDefs): `add` linear; `var i ↦ [I = {k}] y_i`; `const c ↦ [I = ∅] c`;
   `rconv ↦ ∑_{I1 ⊆ I} rowEv P I1 · rowEv Q (I \ I1)` (split the product over `k ∈ I` as `I1 ⊔ (I \ I1)`,
   `CircBRowSum.sum_rowsDep_mul`-style argument).
3. `run_map` (CircInterp) with the subtype `{P // ∀ I, RowsDep I (P I)}` gives `rowEv y ν ((polI D).run C) =
   (gradI D y).run C`, and `gradI_run` (CircBGradHom) gives `gradHom D y (toPoly C)`, whose value at `I = univ` is
   `D! · eval y (homogeneousComponent D (toPoly C))` (unfold `gradHom`, `card_univ`, `Fintype.card_fin`).
4. At `I = univ` the factor `∏_{k ∉ univ} ν` is empty, so `rowEv` is `tEval (polTensor C D) y`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row evaluation of a component family at the row set `I`: the weight `y` on the rows of `I`, the probability
weight `ε` on the other rows, `∑_w P I w ∏_c (if c ∈ I then y (w c) else ε (w c))`. -/
private noncomputable def polRowE {D : ℕ} (y ε : ι → ℝ) (P : Finset (Fin D) → (Fin D → ι) → ℝ)
    (I : Finset (Fin D)) : ℝ :=
  ∑ w : Fin D → ι, P I w * ∏ c, (if c ∈ I then y (w c) else ε (w c))

/-- The per-row factor of the singleton row set `{c0}` for the variable `i`: `z ↦ y z` at the row `c0` if `z = i`,
`0` there, and `ε z` on every other row. -/
private noncomputable def polG {D : ℕ} (y ε : ι → ℝ) (i : ι) (c0 c : Fin D) (z : ι) : ℝ :=
  if c = c0 then (if z = i then y z else 0) else ε z

/-- The weights `ε` sum to one over all words: `∑_w ∏_c ε (w c) = 1`. -/
private theorem sum_prod_eps' {D : ℕ} (ε : ι → ℝ) (hε : ∑ z, ε z = 1) :
    ∑ w : Fin D → ι, ∏ c, ε (w c) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin D) (z : ι) => ε z)
  simp only [hε, Finset.prod_const_one] at h
  exact h.symm

/-- Row dependence of the polarised input `x_i`: it reads only the row of a singleton row set. -/
private theorem polVar_dep {D : ℕ} (i : ι) (I : Finset (Fin D)) : RowsDep I (polVar i I) := by
  intro w w' hw
  have hiff : (∃ k, I = {k} ∧ w k = i) ↔ (∃ k, I = {k} ∧ w' k = i) := by
    constructor
    · rintro ⟨k, hk, hwk⟩
      exact ⟨k, hk, (hw k (by rw [hk]; exact Finset.mem_singleton_self k)).symm.trans hwk⟩
    · rintro ⟨k, hk, hwk⟩
      exact ⟨k, hk, (hw k (by rw [hk]; exact Finset.mem_singleton_self k)).trans hwk⟩
  unfold polVar
  by_cases h : ∃ k, I = {k} ∧ w k = i
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- A finite sum of row-`I`-dependent functions is row-`I`-dependent. -/
private theorem polRowsDep_sum {D : ℕ} {κ : Type*} (I : Finset (Fin D)) (s : Finset κ)
    (f : κ → (Fin D → ι) → ℝ) (h : ∀ k ∈ s, RowsDep I (f k)) :
    RowsDep I (fun w => ∑ k ∈ s, f k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w w' _; simp
  | insert a s ha ih =>
    intro w w' hw
    have h1 : f a w = f a w' := h a (Finset.mem_insert_self a s) w w' hw
    have h2 : ∑ k ∈ s, f k w = ∑ k ∈ s, f k w' :=
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) w w' hw
    show ∑ k ∈ insert a s, f k w = ∑ k ∈ insert a s, f k w'
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]

/-- Invariant subtype interpretation: the operations of `polI D`, on families whose value at every row set `I`
depends only on the rows of `I`. -/
private noncomputable def polDepI (D : ℕ) :
    Interp ι {P : Finset (Fin D) → (Fin D → ι) → ℝ // ∀ I, RowsDep I (P I)} where
  add a b := ⟨fun I w => a.1 I w + b.1 I w, fun I w w' hw => by
    show a.1 I w + b.1 I w = a.1 I w' + b.1 I w'
    rw [a.2 I w w' hw, b.2 I w w' hw]⟩
  mul a b := ⟨rconv a.1 b.1, fun I =>
    polRowsDep_sum I I.powerset (fun I1 w => a.1 I1 w * b.1 (I \ I1) w) (fun I1 hI1 =>
      rowsDep_mul (rowsDep_mono (Finset.mem_powerset.1 hI1) (a.2 I1))
        (rowsDep_mono Finset.sdiff_subset (b.2 (I \ I1))))⟩
  var i := ⟨polVar i, fun I => polVar_dep i I⟩
  const c := ⟨polConst (ι := ι) c, fun I => fun _ _ _ => rfl⟩
  zero := ⟨fun _ _ => 0, fun _ _ _ _ => rfl⟩

/-- Row evaluation is additive. -/
private theorem polRowE_add {D : ℕ} (y ε : ι → ℝ) (P Q : Finset (Fin D) → (Fin D → ι) → ℝ)
    (I : Finset (Fin D)) :
    polRowE y ε (fun I w => P I w + Q I w) I = polRowE y ε P I + polRowE y ε Q I := by
  unfold polRowE
  simp only [add_mul, Finset.sum_add_distrib]

/-- Row evaluation of the zero family is zero. -/
private theorem polRowE_zero {D : ℕ} (y ε : ι → ℝ) (I : Finset (Fin D)) :
    polRowE y ε (fun _ _ => 0) I = 0 := by
  unfold polRowE
  simp

/-- Row evaluation turns the row convolution into the subset convolution of the row evaluations. -/
private theorem polRowE_rconv {D : ℕ} (y ε : ι → ℝ) (hε : ∑ z, ε z = 1)
    (P Q : Finset (Fin D) → (Fin D → ι) → ℝ) (hP : ∀ I, RowsDep I (P I)) (hQ : ∀ I, RowsDep I (Q I))
    (I : Finset (Fin D)) :
    polRowE y ε (rconv P Q) I = ∑ I1 ∈ I.powerset, polRowE y ε P I1 * polRowE y ε Q (I \ I1) := by
  have hL : ∑ w : Fin D → ι, rconv P Q I w * ∏ c, (if c ∈ I then y (w c) else ε (w c)) =
      ∑ I1 ∈ I.powerset, ∑ w : Fin D → ι,
        P I1 w * Q (I \ I1) w * ∏ c, (if c ∈ I then y (w c) else ε (w c)) := by
    simp only [rconv, Finset.sum_mul]
    exact Finset.sum_comm
  unfold polRowE
  rw [hL]
  refine Finset.sum_congr rfl (fun I1 hI1 => ?_)
  have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
  have key := sum_rowsDep_mul y ε hε (Finset.disjoint_sdiff) (hP I1) (hQ (I \ I1))
  rw [Finset.union_sdiff_of_subset hsub] at key
  exact key

/-- The singleton-row value of a polarised input: `∑_w [w c0 = i] ∏ ... = y i`. -/
private theorem polVar_singleton {D : ℕ} (i : ι) (c0 : Fin D) (w : Fin D → ι) :
    polVar i {c0} w = if w c0 = i then 1 else 0 := by
  unfold polVar
  by_cases h : w c0 = i
  · rw [if_pos ⟨c0, rfl, h⟩, if_pos h]
  · rw [if_neg, if_neg h]
    rintro ⟨k, hk, hk'⟩
    obtain rfl := Finset.singleton_inj.mp hk
    exact h hk'

/-- Row evaluation of a polarised input on a singleton row set is the weight `y i`. -/
private theorem polRowE_var_singleton {D : ℕ} (y ε : ι → ℝ) (hε : ∑ z, ε z = 1) (i : ι) (c0 : Fin D) :
    polRowE y ε (polVar i) {c0} = y i := by
  have hsplit : ∀ f : Fin D → ℝ, ∏ c, f c = f c0 * ∏ c ∈ Finset.univ.erase c0, f c :=
    fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c0)).symm
  have hR : ∀ w : Fin D → ι, ∏ c, (if c ∈ ({c0} : Finset (Fin D)) then y (w c) else ε (w c)) =
      y (w c0) * ∏ c ∈ Finset.univ.erase c0, ε (w c) := by
    intro w
    rw [hsplit]
    congr 1
    · simp
    · exact Finset.prod_congr rfl (fun c hc => by simp [Finset.ne_of_mem_erase hc])
  have hH : ∀ w : Fin D → ι, ∏ c, polG y ε i c0 c (w c) =
      (if w c0 = i then y (w c0) else 0) * ∏ c ∈ Finset.univ.erase c0, ε (w c) := by
    intro w
    rw [hsplit]
    congr 1
    · simp [polG]
    · exact Finset.prod_congr rfl (fun c hc => by simp [polG, Finset.ne_of_mem_erase hc])
  have hpt : ∀ w : Fin D → ι, polVar i {c0} w *
      ∏ c, (if c ∈ ({c0} : Finset (Fin D)) then y (w c) else ε (w c)) = ∏ c, polG y ε i c0 c (w c) := by
    intro w
    rw [hR, hH, polVar_singleton]
    by_cases hw : w c0 = i <;> simp [hw]
  unfold polRowE
  rw [Finset.sum_congr rfl (fun w _ => hpt w)]
  refine Eq.trans (Fintype.prod_sum (fun (c : Fin D) (z : ι) => polG y ε i c0 c z)).symm ?_
  have hsum : ∀ c : Fin D, ∑ z, polG y ε i c0 c z = if c = c0 then y i else 1 := by
    intro c
    by_cases hc : c = c0
    · subst hc
      simp [polG]
    · simp [polG, hc, hε]
  simp only [hsum]
  simp

/-- Row evaluation of a polarised input: `y i` on the singleton row sets, `0` elsewhere. -/
private theorem polRowE_polVar {D : ℕ} (y ε : ι → ℝ) (hε : ∑ z, ε z = 1) (i : ι) (I : Finset (Fin D)) :
    polRowE y ε (polVar i) I = if I.card = 1 then y i else 0 := by
  by_cases hc : I.card = 1
  · obtain ⟨c0, rfl⟩ := Finset.card_eq_one.mp hc
    rw [if_pos hc]
    exact polRowE_var_singleton y ε hε i c0
  · rw [if_neg hc]
    have h0 : ∀ w : Fin D → ι, polVar i I w = 0 := by
      intro w
      unfold polVar
      rw [if_neg]
      rintro ⟨k, hk, -⟩
      apply hc
      rw [hk, Finset.card_singleton]
    unfold polRowE
    simp [h0]

/-- Row evaluation of a polarised constant: `c` on the empty row set, `0` elsewhere. -/
private theorem polRowE_polConst {D : ℕ} (y ε : ι → ℝ) (hε : ∑ z, ε z = 1) (c : ℝ) (I : Finset (Fin D)) :
    polRowE y ε (polConst (ι := ι) c) I = if I = ∅ then c else 0 := by
  by_cases hI : I = ∅
  · subst hI
    rw [if_pos rfl]
    unfold polRowE
    have hw : ∀ w : Fin D → ι, polConst (ι := ι) c ∅ w *
        ∏ x, (if x ∈ (∅ : Finset (Fin D)) then y (w x) else ε (w x)) = c * ∏ x, ε (w x) := by
      intro w
      simp [polConst]
    rw [Finset.sum_congr rfl (fun w _ => hw w), ← Finset.mul_sum, sum_prod_eps' (D := D) ε hε, mul_one]
  · rw [if_neg hI]
    unfold polRowE
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have h0 : polConst (ι := ι) c I w = 0 := by simp [polConst, hI]
    rw [h0, zero_mul]

/-- The polarisation identity on a nonempty alphabet: row evaluation at the full row set is the diagonal
evaluation `tEval`, and it carries `polI` to the graded semantics `gradI`. -/
private theorem tEval_polTensor_main {D : ℕ} (hne : Nonempty ι) (C : Circuit ι) (y : ι → ℝ) :
    tEval (polTensor C D) y =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
  obtain ⟨z0⟩ := hne
  obtain ⟨ε, hε⟩ : ∃ ε : ι → ℝ, ∑ z, ε z = 1 :=
    ⟨fun z => if z = z0 then 1 else 0, by simp⟩
  -- the polarised run lives in the invariant subtype
  have h1 : (polI D).run C = ((polDepI D).run C).1 :=
    Interp.run_map (polDepI D) (polI D) Subtype.val (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl C
  -- row evaluation carries the invariant run to the graded run
  have h2 : (gradI D y).run C = fun I => polRowE y ε ((polDepI D).run C).1 I :=
    Interp.run_map (polDepI D) (gradI D y) (fun P I => polRowE y ε P.1 I)
      (fun a b => funext fun I => polRowE_add y ε a.1 b.1 I)
      (fun a b => funext fun I => polRowE_rconv y ε hε a.1 b.1 a.2 b.2 I)
      (fun i => funext fun I => polRowE_polVar y ε hε i I)
      (fun c => funext fun I => polRowE_polConst y ε hε c I)
      (funext fun I => polRowE_zero y ε I) C
  have h3 : gradHom D y (toPoly C) univ = polRowE y ε ((polDepI D).run C).1 univ := by
    rw [← gradI_run D y C]
    exact congrFun h2 univ
  have h4 : polTensor C D = ((polDepI D).run C).1 univ := congrFun h1 univ
  have h5 : polRowE y ε ((polDepI D).run C).1 univ = tEval (polTensor C D) y := by
    unfold polRowE tEval
    rw [h4]
    simp
  have h6 : gradHom D y (toPoly C) univ =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
    unfold gradHom
    rw [Finset.card_univ, Fintype.card_fin]
  rw [← h6, h3, h5]

/-- The case `D = 0` for any alphabet: the single word and the single row set `∅` give the constant term. -/
private theorem tEval_polTensor_zero (C : Circuit ι) (y : ι → ℝ) :
    tEval (polTensor C 0) y =
      ((0 : ℕ).factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent 0 (toPoly C)) := by
  let w0 : Fin 0 → ι := fun i => i.elim0
  have hrun : (gradI 0 y).run C = fun I => (polI 0).run C I w0 :=
    Interp.run_map (polI 0) (gradI 0 y) (fun P I => P I w0) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i => funext fun I => by
        obtain rfl := Finset.eq_empty_of_isEmpty I
        simp [polI, polVar, gradI])
      (fun c => funext fun I => by
        obtain rfl := Finset.eq_empty_of_isEmpty I
        simp [polI, polConst, gradI])
      rfl C
  have hsum : tEval (polTensor C 0) y = (polI 0).run C univ w0 := by
    unfold tEval
    rw [Fintype.sum_unique]
    have hd : (default : Fin 0 → ι) = w0 := Subsingleton.elim _ _
    rw [hd, Fin.prod_univ_zero, mul_one]
    rfl
  rw [hsum, ← congrFun hrun univ, gradI_run]
  unfold gradHom
  rw [Finset.card_univ, Fintype.card_fin]

/-- The case of an empty alphabet and `D ≥ 1`: both sides vanish. -/
private theorem tEval_polTensor_empty_pos [IsEmpty ι] (C : Circuit ι) {D : ℕ} (hD : 0 < D) (y : ι → ℝ) :
    tEval (polTensor C D) y =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
  have hdeg : MvPolynomial.homogeneousComponent D (toPoly C) = 0 := by
    rw [MvPolynomial.eq_C_of_isEmpty (toPoly C)]
    apply MvPolynomial.homogeneousComponent_eq_zero
    rw [MvPolynomial.totalDegree_C]
    omega
  have hz : tEval (polTensor C D) y = 0 := by
    unfold tEval
    exact Finset.sum_eq_zero (fun w _ => (IsEmpty.false (w ⟨0, hD⟩)).elim)
  rw [hz, hdeg]
  simp

theorem tEval_polTensor_any (C : Circuit ι) (D : ℕ) (y : ι → ℝ) :
    tEval (polTensor C D) y =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact tEval_polTensor_zero C y
    · exact tEval_polTensor_empty_pos C hD y
  · exact tEval_polTensor_main hne C y

end GwExponent.Algebra

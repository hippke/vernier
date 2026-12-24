-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgLinear

/-!
# Hadamard layer and preparation (package `QgHadLayer`)

Statements.
* `hadLayer_apply`: Hadamard gates on all `n` input wires act as the Walsh-Hadamard transform of the input part:
  `(hadLayer n A).run ψ y = 2^{-n/2} ∑_x (-1)^{|x ∧ inPart y|} ψ (Sum.elim x (ancPart y))`;
* `run_hadLayer_embed`: `(hadLayer n A).run (embed fl φ) = embed fl (walsh φ)`;
* `run_prep`: `(prep fl).run (ket 0) = embed fl (unif n)`.

Source: standard.

Proof plan.
1. Generalise: for `k ≤ n`, the first `k` gates (`(List.finRange n).take k`, or induction over `Fin`-lists via
   `List.finRange_succ` / `List.ofFn`) act as the transform on the wires `i < k`:
   `run ψ y = 2^{-k/2} ∑_{z : Fin k → Bool} (-1)^{|z ∧ y|_{<k}} ψ (y with inputs i < k replaced by z)`.
   Induction step: one Hadamard on wire `inl k` (`Gate.apply`, `.had` case): split the new sum over `z` into
   `z k = false/true` (`Fin.consEquiv`-style `Fintype.sum_equiv`, or `Fin.sum_univ_succ` on `Fin (k+1) → Bool` via
   `Fin.snocEquiv`/`Fin.consEquiv`); the sign factor `(-1)^{y_k z_k}` is `if y k then -1 else 1` when `z k = true`.
   Alternatively prove the formula for an arbitrary `Finset` of input wires by `Finset.induction_on`.
2. `k = n` gives `hadLayer_apply` (`2^{-n/2} = (√(2^n))⁻¹`, `Real.sqrt_eq_rpow`, `Real.sqrt_mul_self`).
3. `run_hadLayer_embed`: pointwise, `hadLayer_apply`; for a clean `y` the ancilla part is preserved, so the sum is
   `walsh φ (inPart y) · s(b)/√2`; for non-clean `y` every term is `0`.
4. `run_prep`: the first two gates map `ket 0` to `ket(0) ⊗ |−⟩` on the flag: NOT gives `ket (update 0 fl true)`
   (`CCircuit.run_toQ_ket`-style one-gate computation), H on the flag gives `(ket y0 - ket y1)/√2`; this is
   `embed fl (EuclideanSpace.single 0 1)`.  Then 3 and `walsh (single 0 1) = unif n` (direct: every sign is `1` at `x = 0`).
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- Replace the inputs in `S` by the indicator of `U`, keep everything else. -/
private def qghRepl (S U : Finset (Fin n)) (y : Fin n ⊕ A → Bool) : Fin n ⊕ A → Bool :=
  fun w => Sum.elim (fun i => if i ∈ S then decide (i ∈ U) else y (Sum.inl i)) (fun b => y (Sum.inr b)) w

private theorem qghRepl_update_false (S U : Finset (Fin n)) (y : Fin n ⊕ A → Bool) (a : Fin n)
    (ha : a ∉ S) (haU : a ∉ U) :
    Function.update (qghRepl S U y) (Sum.inl a) false = qghRepl (insert a S) U y := by
  funext w
  rcases w with i | b
  · by_cases h : i = a
    · subst h; simp [qghRepl, haU]
    · simp [qghRepl, Function.update, h]
  · simp [qghRepl, Function.update]

private theorem qghRepl_update_true (S U : Finset (Fin n)) (y : Fin n ⊕ A → Bool) (a : Fin n)
    (ha : a ∉ S) :
    Function.update (qghRepl S U y) (Sum.inl a) true = qghRepl (insert a S) (insert a U) y := by
  funext w
  rcases w with i | b
  · by_cases h : i = a
    · subst h; simp [qghRepl]
    · simp [qghRepl, Function.update, h]
  · simp [qghRepl, Function.update]

private theorem qghRepl_self (S U : Finset (Fin n)) (y : Fin n ⊕ A → Bool) (a : Fin n) (ha : a ∉ S) :
    qghRepl S U y (Sum.inl a) = y (Sum.inl a) := by
  simp [qghRepl, ha]

private theorem qghRepl_empty (y : Fin n ⊕ A → Bool) : qghRepl ∅ ∅ y = y := by
  funext w; rcases w with i | b <;> simp [qghRepl]

private theorem qgh_run (l : List (Fin n)) (hl : l.Nodup) (ψ : Qstate (Fin n ⊕ A))
    (y : Fin n ⊕ A → Bool) :
    (Circuit.run (l.map (fun i => Gate.had (Sum.inl i)) : Circuit (Fin n ⊕ A)) ψ) y =
      ((Real.sqrt 2)⁻¹ : ℂ) ^ l.length *
        ∑ U ∈ l.toFinset.powerset,
          (-1 : ℂ) ^ (U.filter (fun i => y (Sum.inl i) = true)).card *
            ψ (qghRepl l.toFinset U y) := by
  induction l generalizing ψ with
  | nil => simp [Circuit.run, qghRepl_empty]
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have haS : a ∉ l.toFinset := by simpa using hal
    have hrun : Circuit.run ((a :: l).map (fun i => Gate.had (Sum.inl i)) : Circuit (Fin n ⊕ A)) ψ =
        Circuit.run (l.map (fun i => Gate.had (Sum.inl i)) : Circuit (Fin n ⊕ A))
          ((Gate.had (Sum.inl a)).apply ψ) := by
      simp [Circuit.run]
    rw [hrun, ih hl']
    rw [List.toFinset_cons, Finset.sum_powerset_insert haS, List.length_cons, pow_succ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro U hU
    have hUS : U ⊆ l.toFinset := Finset.mem_powerset.mp hU
    have haU : a ∉ U := fun h => haS (hUS h)
    simp only [Gate.apply]
    rw [qghRepl_update_false _ _ _ _ haS haU, qghRepl_update_true _ _ _ _ haS, qghRepl_self _ _ _ _ haS]
    rw [Finset.filter_insert]
    by_cases hy : y (Sum.inl a) = true
    · simp [hy, Finset.card_insert_of_notMem (show a ∉ U.filter _ from fun h => haU (Finset.mem_filter.mp h).1), pow_succ]
      ring
    · simp [hy]
      ring

private theorem qgh_sqrt (n : ℕ) : (((Real.sqrt 2)⁻¹ : ℂ)) ^ n = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) := by
  have h : Real.sqrt (2 ^ n) = (Real.sqrt 2) ^ n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [h]; push_cast; rw [inv_pow]

theorem hadLayer_apply (ψ : Qstate (Fin n ⊕ A)) (y : Fin n ⊕ A → Bool) :
    ((hadLayer n A).run ψ) y = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) *
      ∑ x : Fin n → Bool, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && inPart y i)).card *
        ψ (Sum.elim x (ancPart y)) := by
  unfold hadLayer
  rw [qgh_run _ (List.nodup_finRange n)]
  have hts : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hts, List.length_finRange, qgh_sqrt]
  congr 1
  refine Finset.sum_nbij' (fun U => fun i => decide (i ∈ U)) (fun x => Finset.univ.filter (fun i => x i = true))
    (by simp) (by simp) ?_ ?_ ?_
  · intro U _; ext i; simp
  · intro x _; funext i; simp
  · intro U _
    have h1 : (Finset.univ.filter (fun i => decide (i ∈ U) && inPart y i)) = U.filter (fun i => y (Sum.inl i) = true) := by
      ext i; simp [inPart]
    rw [h1]
    congr 2
    have h2 : qghRepl Finset.univ U y = Sum.elim (fun i => decide (i ∈ U)) (ancPart y) := by
      funext w
      rcases w with i | b <;> simp [qghRepl, ancPart]
    rw [h2]

private theorem qgh_inPart_elim (x : Fin n → Bool) (z : A → Bool) :
    inPart (Sum.elim x z : Fin n ⊕ A → Bool) = x := rfl

theorem run_hadLayer_embed (fl : A) (φ : InSpace n) :
    (hadLayer n A).run (embed fl φ) = embed fl (walsh φ) := by
  ext y
  rw [hadLayer_apply]
  by_cases hc : ∀ a, a ≠ fl → y (Sum.inr a) = false
  · have hterm : ∀ x : Fin n → Bool, (embed fl φ) (Sum.elim x (ancPart y)) =
        φ x * ((if y (Sum.inr fl) then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
      intro x
      unfold embed
      simp only [WithLp.ofLp_toLp, qgh_inPart_elim]
      rw [if_pos (by simpa [ancPart] using hc)]
      rfl
    have hr : (embed fl (walsh φ)) y = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) *
        (∑ x, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && inPart y i)).card * φ x) *
        ((if y (Sum.inr fl) then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
      unfold embed
      simp only [WithLp.ofLp_toLp]
      rw [if_pos hc]
      rfl
    rw [hr]
    simp only [hterm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _
    ring
  · have hr : (embed fl (walsh φ)) y = 0 := by
      unfold embed
      simp only [WithLp.ofLp_toLp]
      rw [if_neg hc]
    rw [hr]
    have : ∀ x : Fin n → Bool, (embed fl φ) (Sum.elim x (ancPart y)) = 0 := by
      intro x
      unfold embed
      simp only [WithLp.ofLp_toLp]
      rw [if_neg (by simpa [ancPart] using hc)]
    simp [this]

private theorem qgh_two (fl : A) :
    Circuit.run ([Gate.cl (CGate.not (Sum.inr fl)), Gate.had (Sum.inr fl)] : Circuit (Fin n ⊕ A))
      (ket (zeroStr _)) = embed fl (EuclideanSpace.single (zeroStr _) 1) := by
  ext y
  simp only [Circuit.run, List.foldl_cons, List.foldl_nil, Gate.apply, CGate.act, ket,
    PiLp.single_apply, embed, WithLp.ofLp_toLp]
  have hq : ∀ b : Bool, Function.update y (Sum.inr fl) b = zeroStr (Fin n ⊕ A) ↔
      ((∀ a, a ≠ fl → y (Sum.inr a) = false) ∧ inPart y = zeroStr (Fin n)) ∧ b = false := by
    intro b
    constructor
    · intro h
      have h1 := congrFun h (Sum.inr fl)
      simp [zeroStr] at h1
      refine ⟨⟨?_, ?_⟩, h1⟩
      · intro a ha
        have := congrFun h (Sum.inr a)
        simpa [zeroStr, Function.update, ha] using this
      · funext i
        have := congrFun h (Sum.inl i)
        simpa [zeroStr, Function.update, inPart] using this
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      funext w
      rcases w with i | a
      · have := congrFun h2 i
        simpa [zeroStr, Function.update, inPart] using this
      · by_cases ha : a = fl
        · subst ha; simp [zeroStr]
        · simpa [zeroStr, Function.update, ha] using h1 a ha
  simp only [Function.update_idem, Function.update_self, Bool.not_false, Bool.not_true]
  have hT : ¬ Function.update y (Sum.inr fl) true = zeroStr (Fin n ⊕ A) := by
    rw [hq]; simp
  rw [if_neg hT]
  by_cases hQ : (∀ a, a ≠ fl → y (Sum.inr a) = false) ∧ inPart y = zeroStr (Fin n)
  · rw [if_pos ((hq false).mpr ⟨hQ, rfl⟩), if_pos hQ.1, if_pos hQ.2]
    simp
  · have hF : ¬ Function.update y (Sum.inr fl) false = zeroStr (Fin n ⊕ A) := by
      rw [hq]; simp [hQ]
    rw [if_neg hF]
    by_cases h1 : ∀ a, a ≠ fl → y (Sum.inr a) = false
    · have h2 : ¬ inPart y = zeroStr (Fin n) := fun h => hQ ⟨h1, h⟩
      rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1]; simp

private theorem qgh_walsh_single (n : ℕ) : walsh (EuclideanSpace.single (zeroStr (Fin n)) (1 : ℂ)) = unif n := by
  ext y
  simp only [walsh, unif, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (zeroStr (Fin n))]
  · simp [zeroStr]
  · intro x _ hx; simp [PiLp.single_apply, hx]
  · simp

theorem run_prep (fl : A) :
    (prep (n := n) fl).run (ket (zeroStr _)) = embed fl (unif n) := by
  unfold prep
  rw [Circuit.run_append, qgh_two, run_hadLayer_embed, qgh_walsh_single]

theorem hadLayer_length : (hadLayer n A).length = n := by
  simp [hadLayer]

theorem prep_length (fl : A) : (prep (n := n) fl).length = n + 2 := by
  simp [prep, hadLayer_length]

end GwPaper.Qg

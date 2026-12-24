-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgCGate

/-!
# The zero-test circuit (package `QgZeroTest`)

Statements. For injective work wires `w : Fin (n+1) → A` avoiding the flag:
* `zeroTest w` computes `zeroPred` (`x = 0`) on output wire `w (Fin.last n)` (`Computes`);
* it has `2 n + 1` gates.

Source: standard multi-controlled NOT by a Toffoli chain (here without restoring the inputs: Bennett's
construction uncomputes everything).

Proof plan.
1. Length: `List.length_append`, `List.length_map`, `List.length_finRange`; `n + 1 + n = 2n + 1` (`omega`).
2. Flag: every gate mentions only `inl i` or `inr (w i)`, and `w i ≠ fl` (`List.mem_map`, `CGate.wires`).
3. Semantics: after the NOT layer the input wires hold `!x i` (`CCircuit.act_append`; NOT gates on distinct wires,
   induction over `List.finRange` or a general lemma "a list of NOTs on distinct wires flips exactly those wires").
   After `NOT (w 0)`, `w 0 = true`.  Invariant for the Toffoli chain (induction on `k ≤ n` over the first `k` Toffolis):
   `w k = decide (∀ i < k, x i = false)` and the wires `w (k+1), …, w n` are still `false` (use injectivity of `w`:
   the Toffoli writes `w (i+1)`, reads `w i` and `inl i`; `Function.update_apply`, `Function.Injective.ne`).
   At `k = n`: `w n = decide (∀ i, x i = false) = zeroPred x`.
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- Toffoli chain: gate `i` writes `v (i+1)` from `v i` and the control `c i`. -/
def qzChain {B : Type*} {m : ℕ} (c : Fin m → B) (v : Fin (m + 1) → B) : CCircuit B :=
  (List.finRange m).map (fun i => CGate.tof (v i.castSucc) (c i) (v i.succ))

/-- NOT gates on the controls. -/
def qzNots {B : Type*} {m : ℕ} (c : Fin m → B) : CCircuit B :=
  (List.finRange m).map (fun i => CGate.not (c i))

theorem qzNots_act {B : Type*} [DecidableEq B] : ∀ {m : ℕ} (c : Fin m → B), Function.Injective c →
    ∀ s : B → Bool, (∀ i, (qzNots c).act s (c i) = !s (c i)) ∧
      (∀ b, (∀ i, b ≠ c i) → (qzNots c).act s b = s b)
  | 0, c, _, s => by
    refine ⟨fun i => i.elim0, fun b _ => ?_⟩
    simp [qzNots, CCircuit.act]
  | m + 1, c, hc, s => by
    have hL : qzNots c = qzNots (fun i : Fin m => c i.castSucc) ++ [CGate.not (c (Fin.last m))] := by
      unfold qzNots
      rw [List.finRange_succ_last, List.map_append, List.map_map]
      rfl
    obtain ⟨ih1, ih2⟩ := qzNots_act (fun i : Fin m => c i.castSucc) (hc.comp (Fin.castSucc_injective _)) s
    have hact : (qzNots c).act s =
        (CGate.not (c (Fin.last m))).act ((qzNots (fun i : Fin m => c i.castSucc)).act s) := by
      rw [hL, CCircuit.act_append]; rfl
    have hne : ∀ i : Fin m, c (Fin.last m) ≠ c i.castSucc :=
      fun i h => (Fin.castSucc_lt_last i).ne (hc h).symm
    have hcl : (qzNots (fun i : Fin m => c i.castSucc)).act s (c (Fin.last m)) = s (c (Fin.last m)) :=
      ih2 _ hne
    refine ⟨fun i => ?_, fun b hb => ?_⟩
    · rw [hact]
      induction i using Fin.lastCases with
      | last => simp [CGate.act, hcl]
      | cast i' =>
        rw [CGate.act_of_ne_target _ _ _ (fun h => (Fin.castSucc_lt_last i').ne (hc h))]
        exact ih1 i'
    · rw [hact, CGate.act_of_ne_target _ _ _ (hb (Fin.last m))]
      exact ih2 b (fun i => hb i.castSucc)

theorem qzChain_act {B : Type*} [DecidableEq B] : ∀ {m : ℕ} (c : Fin m → B) (v : Fin (m + 1) → B),
    Function.Injective v → (∀ i j, c i ≠ v j) → ∀ s : B → Bool, s (v 0) = true →
    (∀ j : Fin (m + 1), j ≠ 0 → s (v j) = false) →
    (∀ j : Fin (m + 1), (qzChain c v).act s (v j) = decide (∀ i : Fin m, i.val < j.val → s (c i) = true)) ∧
    (∀ b, (∀ j, b ≠ v j) → (qzChain c v).act s b = s b)
  | 0, c, v, hv, hcv, s, h0, hz => by
    refine ⟨fun j => ?_, fun b _ => ?_⟩
    · fin_cases j
      simp [qzChain, CCircuit.act, h0]
    · simp [qzChain, CCircuit.act]
  | m + 1, c, v, hv, hcv, s, h0, hz => by
    have hL : qzChain c v = qzChain (fun i : Fin m => c i.castSucc) (fun j : Fin (m + 1) => v j.castSucc) ++
        [CGate.tof (v (Fin.last m).castSucc) (c (Fin.last m)) (v (Fin.last (m + 1)))] := by
      unfold qzChain
      rw [List.finRange_succ_last, List.map_append, List.map_map]
      rfl
    obtain ⟨ih1, ih2⟩ := qzChain_act (fun i : Fin m => c i.castSucc) (fun j : Fin (m + 1) => v j.castSucc)
      (hv.comp (Fin.castSucc_injective _)) (fun i j => hcv _ _) s
      (by simpa using h0) (fun j hj => hz _ (Fin.castSucc_ne_zero_iff.mpr hj))
    have hact : (qzChain c v).act s =
        (CGate.tof (v (Fin.last m).castSucc) (c (Fin.last m)) (v (Fin.last (m + 1)))).act
          ((qzChain (fun i : Fin m => c i.castSucc) (fun j : Fin (m + 1) => v j.castSucc)).act s) := by
      rw [hL, CCircuit.act_append]; rfl
    have hfr : ((qzChain (fun i : Fin m => c i.castSucc) (fun j : Fin (m + 1) => v j.castSucc)).act s)
        (v (Fin.last (m + 1))) = false := by
      rw [ih2 _ (fun j h => (Fin.castSucc_lt_last j).ne (hv h).symm)]
      exact hz _ (by simp [Fin.ext_iff])
    have hcl : ((qzChain (fun i : Fin m => c i.castSucc) (fun j : Fin (m + 1) => v j.castSucc)).act s)
        (c (Fin.last m)) = s (c (Fin.last m)) :=
      ih2 _ (fun j => hcv _ _)
    have hne1 : v (Fin.last (m + 1)) ≠ v (Fin.last m).castSucc :=
      fun h => (Fin.castSucc_lt_last (Fin.last m)).ne' (hv h)
    have hne2 : v (Fin.last (m + 1)) ≠ c (Fin.last m) := fun h => hcv (Fin.last m) (Fin.last (m + 1)) h.symm
    refine ⟨fun j => ?_, fun b hb => ?_⟩
    · rw [hact]
      induction j using Fin.lastCases with
      | last =>
        have hall : ∀ i : Fin (m + 1), i.val ≤ m := fun i => Nat.lt_succ_iff.mp i.isLt
        simp [CGate.act, hne1, hne2, hfr, hcl, ih1 (Fin.last m), hall, Fin.forall_fin_succ']
        done
      | cast j' =>
        rw [CGate.act_of_ne_target _ _ _ (fun h => (Fin.castSucc_lt_last j').ne (hv h))]
        rw [ih1 j', decide_eq_decide]
        have hl : ¬ (m < j'.val) := by have := j'.isLt; omega
        constructor
        · intro h i hi
          revert hi
          induction i using Fin.lastCases with
          | last => intro hi; exact (hl (by simpa using hi)).elim
          | cast i' => intro hi; exact h i' (by simpa using hi)
        · intro h i hi
          exact h i.castSucc (by simpa using hi)
        done
    · rw [hact, CGate.act_of_ne_target _ _ _ (hb (Fin.last (m + 1)))]
      exact ih2 b (fun j => hb j.castSucc)

theorem zeroTest_length (w : Fin (n + 1) → A) : (zeroTest (n := n) w).length = 2 * n + 1 := by
  simp [zeroTest]
  omega

theorem zeroTest_computes (w : Fin (n + 1) → A) (hw : Function.Injective w) (fl : A) (hfl : ∀ i, w i ≠ fl) :
    Computes (zeroTest (n := n) w) zeroPred (w (Fin.last n)) fl := by
  have hL : zeroTest (n := n) w = qzNots (fun i : Fin n => (Sum.inl i : Fin n ⊕ A)) ++
      [CGate.not (Sum.inr (w 0))] ++
      qzChain (fun i : Fin n => (Sum.inl i : Fin n ⊕ A)) (fun j : Fin (n + 1) => (Sum.inr (w j) : Fin n ⊕ A)) :=
    rfl
  have hcinj : Function.Injective (fun i : Fin n => (Sum.inl i : Fin n ⊕ A)) := Sum.inl_injective
  have hvinj : Function.Injective (fun j : Fin (n + 1) => (Sum.inr (w j) : Fin n ⊕ A)) :=
    Sum.inr_injective.comp hw
  have hcv : ∀ (i : Fin n) (j : Fin (n + 1)), (Sum.inl i : Fin n ⊕ A) ≠ Sum.inr (w j) :=
    fun i j => Sum.inl_ne_inr
  have hfl' : ∀ i, fl ≠ w i := fun i h => hfl i h.symm
  unfold Computes
  refine ⟨hfl _, ?_, fun x => ?_⟩
  · intro g hg
    rw [hL] at hg
    simp only [List.mem_append, List.mem_singleton, qzNots, qzChain, List.mem_map, List.mem_finRange,
      true_and] at hg
    rcases hg with (⟨i, rfl⟩ | rfl) | ⟨i, rfl⟩
    · simp [CGate.wires]
    · simp [CGate.wires, hfl']
    · simp [CGate.wires, hfl']
  · obtain ⟨hN1, hN2⟩ := qzNots_act (fun i : Fin n => (Sum.inl i : Fin n ⊕ A)) hcinj
      (Sum.elim x (fun _ => false))
    set s1 := (qzNots (fun i : Fin n => (Sum.inl i : Fin n ⊕ A))).act (Sum.elim x (fun _ => false)) with hs1
    have h1inl : ∀ i, s1 (Sum.inl i) = !x i := fun i => by
      rw [hN1 i]
      rfl
    have h1inr : ∀ j, s1 (Sum.inr (w j)) = false := fun j => by
      rw [hN2 (Sum.inr (w j)) (fun i => Sum.inr_ne_inl)]
      rfl
    set s2 := (CGate.not (Sum.inr (w 0))).act s1 with hs2
    have h2inl : ∀ i, s2 (Sum.inl i) = !x i := fun i => by
      rw [hs2, CGate.act_of_ne_target (CGate.not (Sum.inr (w 0))) s1 (Sum.inl i) Sum.inl_ne_inr, h1inl]
    have h2w0 : s2 (Sum.inr (w 0)) = true := by
      rw [hs2]; simp [CGate.act, h1inr]
    have h2wj : ∀ j : Fin (n + 1), j ≠ 0 → s2 (Sum.inr (w j)) = false := by
      intro j hj
      rw [hs2, CGate.act_of_ne_target (CGate.not (Sum.inr (w 0))) s1 (Sum.inr (w j))
        (fun h => hj (hw (Sum.inr_injective h)))]
      exact h1inr j
    have key : (zeroTest (n := n) w).act (Sum.elim x (fun _ => false)) =
        (qzChain (fun i : Fin n => (Sum.inl i : Fin n ⊕ A))
          (fun j : Fin (n + 1) => (Sum.inr (w j) : Fin n ⊕ A))).act s2 := by
      rw [hL, CCircuit.act_append, CCircuit.act_append]
      rfl
    obtain ⟨hc1, -⟩ := qzChain_act (fun i : Fin n => (Sum.inl i : Fin n ⊕ A))
      (fun j : Fin (n + 1) => (Sum.inr (w j) : Fin n ⊕ A)) hvinj hcv s2 h2w0 h2wj
    have hfin := hc1 (Fin.last n)
    rw [key]
    refine hfin.trans ?_
    unfold zeroPred
    rw [decide_eq_decide]
    constructor
    · intro h i
      have := h i (by simpa using i.isLt)
      rw [h2inl] at this
      simpa using this
    · intro h i _
      simp [h2inl, h i]

end GwPaper.Qg

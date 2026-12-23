-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabInterp
import GwExponent.Algebra.SpineChainSupp

/-!
# Rows are bounded by the formal degree (package `StabFdeg`)

Source: STABLE.md Thm 3.1 proof step (i) ("level-d nodes have degree |S_d| > j/3^d ≥ k_0"). This holds for the **formal** degree: every
parse tree of a gate has at most `fdeg` variable leaves, so all components and chain values of gate `k` on a row set with more than
`fdeg C k` rows vanish. (For the polynomial degree it is false: a zero polynomial can carry chain values on many rows.)

Statements: `stab_comp_fdeg` (polarised component), `stab_spv_fdeg` (chain values of the spine semantics), monotonicity
`stab_fdeg_opd_add`/`_mul` (operands of a gate have formal degree at most that of the gate).

Proof plan. Product interpretation `degI ×ˢ spI j` (values `ℕ × SpVal`, componentwise operations); `Interp.val_map` with `Prod.fst`
and `Prod.snd` identifies its values with `(fdeg, spI-value)`. `Interp.val_induction` with the predicate
`P (d, p) := ∀ I, d < I.card → p.1 I = 0 ∧ ∀ n0 ch, spv p I n0 ch = 0`: inputs (`polVar` vanishes off singletons), constants (`polConst`
vanishes off `∅`), sums (`max`), products (`rconv`/`spMul`: every split `I = I₁ ⊔ I₂` has `I₁.card > d_a` or `I₂.card > d_b` since
`d_a + d_b < I.card`; `spStop` either recurses (same set) or reads `spv` on `S = I₁`). Components: `spI_val_fst`, `polI_val_eq`.
Monotonicity: `val_eq_step` and `opd_pre_gate` (`max_le_iff`, `Nat.le_add_right`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product interpretation of formal degree and chain semantics (componentwise operations). -/
private noncomputable def degSp (j : ℕ) : Interp ι (ℕ × SpVal ι j) where
  add := fun a b => (max a.1 b.1, (spI j).add a.2 b.2)
  mul := fun a b => (a.1 + b.1, (spI j).mul a.2 b.2)
  var := fun i => (1, (spI j).var i)
  const := fun c => (0, (spI j).const c)
  zero := (0, (spI j).zero)

/-- The invariant of the induction: a value `(d, p)` has zero component and zero chain values on every row set `I` with
`d < |I|`. -/
private def FdegGood {j : ℕ} (v : ℕ × SpVal ι j) : Prop :=
  ∀ I : Finset (Fin j), v.1 < I.card →
    v.2.1 I = 0 ∧ ∀ (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))), v.2.2 I n0 (S :: rest) = 0

/-- A heavy-factor contribution `spStop` vanishes when the component and the chains of the factor vanish on `H`. -/
private theorem spStop_zero_of {j : ℕ} {p : SpVal ι j} {H : Finset (Fin j)} (hp : p.1 H = 0)
    (hc : ∀ (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))), p.2 H n0 (S :: rest) = 0)
    (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (w : Fin j → ι) :
    spStop p H n0 S rest w = 0 := by
  unfold spStop
  split_ifs with h1 h2
  · exact congrFun (hc n0 S rest) w
  · subst h2
    cases rest with
    | nil => exact congrFun hp w
    | cons R rest' => exact congrFun (hc H.card R rest') w
  · rfl

/-- The zero value satisfies the invariant. -/
private theorem fdeg_zero_good (j : ℕ) : FdegGood ((degSp (ι := ι) j).zero) := by
  intro I _
  refine ⟨funext fun w => rfl, fun n0 S rest => funext fun w => rfl⟩

/-- Inputs satisfy the invariant: `polVar` vanishes off singletons. -/
private theorem fdeg_var_good (j : ℕ) (i : ι) : FdegGood ((degSp (ι := ι) j).var i) := by
  intro I hI
  have h1 : 1 < I.card := hI
  have h2 : 2 ≤ I.card := by omega
  exact ⟨funext fun w => polVar_eq_zero i h2 w, fun n0 S rest => funext fun w => rfl⟩

/-- Constants satisfy the invariant: `polConst` vanishes on nonempty row sets. -/
private theorem fdeg_const_good (j : ℕ) (c : ℝ) : FdegGood ((degSp (ι := ι) j).const c) := by
  intro I hI
  have h0 : 0 < I.card := hI
  have hne : I.Nonempty := Finset.card_pos.mp h0
  exact ⟨funext fun w => polConst_eq_zero c hne w, fun n0 S rest => funext fun w => rfl⟩

/-- Sums satisfy the invariant: both summands vanish once `max a b < |I|`. -/
private theorem fdeg_add_good (j : ℕ) (a b : ℕ × SpVal ι j) (ha : FdegGood a) (hb : FdegGood b) :
    FdegGood ((degSp (ι := ι) j).add a b) := by
  intro I hI
  have h1 : a.1 < I.card := lt_of_le_of_lt (le_max_left _ _) hI
  have h2 : b.1 < I.card := lt_of_le_of_lt (le_max_right _ _) hI
  obtain ⟨ha1, ha2⟩ := ha I h1
  obtain ⟨hb1, hb2⟩ := hb I h2
  refine ⟨funext fun w => ?_, fun n0 S rest => funext fun w => ?_⟩
  · have e1 : a.2.1 I w = 0 := congrFun ha1 w
    have e2 : b.2.1 I w = 0 := congrFun hb1 w
    show a.2.1 I w + b.2.1 I w = 0
    rw [e1, e2, add_zero]
  · have e1 : a.2.2 I n0 (S :: rest) w = 0 := congrFun (ha2 n0 S rest) w
    have e2 : b.2.2 I n0 (S :: rest) w = 0 := congrFun (hb2 n0 S rest) w
    show a.2.2 I n0 (S :: rest) w + b.2.2 I n0 (S :: rest) w = 0
    rw [e1, e2, add_zero]

/-- Products satisfy the invariant: every split `I = I₁ ⊔ I₂` has `|I₁| > d_a` or `|I₂| > d_b`. -/
private theorem fdeg_mul_good (j : ℕ) (a b : ℕ × SpVal ι j) (ha : FdegGood a) (hb : FdegGood b) :
    FdegGood ((degSp (ι := ι) j).mul a b) := by
  intro I hI
  have hI' : a.1 + b.1 < I.card := hI
  have hcomp : ((degSp (ι := ι) j).mul a b).2.1 I = 0 := by
    funext w
    show (∑ I1 ∈ I.powerset, a.2.1 I1 w * b.2.1 (I \ I1) w) = 0
    apply Finset.sum_eq_zero
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rcases (show a.1 < I1.card ∨ b.1 < (I \ I1).card by omega) with h | h
    · have hz : a.2.1 I1 w = 0 := congrFun (ha I1 h).1 w
      rw [hz, zero_mul]
    · have hz : b.2.1 (I \ I1) w = 0 := congrFun (hb (I \ I1) h).1 w
      rw [hz, mul_zero]
  refine ⟨hcomp, fun n0 S rest => funext fun w => ?_⟩
  show (∑ I1 ∈ I.powerset, (if (I \ I1).card ≤ I1.card then spStop a.2 I1 n0 S rest w * b.2.1 (I \ I1) w
      else a.2.1 I1 w * spStop b.2 (I \ I1) n0 S rest w)) = 0
  apply Finset.sum_eq_zero
  intro I1 hI1
  have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  split_ifs with hc
  · by_cases h : a.1 < I1.card
    · rw [spStop_zero_of (ha I1 h).1 (ha I1 h).2 n0 S rest w, zero_mul]
    · have hz : b.2.1 (I \ I1) w = 0 := congrFun (hb (I \ I1) (by omega)).1 w
      rw [hz, mul_zero]
  · by_cases h : b.1 < (I \ I1).card
    · rw [spStop_zero_of (hb (I \ I1) h).1 (hb (I \ I1) h).2 n0 S rest w, mul_zero]
    · have hz : a.2.1 I1 w = 0 := congrFun (ha I1 (by omega)).1 w
      rw [hz, zero_mul]

/-- Every value of the product interpretation satisfies the invariant. -/
private theorem fdeg_val_good (j : ℕ) (gs : List (Gate ι)) (k : ℕ) :
    FdegGood ((degSp (ι := ι) j).val gs k) :=
  Interp.val_induction (degSp (ι := ι) j) (FdegGood (ι := ι) (j := j)) (fdeg_zero_good j) (fdeg_var_good j)
    (fdeg_const_good j) (fdeg_add_good j) (fdeg_mul_good j) gs k

/-- The degree component of the product interpretation is the formal degree. -/
private theorem degSp_val_fst (j : ℕ) (gs : List (Gate ι)) (k : ℕ) :
    degI.val gs k = ((degSp (ι := ι) j).val gs k).1 :=
  Interp.val_map (degSp (ι := ι) j) degI Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl gs k

/-- The chain component of the product interpretation is the chain semantics. -/
private theorem degSp_val_snd (j : ℕ) (gs : List (Gate ι)) (k : ℕ) :
    (spI j).val gs k = ((degSp (ι := ι) j).val gs k).2 :=
  Interp.val_map (degSp (ι := ι) j) (spI j) Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl gs k

/-- The degree of gate `k` in the product interpretation is `fdeg C k`. -/
private theorem degSp_val_fdeg (j : ℕ) (C : Circuit ι) (k : ℕ) :
    ((degSp (ι := ι) j).val C.gates k).1 = fdeg C k :=
  (degSp_val_fst j C.gates k).symm

theorem stab_comp_fdeg (C : Circuit ι) {j : ℕ} (k : ℕ) (I : Finset (Fin j)) (hI : fdeg C k < I.card) :
    polMap j (gpoly C k) I = 0 := by
  have hg : fdeg C k < I.card := hI
  have hgood := fdeg_val_good (ι := ι) j C.gates k I (by rw [degSp_val_fdeg]; exact hg)
  show polMap j (polyI.val C.gates k) I = 0
  rw [← polI_val_eq, ← spI_val_fst, degSp_val_snd]
  exact hgood.1

theorem stab_spv_fdeg (C : Circuit ι) {j : ℕ} (k : ℕ) (I : Finset (Fin j)) (hI : fdeg C k < I.card) (n0 : ℕ)
    (ch : List (Finset (Fin j))) : spv ((spI j).val C.gates k) I n0 ch = 0 := by
  rw [degSp_val_snd]
  have hgood := fdeg_val_good (ι := ι) j C.gates k I (by rw [degSp_val_fdeg]; exact hI)
  cases ch with
  | nil => exact hgood.1
  | cons S rest => exact hgood.2 n0 S rest

/-- Gate `t` with operand list `gs[t] = g` read off `gs[t]? = some g`. -/
private theorem getElem_of_getElem?_eq_some {gs : List (Gate ι)} {t : ℕ} {g : Gate ι} (h : gs[t]? = some g) :
    ∃ ht : t < gs.length, gs[t] = g :=
  List.getElem?_eq_some_iff.mp h

theorem stab_fdeg_opd_add (C : Circuit ι) {t k : ℕ} {a b : Opd ι} (h : C.gates[t]? = some (.add a b)) (hk : k < t)
    (hab : a = .gate k ∨ b = .gate k) : fdeg C k ≤ fdeg C t := by
  obtain ⟨ht, hg⟩ := getElem_of_getElem?_eq_some h
  have key : fdeg C t = max (degI.opd (degI.pre C.gates t) a) (degI.opd (degI.pre C.gates t) b) := by
    unfold fdeg
    rw [Interp.val_eq_step degI C.gates ht, hg]
    rfl
  rcases hab with rfl | rfl
  · rw [key, Interp.opd_pre_gate, if_pos hk]
    exact le_max_left _ _
  · rw [key, Interp.opd_pre_gate, if_pos hk]
    exact le_max_right _ _

theorem stab_fdeg_opd_mul (C : Circuit ι) {t k : ℕ} {a b : Opd ι} (h : C.gates[t]? = some (.mul a b)) (hk : k < t)
    (hab : a = .gate k ∨ b = .gate k) : fdeg C k ≤ fdeg C t := by
  obtain ⟨ht, hg⟩ := getElem_of_getElem?_eq_some h
  have key : fdeg C t = degI.opd (degI.pre C.gates t) a + degI.opd (degI.pre C.gates t) b := by
    unfold fdeg
    rw [Interp.val_eq_step degI C.gates ht, hg]
    rfl
  rcases hab with rfl | rfl
  · rw [key, Interp.opd_pre_gate, if_pos hk]
    exact Nat.le_add_right _ _
  · rw [key, Interp.opd_pre_gate, if_pos hk]
    exact Nat.le_add_left _ _

end GwExponent.Algebra

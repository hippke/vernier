-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT

/-!
# Products of two symmetric blocks: permuted overlaps are nonnegative (package `NuSymPos`, NORMN Lemma 6 core)

Source: NORMN.md Lemma 6 proof (case `m = 2`): with `A = S ∩ S'`, `B = S \ S'`, `C = S' \ S`, `D = (S ∪ S')ᶜ`, the
overlap `⟨u_S ⊗ w_{Sᶜ}, u_{S'} ⊗ w_{S'ᶜ}⟩ = ‖U W‖_F² ≥ 0` (`u`, `w` symmetric).
Here `S` = the first `k` rows of `Fin (k + l)`; every `S'` arises as `π`-image.

Statement `nu_sym_pos`: `u` on `Fin k`, `w` on `Fin l`, both invariant under all row permutations,
`T z = u (z ∘ castAdd) · w (z ∘ natAdd)`: for every `π : Perm (Fin (k + l))`, `0 ≤ ⟨T, T ∘ (· ∘ π)⟩`.
Numerics: `nu_numerics/out_test_nu.txt` (min normalised overlap `2e-5 ≥ 0`; for non-symmetric `u, w` negative
overlaps occur, so the symmetry hypothesis is needed).

Proof plan. Let `S = range castAdd`, `S' = π⁻¹(S)`-type set of rows read by `u` in `T ∘ π`; `a = |S ∩ S'|`,
`b = |S \ S'| = |S' \ S|` (`Finset.card_sdiff`, equal sizes). By symmetry of `u` and `w`, `u (z ∘ π ∘ castAdd)` depends
only on the multiset of letters of `z` on `S'`; choose orderings so that
`T z = u(z_A, z_B) w(z_C, z_D)` and `T (z ∘ π) = u(z_A, z_C) w(z_B, z_D)` with `B ≃ C` identified by a fixed bijection
(build `Equiv`s `Fin (k + l) ≃ Fin a ⊕ Fin b ⊕ Fin b ⊕ Fin c'` and reindex the sum over `z`: `Equiv.sum_comp`,
`Fintype.sum_sum_type`, `Fintype.sum_prod_type`). Then
`∑_{zA zB zC zD} u(zA,zB) w(zC,zD) u(zA,zC) w(zB,zD) = ∑_{zA, zD} (∑_x u(zA, x) w(x, zD))²`
(`Finset.sum_comm`, `Finset.mul_sum`, `sq`, `Finset.sum_mul_sum`), `≥ 0` (`Finset.sum_nonneg`, `sq_nonneg`).
Expected difficulty: high (the reindexing); route via `Fin.append`-splitting and `Equiv.Perm` acting on `Fin k`
(`hu` turns any reordering of `u`'s rows into the identity).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value of `Fin.append` at an index below `m`. -/
theorem nsp_app_lt {m n : ℕ} {β : Type*} (u : Fin m → β) (v : Fin n → β) (i : Fin (m + n)) (h : i.val < m) :
    Fin.append u v i = u ⟨i.val, h⟩ := by
  refine Fin.addCases (motive := fun i => ∀ h : i.val < m, Fin.append u v i = u ⟨i.val, h⟩)
    (fun i => ?_) (fun j => ?_) i h
  · intro h
    rw [Fin.append_left]
    rfl
  · intro h
    simp at h

/-- Value of `Fin.append` at an index at least `m`. -/
theorem nsp_app_ge {m n : ℕ} {β : Type*} (u : Fin m → β) (v : Fin n → β) (i : Fin (m + n)) (h : ¬ i.val < m) :
    Fin.append u v i = v ⟨i.val - m, by have := i.2; omega⟩ := by
  refine Fin.addCases (motive := fun i => ∀ h : ¬ i.val < m,
      Fin.append u v i = v ⟨i.val - m, by have := i.2; omega⟩) (fun i => ?_) (fun j => ?_) i h
  · intro h
    simp at h
  · intro h
    rw [Fin.append_right]
    congr 1
    simp

/-- Splitting a sum over `Fin (m + n) → ι` into the two blocks. -/
theorem nsp_sum_append_split {m n : ℕ} {β : Type*} [AddCommMonoid β] (f : (Fin (m + n) → ι) → β) :
    ∑ Y : Fin (m + n) → ι, f Y = ∑ P : Fin m → ι, ∑ Q : Fin n → ι, f (Fin.append P Q) :=
  (Equiv.sum_comp (Fin.appendEquiv m n) f).symm.trans (Fintype.sum_prod_type _)

/-- Canonical position of the `i`-th row of the first tuple in the `π`-shifted overlap. -/
def nspGC (a b d : ℕ) (i : Fin (a + b)) : Fin ((a + b) + (b + d)) :=
  if h : i.val < a then Fin.castAdd (b + d) i
  else Fin.natAdd (a + b) ⟨i.val - a, by have := i.2; omega⟩

/-- Canonical position of the `j`-th row of the second tuple in the `π`-shifted overlap. -/
def nspHC (a b d : ℕ) (j : Fin (b + d)) : Fin ((a + b) + (b + d)) :=
  if h : j.val < b then Fin.castAdd (b + d) ⟨a + j.val, by omega⟩
  else Fin.natAdd (a + b) j

/-- The integrand of the block sum, as a function of the full tuple `Y`. -/
def nspBlockF (a b d : ℕ) (U : (Fin (a + b) → ι) → ℝ) (W : (Fin (b + d) → ι) → ℝ)
    (Y : Fin ((a + b) + (b + d)) → ι) : ℝ :=
  (U (fun i => Y (Fin.castAdd (b + d) i)) * W (fun j => Y (Fin.natAdd (a + b) j))) *
    (U (fun i => Y (nspGC a b d i)) * W (fun j => Y (nspHC a b d j)))

/-- Four-block form of the integrand: `Y = (yA, yB, yC, yD)`. -/
theorem nsp_blockF_glue (a b d : ℕ) (U : (Fin (a + b) → ι) → ℝ) (W : (Fin (b + d) → ι) → ℝ)
    (yA : Fin a → ι) (yB : Fin b → ι) (yC : Fin b → ι) (yD : Fin d → ι) :
    nspBlockF a b d U W (Fin.append (Fin.append yA yB) (Fin.append yC yD)) =
      U (Fin.append yA yB) * W (Fin.append yC yD) * (U (Fin.append yA yC) * W (Fin.append yB yD)) := by
  unfold nspBlockF
  have h1 : (fun i => (Fin.append (Fin.append yA yB) (Fin.append yC yD)) (Fin.castAdd (b + d) i))
      = Fin.append yA yB := by
    funext i
    rw [Fin.append_left]
  have h2 : (fun j => (Fin.append (Fin.append yA yB) (Fin.append yC yD)) (Fin.natAdd (a + b) j))
      = Fin.append yC yD := by
    funext j
    rw [Fin.append_right]
  have h3 : (fun i => (Fin.append (Fin.append yA yB) (Fin.append yC yD)) (nspGC a b d i))
      = Fin.append yA yC := by
    funext i
    unfold nspGC
    split_ifs with h
    · rw [Fin.append_left, nsp_app_lt _ _ _ h, nsp_app_lt _ _ _ h]
    · rw [Fin.append_right, nsp_app_lt _ _ _ (show i.val - a < b by have := i.2; omega),
        nsp_app_ge _ _ _ h]
  have h4 : (fun j => (Fin.append (Fin.append yA yB) (Fin.append yC yD)) (nspHC a b d j))
      = Fin.append yB yD := by
    funext j
    unfold nspHC
    split_ifs with h
    · rw [Fin.append_left, nsp_app_ge _ _ _ (show ¬ (a + j.val < a) by omega), nsp_app_lt _ _ _ h]
      congr 1
      apply Fin.ext
      simp
    · rw [Fin.append_right, nsp_app_ge _ _ _ h, nsp_app_ge _ _ _ h]
  rw [h1, h2, h3, h4]

/-- Rearrangement: `∑_{yB} ∑_{yC} ∑_{yD} g yB yD * g yC yD = ∑_{yD} (∑_{yB} g yB yD)^2 ≥ 0`. -/
theorem nsp_sum_rearr_sq {X Z : Type*} [Fintype X] [Fintype Z] (g : X → Z → ℝ) :
    0 ≤ ∑ yB : X, ∑ yC : X, ∑ yD : Z, g yB yD * g yC yD := by
  have e : ∑ yB : X, ∑ yC : X, ∑ yD : Z, g yB yD * g yC yD
      = ∑ yD : Z, (∑ yB : X, g yB yD) * (∑ yC : X, g yC yD) := by
    simp only [Finset.sum_mul_sum]
    calc ∑ yB : X, ∑ yC : X, ∑ yD : Z, g yB yD * g yC yD
        = ∑ yB : X, ∑ yD : Z, ∑ yC : X, g yB yD * g yC yD :=
          Finset.sum_congr rfl fun yB _ => Finset.sum_comm
      _ = ∑ yD : Z, ∑ yB : X, ∑ yC : X, g yB yD * g yC yD := Finset.sum_comm
  rw [e]
  exact Finset.sum_nonneg fun yD _ => mul_self_nonneg _

theorem nsp_block_nonneg (a b d : ℕ) (U : (Fin (a + b) → ι) → ℝ) (W : (Fin (b + d) → ι) → ℝ) :
    0 ≤ ∑ Y : Fin ((a + b) + (b + d)) → ι, nspBlockF a b d U W Y := by
  have hsplit : ∑ Y : Fin ((a + b) + (b + d)) → ι, nspBlockF a b d U W Y
      = ∑ yA : Fin a → ι, ∑ yB : Fin b → ι, ∑ yC : Fin b → ι, ∑ yD : Fin d → ι,
        U (Fin.append yA yB) * W (Fin.append yC yD) * (U (Fin.append yA yC) * W (Fin.append yB yD)) := by
    rw [nsp_sum_append_split (m := a + b) (n := b + d) (nspBlockF a b d U W)]
    rw [nsp_sum_append_split (m := a) (n := b) (fun P => ∑ Q : Fin (b + d) → ι,
      nspBlockF a b d U W (Fin.append P Q))]
    refine Finset.sum_congr rfl fun yA _ => Finset.sum_congr rfl fun yB _ => ?_
    rw [nsp_sum_append_split (m := b) (n := d) (fun Q => nspBlockF a b d U W (Fin.append (Fin.append yA yB) Q))]
    refine Finset.sum_congr rfl fun yC _ => Finset.sum_congr rfl fun yD _ => ?_
    exact nsp_blockF_glue a b d U W yA yB yC yD
  rw [hsplit]
  refine Finset.sum_nonneg fun yA _ => ?_
  have hrw : ∑ yB : Fin b → ι, ∑ yC : Fin b → ι, ∑ yD : Fin d → ι,
      U (Fin.append yA yB) * W (Fin.append yC yD) * (U (Fin.append yA yC) * W (Fin.append yB yD))
      = ∑ yB : Fin b → ι, ∑ yC : Fin b → ι, ∑ yD : Fin d → ι,
        (fun yB yD => U (Fin.append yA yB) * W (Fin.append yB yD)) yB yD *
          (fun yB yD => U (Fin.append yA yB) * W (Fin.append yB yD)) yC yD := by
    refine Finset.sum_congr rfl fun yB _ => Finset.sum_congr rfl fun yC _ =>
      Finset.sum_congr rfl fun yD _ => by ring
  rw [hrw]
  exact nsp_sum_rearr_sq _


/-- Cardinality split of a finset by a predicate. -/
theorem nsp_card_split {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (univ.filter (fun x => p x ∧ q x)).card + (univ.filter (fun x => p x ∧ ¬ q x)).card
      = (univ.filter p).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter p) q]
  simp only [Finset.filter_filter]

/-- Permuting the argument does not change the cardinality of a predicate. -/
theorem nsp_card_comp_perm {α : Type*} [Fintype α] (σ : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (σ x))).card = (univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv σ _ _ (fun x => rfl)

/-- Two cells of equal sizes give a permutation matching the labels. -/
theorem nsp_exists_perm_labels {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (lam mu : α → β) (h : ∀ c : β, (univ.filter (fun x => lam x = c)).card
      = (univ.filter (fun x => mu x = c)).card) :
    ∃ τ : Equiv.Perm α, ∀ x, mu (τ x) = lam x := by
  let e : ∀ c : β, {a // lam a = c} ≃ {b // mu b = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)
  exact ⟨Equiv.ofFiberEquiv e, fun x => Equiv.ofFiberEquiv_map e x⟩

/-- Symmetry of `u` lets a tuple be read at any injection with the same range. -/
theorem nsp_sym_tuple {m N : ℕ} (u : (Fin m → ι) → ℝ)
    (hu : ∀ (σ : Equiv.Perm (Fin m)) x, u (x ∘ σ) = u x)
    (ξ g : Fin m → Fin N) (hξ : Function.Injective ξ) (h : ∀ i, ∃ j, g j = ξ i)
    (z : Fin N → ι) : u (fun i => z (ξ i)) = u (fun j => z (g j)) := by
  choose σf hσf using h
  have hinj : Function.Injective σf := fun i i' e => hξ (by rw [← hσf i, ← hσf i', e])
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hinj)
  have key := hu σ (fun j => z (g j))
  rw [← key]
  congr 1
  funext i
  simp only [Function.comp_apply, σ, Equiv.ofBijective_apply]
  rw [hσf i]

/-- The counting step: a label-preserving rearrangement of the positions. -/
theorem nsp_exists_tau {k l : ℕ} (π : Equiv.Perm (Fin (k + l))) :
    ∃ a b d : ℕ, k = a + b ∧ l = b + d ∧ ∃ τ : Equiv.Perm (Fin (k + l)),
      (∀ x : Fin (k + l), (τ x).val < k ↔ x.val < k) ∧
      (∀ x : Fin (k + l), ((τ x).val < a ∨ (k ≤ (τ x).val ∧ (τ x).val < k + b)) ↔
        (π.symm x).val < k) := by
  -- source cells: P1 = "x < k", P2 = "π⁻¹ x < k"
  obtain ⟨a, ha⟩ : ∃ a, a = (univ.filter (fun x : Fin (k + l) => x.val < k ∧ (π.symm x).val < k)).card :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ ¬ (π.symm x).val < k)).card :=
    ⟨_, rfl⟩
  have h1 : (univ.filter (fun x : Fin (k + l) => x.val < k)).card = k := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 : (univ.filter (fun x : Fin (k + l) => (π.symm x).val < k)).card = k := by
    rw [nsp_card_comp_perm (π.symm) (fun y : Fin (k + l) => y.val < k)]
    exact h1
  have e4 : (univ.filter (fun x : Fin (k + l) => x.val < k)).card
      + (univ.filter (fun x : Fin (k + l) => ¬ x.val < k)).card = k + l := by
    rw [Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + l)))), Finset.card_univ,
      Fintype.card_fin]
  have e1 : (univ.filter (fun x : Fin (k + l) => x.val < k ∧ (π.symm x).val < k)).card
      + (univ.filter (fun x : Fin (k + l) => x.val < k ∧ ¬ (π.symm x).val < k)).card = k :=
    (nsp_card_split (fun x : Fin (k + l) => x.val < k) (fun x => (π.symm x).val < k)).trans h1
  have e2 : (univ.filter (fun x : Fin (k + l) => (π.symm x).val < k ∧ x.val < k)).card
      + (univ.filter (fun x : Fin (k + l) => (π.symm x).val < k ∧ ¬ x.val < k)).card = k :=
    (nsp_card_split (fun x : Fin (k + l) => (π.symm x).val < k) (fun x => x.val < k)).trans h2
  have e3 : (univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ (π.symm x).val < k)).card
      + (univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ ¬ (π.symm x).val < k)).card
      = (univ.filter (fun x : Fin (k + l) => ¬ x.val < k)).card :=
    nsp_card_split (fun x : Fin (k + l) => ¬ x.val < k) (fun x => (π.symm x).val < k)
  have eTT : (univ.filter (fun x : Fin (k + l) => (π.symm x).val < k ∧ x.val < k)).card = a := by
    rw [ha]; congr 1; exact Finset.filter_congr fun x _ => and_comm
  have eFT : (univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ (π.symm x).val < k)).card + a = k := by
    have : (univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ (π.symm x).val < k)).card
        = (univ.filter (fun x : Fin (k + l) => (π.symm x).val < k ∧ ¬ x.val < k)).card := by
      congr 1; exact Finset.filter_congr fun x _ => and_comm
    omega
  have hb_le : k - a ≤ l := by omega
  -- target cells: Q1 = "y < k", Q2 = "y < a ∨ (k ≤ y < k + b)" with b = k - a
  have mTT : (univ.filter (fun y : Fin (k + l) => y.val < k ∧
      (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card = a := by
    have : (univ.filter (fun y : Fin (k + l) => y.val < k ∧
        (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))) = univ.filter (fun y : Fin (k + l) => y.val < a) :=
      Finset.filter_congr fun y _ => by omega
    rw [this, Fin.card_filter_val_lt]; omega
  have mTF : (univ.filter (fun y : Fin (k + l) => y.val < k ∧
      ¬ (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card + a = k := by
    have s := nsp_card_split (fun y : Fin (k + l) => y.val < k)
      (fun y => y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))
    rw [h1] at s
    have : (univ.filter (fun y : Fin (k + l) => y.val < k ∧
        (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card = a := mTT
    omega
  have mFT : (univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
      (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card = k - a := by
    have s := nsp_card_split (fun y : Fin (k + l) => y.val < k + (k - a)) (fun y => y.val < k)
    have hA : (univ.filter (fun y : Fin (k + l) => y.val < k + (k - a) ∧ y.val < k)).card = k := by
      have : (univ.filter (fun y : Fin (k + l) => y.val < k + (k - a) ∧ y.val < k))
          = univ.filter (fun y : Fin (k + l) => y.val < k) :=
        Finset.filter_congr fun y _ => by omega
      rw [this, h1]
    have hB : (univ.filter (fun y : Fin (k + l) => y.val < k + (k - a))).card = k + (k - a) := by
      rw [Fin.card_filter_val_lt]; omega
    have nspHC : (univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
        (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))) =
        univ.filter (fun y : Fin (k + l) => y.val < k + (k - a) ∧ ¬ y.val < k) :=
      Finset.filter_congr fun y _ => by omega
    rw [nspHC]
    omega
  have s2 : (univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
      (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card
      + (univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
      ¬ (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card
      = (univ.filter (fun y : Fin (k + l) => ¬ y.val < k)).card :=
    nsp_card_split (fun y : Fin (k + l) => ¬ y.val < k)
      (fun y => y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))
  have mFF : (univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
      ¬ (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))).card = d := by
    omega
  -- labels: lam x = (x < k, π⁻¹ x < k), mu y = (y < k, y ∈ [0,a) ∪ [k,k+b))
  let lam : Fin (k + l) → Bool × Bool := fun x => (decide (x.val < k), decide ((π.symm x).val < k))
  let mu : Fin (k + l) → Bool × Bool := fun y =>
    (decide (y.val < k), decide (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a))))
  have hfib : ∀ c : Bool × Bool, (univ.filter (fun x => lam x = c)).card
      = (univ.filter (fun y => mu y = c)).card := by
    rintro ⟨c1, c2⟩
    cases c1 <;> cases c2
    · have hl : univ.filter (fun x => lam x = (false, false)) =
          univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ ¬ (π.symm x).val < k) :=
        Finset.filter_congr fun x _ => by simp only [lam, Prod.mk.injEq, decide_eq_false_iff_not] 
      have hm : univ.filter (fun y => mu y = (false, false)) =
          univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
            ¬ (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))) :=
        Finset.filter_congr fun y _ => by simp only [mu, Prod.mk.injEq, decide_eq_false_iff_not] 
      rw [hl, hm]
      omega
    · have hl : univ.filter (fun x => lam x = (false, true)) =
          univ.filter (fun x : Fin (k + l) => ¬ x.val < k ∧ (π.symm x).val < k) :=
        Finset.filter_congr fun x _ => by
          simp only [lam, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] 
      have hm : univ.filter (fun y => mu y = (false, true)) =
          univ.filter (fun y : Fin (k + l) => ¬ y.val < k ∧
            (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))) :=
        Finset.filter_congr fun y _ => by
          simp only [mu, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] 
      rw [hl, hm]
      omega
    · have hl : univ.filter (fun x => lam x = (true, false)) =
          univ.filter (fun x : Fin (k + l) => x.val < k ∧ ¬ (π.symm x).val < k) :=
        Finset.filter_congr fun x _ => by
          simp only [lam, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] 
      have hm : univ.filter (fun y => mu y = (true, false)) =
          univ.filter (fun y : Fin (k + l) => y.val < k ∧
            ¬ (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))) :=
        Finset.filter_congr fun y _ => by
          simp only [mu, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] 
      rw [hl, hm]
      omega
    · have hl : univ.filter (fun x => lam x = (true, true)) =
          univ.filter (fun x : Fin (k + l) => x.val < k ∧ (π.symm x).val < k) :=
        Finset.filter_congr fun x _ => by
          simp only [lam, Prod.mk.injEq, decide_eq_true_eq] 
      have hm : univ.filter (fun y => mu y = (true, true)) =
          univ.filter (fun y : Fin (k + l) => y.val < k ∧
            (y.val < a ∨ (k ≤ y.val ∧ y.val < k + (k - a)))) :=
        Finset.filter_congr fun y _ => by
          simp only [mu, Prod.mk.injEq, decide_eq_true_eq] 
      rw [hl, hm]
      omega
  obtain ⟨τ, hτ⟩ := nsp_exists_perm_labels lam mu hfib
  refine ⟨a, k - a, d, by omega, by omega, τ, fun x => ?_, fun x => ?_⟩
  · exact decide_eq_decide.mp (congrArg Prod.fst (hτ x))
  · exact decide_eq_decide.mp (congrArg Prod.snd (hτ x))

/-- Every position of `gC`'s range is hit: the values below `a` and in `[a + b, a + 2b)`. -/
theorem nsp_gC_cover (a b d : ℕ) (v : Fin ((a + b) + (b + d)))
    (hv : v.val < a ∨ (a + b ≤ v.val ∧ v.val < a + b + b)) : ∃ j : Fin (a + b), nspGC a b d j = v := by
  have hv' := v.isLt
  rcases hv with hv | hv
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    unfold nspGC
    rw [dif_pos hv]
    exact Fin.ext rfl
  · refine ⟨⟨v.val - b, by omega⟩, ?_⟩
    unfold nspGC
    rw [dif_neg (by show ¬ (v.val - b < a); omega)]
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega

/-- Every position outside the range of `gC` is hit by `hC`. -/
theorem nsp_hC_cover (a b d : ℕ) (v : Fin ((a + b) + (b + d)))
    (hv : ¬ (v.val < a ∨ (a + b ≤ v.val ∧ v.val < a + b + b))) : ∃ j : Fin (b + d), nspHC a b d j = v := by
  have hv' := v.isLt
  by_cases hlt : v.val < a + b
  · refine ⟨⟨v.val - a, by omega⟩, ?_⟩
    unfold nspHC
    rw [dif_pos (show v.val - a < b by omega)]
    apply Fin.ext
    simp only [Fin.val_castAdd]
    omega
  · refine ⟨⟨v.val - (a + b), by omega⟩, ?_⟩
    unfold nspHC
    rw [dif_neg (show ¬ (v.val - (a + b) < b) by omega)]
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega

theorem nu_sym_pos {k l : ℕ} (u : (Fin k → ι) → ℝ) (w : (Fin l → ι) → ℝ)
    (hu : ∀ (σ : Equiv.Perm (Fin k)) x, u (x ∘ σ) = u x) (hw : ∀ (σ : Equiv.Perm (Fin l)) x, w (x ∘ σ) = w x)
    (π : Equiv.Perm (Fin (k + l))) :
    0 ≤ wInner (fun z : Fin (k + l) → ι => u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)))
      (fun z => u (fun i => (z ∘ π) (Fin.castAdd l i)) * w (fun i => (z ∘ π) (Fin.natAdd k i))) := by
  obtain ⟨a, b, d, rfl, rfl, τ, f1, f2⟩ := nsp_exists_tau π
  have hbij : Function.Bijective (fun Y : Fin ((a + b) + (b + d)) → ι => Y ∘ τ) := by
    constructor
    · intro Y Y' h
      funext x
      have := congrFun h (τ.symm x)
      simpa using this
    · intro z
      exact ⟨z ∘ τ.symm, by funext x; simp⟩
  -- the row-reading tuples of `Y ∘ τ` on the first and second factor
  have A1 : ∀ Y : Fin ((a + b) + (b + d)) → ι,
      u (fun i => Y (τ (Fin.castAdd (b + d) i))) = u (fun i => Y (Fin.castAdd (b + d) i)) := by
    intro Y
    refine nsp_sym_tuple u hu (fun i => τ (Fin.castAdd (b + d) i)) (Fin.castAdd (b + d))
      (τ.injective.comp (Fin.castAdd_injective _ _)) ?_ Y
    intro i
    have hi : (Fin.castAdd (b + d) i).val < a + b := i.2
    exact ⟨⟨(τ (Fin.castAdd (b + d) i)).val, (f1 _).mpr hi⟩, Fin.ext rfl⟩
  have A2 : ∀ Y : Fin ((a + b) + (b + d)) → ι,
      w (fun j => Y (τ (Fin.natAdd (a + b) j))) = w (fun j => Y (Fin.natAdd (a + b) j)) := by
    intro Y
    refine nsp_sym_tuple w hw (fun j => τ (Fin.natAdd (a + b) j)) (Fin.natAdd (a + b))
      (τ.injective.comp (fun j j' h => by
        apply Fin.ext
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd] at this
        omega)) ?_ Y
    intro j
    have hj : ¬ (Fin.natAdd (a + b) j).val < a + b := by
      show ¬ (a + b + j.val < a + b)
      omega
    have hτ := (f1 (Fin.natAdd (a + b) j)).not.mpr hj
    have hv := (τ (Fin.natAdd (a + b) j)).isLt
    refine ⟨⟨(τ (Fin.natAdd (a + b) j)).val - (a + b), by omega⟩, ?_⟩
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  have A3 : ∀ Y : Fin ((a + b) + (b + d)) → ι,
      u (fun i => Y (τ (π (Fin.castAdd (b + d) i)))) = u (fun i => Y (nspGC a b d i)) := by
    intro Y
    refine nsp_sym_tuple u hu (fun i => τ (π (Fin.castAdd (b + d) i))) (nspGC a b d)
      (τ.injective.comp (π.injective.comp (Fin.castAdd_injective _ _))) ?_ Y
    intro i
    have hx : (π.symm (π (Fin.castAdd (b + d) i))).val < a + b := by
      rw [Equiv.symm_apply_apply]
      exact i.2
    exact nsp_gC_cover a b d _ ((f2 _).mpr hx)
  have A4 : ∀ Y : Fin ((a + b) + (b + d)) → ι,
      w (fun j => Y (τ (π (Fin.natAdd (a + b) j)))) = w (fun j => Y (nspHC a b d j)) := by
    intro Y
    refine nsp_sym_tuple w hw (fun j => τ (π (Fin.natAdd (a + b) j))) (nspHC a b d)
      (τ.injective.comp (π.injective.comp (Fin.natAdd_injective _ _))) ?_ Y
    intro j
    have hx : ¬ (π.symm (π (Fin.natAdd (a + b) j))).val < a + b := by
      rw [Equiv.symm_apply_apply]
      show ¬ (a + b + j.val < a + b)
      omega
    exact nsp_hC_cover a b d _ (fun hL => hx ((f2 _).mp hL))
  have hterm : ∀ Y : Fin ((a + b) + (b + d)) → ι, nspBlockF a b d u w Y =
      (u (fun i => Y (τ (Fin.castAdd (b + d) i))) * w (fun j => Y (τ (Fin.natAdd (a + b) j)))) *
        (u (fun i => Y (τ (π (Fin.castAdd (b + d) i)))) * w (fun j => Y (τ (π (Fin.natAdd (a + b) j))))) := by
    intro Y
    unfold nspBlockF
    rw [A1 Y, A2 Y, A3 Y, A4 Y]
  have hb := nsp_block_nonneg a b d u w
  refine le_of_le_of_eq hb ?_
  unfold wInner
  exact Fintype.sum_bijective (fun Y => Y ∘ τ) hbij _ _ (fun Y => hterm Y)

end GwExponent.Algebra

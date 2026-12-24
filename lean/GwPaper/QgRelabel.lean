-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgCompile

/-!
# The compiled program as a Grover predicate circuit (package `QgRelabel`)

Statements. For a nonempty well-formed program `P` on `n` input bits and `p ≥ 1`:
* `predCircuit p n κ P` computes `progPred p n κ P` on output wire `predOut p n P` with flag `none` (`Computes`);
* it has at most `16 p² |P|` gates;
* the zero-test wires `ztWires p n P` are injective and avoid the flag.

Source: design target (2): "if the classical predicate ... is computed by a classical reversible circuit of G gates";
here `G ≤ 16 p² |P|` for an explicit program.

Proof plan.
1. General relabelling lemma: if `e : ℕ → β` is injective on `S` and every wire of `C` lies in `S`, then for every
   `z : β → Bool`: `(C.map (CGate.map e)).act z ∘ e = C.act (z ∘ e)` on `S`, and wires of `β` outside `e '' S` are
   unchanged (induction on `C`; one gate: `CGate.act`, `CGate.map`, `Function.update_apply`, injectivity for the
   `if a = b` conditions).
2. `e = wireMap n (KA p n P)`, `S = {w | w < n + |P| Q p}` (`compile_wires_lt`): `wireMap` is injective on `S`
   (`dif_pos`, `Sum.inl.injEq`, `Option.some.injEq`, `Fin.ext_iff`, `omega`) and never hits `inr none` on `S`
   (so the flag is never mentioned: `CGate.wires` of a mapped gate, `List.mem_map`).
3. `z = Sum.elim x (fun _ => false)`: `z ∘ wireMap` is `x` on `w < n` and `false` above, i.e. the input of
   `compile_spec`/`compile_outBit`; the output wire `predOut` is `wireMap (regBase p n (|P|-1))`
   (`regBase`, `wireMap`, `dif_neg`, `Nat.add_sub_cancel_left`).  `progPred` is `outBit` of the same input.
4. `o ≠ fl`: `some _ ≠ none`.  Length: `List.length_map`, `compile_length_le`.  `ztWires`: `Fin.ext_iff`, `omega`.
-/

namespace GwPaper.Qg

variable {K : Type*}

/-- Relation between a state `z` on relabelled wires and `y` on the original wires, on the set `S`. -/
private def qgrRel {β : Type*} (e : ℕ → β) (S : ℕ → Prop) (z : β → Bool) (y : ℕ → Bool) : Prop :=
  ∀ w, S w → z (e w) = y w

private theorem qgr_gate {β : Type*} [DecidableEq β] (e : ℕ → β) (S : ℕ → Prop)
    (hinj : ∀ a b, S a → S b → e a = e b → a = b) (g : CGate ℕ) (hg : ∀ w ∈ g.wires, S w)
    (z : β → Bool) (y : ℕ → Bool) (h : qgrRel e S z y) :
    qgrRel e S ((g.map e).act z) (g.act y) := by
  intro w hw
  have key : ∀ a, S a → (e w = e a ↔ w = a) := fun a ha =>
    ⟨fun h' => hinj _ _ hw ha h', fun h' => by rw [h']⟩
  cases g with
  | not a =>
    have ha : S a := hg a (by simp [CGate.wires])
    simp only [CGate.map, CGate.act]
    by_cases hwa : w = a
    · subst hwa; simp [h w hw]
    · rw [Function.update_of_ne ((key a ha).not.mpr hwa), Function.update_of_ne hwa]; exact h w hw
  | cnot a b =>
    have ha : S a := hg a (by simp [CGate.wires])
    have hb : S b := hg b (by simp [CGate.wires])
    simp only [CGate.map, CGate.act]
    by_cases hab : a = b
    · subst hab; simp [h w hw]
    · have hab' : ¬ e a = e b := fun h' => hab (hinj _ _ ha hb h')
      rw [if_neg hab', if_neg hab]
      by_cases hwb : w = b
      · subst hwb; simp [h w hw, h a ha]
      · rw [Function.update_of_ne ((key b hb).not.mpr hwb), Function.update_of_ne hwb]; exact h w hw
  | tof a b c =>
    have ha : S a := hg a (by simp [CGate.wires])
    have hb : S b := hg b (by simp [CGate.wires])
    have hc : S c := hg c (by simp [CGate.wires])
    simp only [CGate.map, CGate.act]
    have hiff : (e c = e a ∨ e c = e b) ↔ (c = a ∨ c = b) := by
      constructor
      · rintro (h' | h')
        · exact Or.inl (hinj _ _ hc ha h')
        · exact Or.inr (hinj _ _ hc hb h')
      · rintro (h' | h') <;> simp [h']
    by_cases hcab : c = a ∨ c = b
    · rw [if_pos (hiff.mpr hcab), if_pos hcab]; exact h w hw
    · rw [if_neg (fun h' => hcab (hiff.mp h')), if_neg hcab]
      by_cases hwc : w = c
      · subst hwc; simp [h w hw, h a ha, h b hb]
      · rw [Function.update_of_ne ((key c hc).not.mpr hwc), Function.update_of_ne hwc]; exact h w hw

private theorem qgr_circ {β : Type*} [DecidableEq β] (e : ℕ → β) (S : ℕ → Prop)
    (hinj : ∀ a b, S a → S b → e a = e b → a = b) (C : CCircuit ℕ) (hC : ∀ g ∈ C, ∀ w ∈ g.wires, S w)
    (z : β → Bool) (y : ℕ → Bool) (h : qgrRel e S z y) :
    qgrRel e S (CCircuit.act (C.map (CGate.map e)) z) (CCircuit.act C y) := by
  induction C generalizing z y with
  | nil => exact h
  | cons g C ih =>
    simp only [List.map_cons, CCircuit.act, List.foldl_cons] at ih ⊢
    exact ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'))
      _ _ (qgr_gate e S hinj g (hC g List.mem_cons_self) z y h)

private theorem qgr_wireMap_inj (n Ka a b : ℕ) (ha : a < n + Ka) (hb : b < n + Ka)
    (h : wireMap n Ka a = wireMap n Ka b) : a = b := by
  unfold wireMap at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> simp [Fin.ext_iff] at h <;> omega

private theorem qgr_wireMap_ne (n Ka a : ℕ) (ha : a < n + Ka) : wireMap n Ka a ≠ Sum.inr none := by
  unfold wireMap
  by_cases h1 : a < n
  · simp [h1]
  · rw [dif_neg h1, dif_pos (by omega)]; simp

theorem predCircuit_computes (p n : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) (hP : WF n P)
    (hne : P ≠ []) :
    Computes (predCircuit p n κ P) (progPred p n κ P) (predOut p n P) none := by
  have hlen : 0 < P.length := List.length_pos_iff.mpr hne
  have hK : P.length * Q p < KA p n P := by unfold KA; omega
  have hwl := compile_wires_lt p n κ P hP
  have hS : ∀ g ∈ compile p n κ P, ∀ w ∈ g.wires, w < n + KA p n P :=
    fun g hg w hw => by have := hwl g hg w hw; omega
  refine ⟨by simp [predOut], ?_, ?_⟩
  · intro g hg hmem
    unfold predCircuit at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have : ∃ w ∈ g0.wires, wireMap n (KA p n P) w = Sum.inr none := by
      cases g0 with
      | not a => exact ⟨a, by simp [CGate.wires], by simpa [CGate.map, CGate.wires, eq_comm] using hmem⟩
      | cnot a b =>
        simp only [CGate.map, CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h
        · exact ⟨a, by simp [CGate.wires], h.symm⟩
        · exact ⟨b, by simp [CGate.wires], h.symm⟩
      | tof a b c =>
        simp only [CGate.map, CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact ⟨a, by simp [CGate.wires], h.symm⟩
        · exact ⟨b, by simp [CGate.wires], h.symm⟩
        · exact ⟨c, by simp [CGate.wires], h.symm⟩
    obtain ⟨w, hw, hw2⟩ := this
    exact qgr_wireMap_ne n _ w (hS g0 hg0 w hw) hw2
  · intro x
    set y : ℕ → Bool := fun w => if h : w < n then x ⟨w, h⟩ else false with hy
    have hrel : qgrRel (wireMap n (KA p n P)) (fun w => w < n + KA p n P)
        (Sum.elim x (fun _ => false)) y := by
      intro w hw
      unfold wireMap
      by_cases h1 : w < n
      · simp [h1, hy]
      · rw [dif_neg h1, dif_pos (by omega)]; simp [hy, h1]
    have hres := qgr_circ _ _ (fun a b ha hb h => qgr_wireMap_inj n _ a b ha hb h) (compile p n κ P) hS _ y hrel
    have hw : regBase p n (P.length - 1) < n + KA p n P := by
      unfold regBase
      have : (P.length - 1) * Q p ≤ P.length * Q p := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have h1 := hres _ hw
    have h2 := compile_outBit p n hp κ P hP hne y (fun w hw => by simp [hy]; intro h; omega)
    have h3 : wireMap n (KA p n P) (regBase p n (P.length - 1)) = Sum.inr (predOut p n P) := by
      unfold wireMap regBase predOut
      rw [dif_neg (by omega), dif_pos (by have := hw; unfold regBase at this; omega)]
      simp
    rw [predCircuit, ← h3, h1, h2]
    rfl

theorem predCircuit_length_le (p n : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) :
    (predCircuit p n κ P).length ≤ 16 * p ^ 2 * P.length := by
  unfold predCircuit
  rw [List.length_map]
  exact compile_length_le p n hp κ P

theorem ztWires_injective (p n : ℕ) (P : List (Instr K)) : Function.Injective (ztWires p n P) := by
  intro i j h
  unfold ztWires at h
  simp only [Option.some.injEq, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem ztWires_ne_none (p n : ℕ) (P : List (Instr K)) (i : Fin (n + 1)) : ztWires p n P i ≠ none := by
  simp [ztWires]

end GwPaper.Qg

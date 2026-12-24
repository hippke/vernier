-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgCGate

/-!
# Bennett's compute-copy-uncompute construction (package `QgBennett`)

Statements. Let `C` compute `f` on output wire `o` with flag `fl` (`Computes C f o fl`), and let
`clean fl b` be the ancilla string that is `0` everywhere except `b` on the flag.  Then
* `(bennett C o fl).act (Sum.elim x (clean fl b)) = Sum.elim x (clean fl (b xor f x))`;
* `bennett C o fl` is a palindrome: its reverse is itself; it has `2 · C.length + 1` gates;
* it maps "clean" strings (all non-flag ancillas `0`) to clean strings and non-clean strings to non-clean strings.

Source: Bennett (1973); the quantum-search notes, sect. 2 ("Keep discarded bits or compute-copy-uncompute"); design target (2):
"the quantum oracle costs O(G) gates (Bennett uncompute)" — here exactly `2G + 1`.

Proof plan.
1. `Sum.elim x (clean fl b) = Function.update (Sum.elim x 0) (inr fl) b` (`funext`, cases on the wire).
2. `C.act` commutes with updating `inr fl` (`CCircuit.act_update_of_not_mem`, hypothesis 2 of `Computes`).
3. After `C`: wire `inr o` holds `f x` (hypothesis 3; `o ≠ fl` so the update does not interfere,
   `Function.update_of_ne`).  The CNOT toggles `inr fl` by `f x` (`CGate.act`, `o ≠ fl`, `Sum.inr_injective`).
   So the state after `C ++ [cnot]` is `Function.update (C.act (Sum.elim x 0)) (inr fl) (b xor f x)`.
4. `C.reverse` commutes with the update again (wires of `C.reverse` = wires of `C`, `List.mem_reverse`) and undoes `C`
   (`CCircuit.act_reverse_act`), giving `Function.update (Sum.elim x 0) (inr fl) (b xor f x)`; conclude with 1.
5. Palindrome: `List.reverse_append`, `List.reverse_reverse`, `List.reverse_singleton`.  Length: `List.length_append`,
   `List.length_reverse`.
6. `Clean y := ∀ a ≠ fl, y (inr a) = false`.  If `y` is clean, `y = Sum.elim (inPart y) (clean fl (y (inr fl)))`, so by
   the main statement its image is clean.  If the image of `y` is clean, apply the main statement to the image and use
   that `bennett` is an involution (palindrome + `CCircuit.act_reverse_act`) to get `y` back: `y` is clean.
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

theorem clean_eq_update (x : Fin n → Bool) (fl : A) (b : Bool) :
    Sum.elim x (clean fl b) = Function.update (Sum.elim x (fun _ => false)) (Sum.inr fl) b := by
  funext w
  cases w with
  | inl i => simp [Function.update_apply]
  | inr a =>
    by_cases h : a = fl
    · subst h; simp [clean]
    · simp [clean, Function.update_apply, h]

theorem bennett_act {C : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {o fl : A}
    (hC : Computes C f o fl) (x : Fin n → Bool) (b : Bool) :
    (bennett C o fl).act (Sum.elim x (clean fl b)) = Sum.elim x (clean fl (xor b (f x))) := by
  obtain ⟨hne, hfl, hout⟩ := hC
  have hon : (Sum.inr o : Fin n ⊕ A) ≠ Sum.inr fl := fun h => hne (Sum.inr_injective h)
  have hR : ∀ c : Bool, CCircuit.act C.reverse (Function.update (C.act (Sum.elim x (fun _ => false))) (Sum.inr fl) c)
      = Function.update (CCircuit.act C.reverse (C.act (Sum.elim x (fun _ => false)))) (Sum.inr fl) c :=
    fun c => CCircuit.act_update_of_not_mem _ _ _ _ (fun g hg h => hfl g (List.mem_reverse.mp hg) h)
  have hC1 : C.act (Function.update (Sum.elim x (fun _ => false)) (Sum.inr fl) b)
      = Function.update (C.act (Sum.elim x (fun _ => false))) (Sum.inr fl) b :=
    CCircuit.act_update_of_not_mem _ _ _ _ hfl
  have hsingle : ∀ (g : CGate (Fin n ⊕ A)) (y : Fin n ⊕ A → Bool), CCircuit.act [g] y = g.act y :=
    fun g y => rfl
  have hcnot : ∀ y : Fin n ⊕ A → Bool, (CGate.cnot (Sum.inr o) (Sum.inr fl)).act y
      = Function.update y (Sum.inr fl) (xor (y (Sum.inr fl)) (y (Sum.inr o))) := by
    intro y; simp [CGate.act, hon]
  have hout' : C.act (Sum.elim x (fun _ => false)) (Sum.inr o) = f x := hout x
  rw [clean_eq_update x fl b, bennett, CCircuit.act_append, CCircuit.act_append, hsingle, hC1, hcnot,
    clean_eq_update x fl (xor b (f x))]
  simp only [Function.update_self, Function.update_idem, Function.update_apply, hon, if_false, hout']
  rw [hR, CCircuit.act_reverse_act]

theorem bennett_reverse (C : CCircuit (Fin n ⊕ A)) (o fl : A) :
    (bennett C o fl).reverse = bennett C o fl := by
  simp [bennett, List.reverse_append]

theorem bennett_length (C : CCircuit (Fin n ⊕ A)) (o fl : A) :
    (bennett C o fl).length = 2 * C.length + 1 := by
  simp only [bennett, List.length_append, List.length_reverse, List.length_singleton]
  omega

theorem bennett_clean_iff {C : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {o fl : A}
    (hC : Computes C f o fl) (y : Fin n ⊕ A → Bool) :
    (∀ a, a ≠ fl → (bennett C o fl).act y (Sum.inr a) = false) ↔ (∀ a, a ≠ fl → y (Sum.inr a) = false) := by
  have key : ∀ z : Fin n ⊕ A → Bool, (∀ a, a ≠ fl → z (Sum.inr a) = false) →
      ∀ a, a ≠ fl → (bennett C o fl).act z (Sum.inr a) = false := by
    intro z hz a ha
    have hzeq : z = Sum.elim (inPart z) (clean fl (z (Sum.inr fl))) := by
      funext w
      cases w with
      | inl i => simp [inPart]
      | inr c =>
        by_cases h : c = fl
        · subst h; simp [clean]
        · simp [clean, Function.update_apply, h, hz c h]
    have h2 := bennett_act hC (inPart z) (z (Sum.inr fl))
    rw [← hzeq] at h2
    rw [h2]
    simp [clean, Function.update_apply, ha]
  constructor
  · intro h a ha
    have hinv : (bennett C o fl).act ((bennett C o fl).act y) = y := by
      have h0 := CCircuit.act_reverse_act (bennett C o fl) y
      rwa [bennett_reverse] at h0
    rw [← hinv]
    exact key _ h a ha
  · exact key y

end GwPaper.Qg

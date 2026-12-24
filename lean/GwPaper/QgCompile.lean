-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgGadgetSpec

/-!
# Correctness and size of the compiled program (package `QgCompile`)

Statements. For a well-formed program `P` (`WF nIn P`), `p ≥ 1`, and an input state `x` that is zero on all wires
`≥ nIn`, the compiled circuit `compile p nIn κ P`
* leaves the input wires unchanged;
* leaves every wire `≥ nIn + |P| Q p` zero;
* leaves in register `k` (wires `regBase p nIn k + [0, p)`) the value of instruction `k` under `bvInterp p x κ`;
* has at most `16 p² |P|` gates; every wire it mentions is `< nIn + |P| Q p`.
Consequently bit 0 of the last register is `outBit p x κ P`.

Source: the quantum-search notes, sect. 2 ("Once the deterministic Boolean function is fixed, its reversible circuit ... is exact in the
logical gate model").

Proof plan.
1. `compile p nIn κ (P ++ [ins]) = compile p nIn κ P ++ gadget … (regBase p nIn |P|) …`
   (`List.range_succ`, `List.flatMap_append`, `List.getElem?_append_left/right`, and the `flatMap` terms for `k < |P|`
   agree by `List.getElem?_append_left`).  Use `List.reverseRecOn` / `List.induction` from the right on `P`
   (`WF` of `P ++ [ins]` gives `WF` of `P` and `ins.ok nIn |P|`).
2. Invariant after `compile P` (with `y`): inputs unchanged, wires `≥ nIn + |P|Q` zero (frames of the gadgets:
   each touches only its own block, `gadget_spec`), registers `k < |P|` correct.  Induction step: apply `gadget_spec`
   with `vs = evalProg (bvInterp p y κ) P`; its block is zero by the invariant; the step value equals the value under
   `bvInterp p x κ` because `bvInterp` reads the inputs only through `inp` fields `< nIn` (unchanged wires) and through
   `vs` (`Interp.step` congruence; `inWord` depends on wires `< nIn` only — `s + w ≤ nIn`).
   Then `evalProg_snoc`, `List.getD_append`, `evalProg_length`; earlier registers unchanged by the frame.
3. Size: `List.length_flatMap`, `gadget_length_le`, `List.sum_le_card_nsmul`.
4. Wire bound: each gadget's wires lie in `[0, nIn)` (inputs, `s + w ≤ nIn`), in earlier blocks, or in its own block
   (`< regBase p nIn (k+1)`): case analysis on the instruction as in `gadget_spec` (`List.mem_flatMap`, `List.mem_map`,
   `List.mem_range`, `omega`/`nlinarith`).
5. `outBit`: register `|P| - 1`, bit `0` (`getLsbD_readReg` with `0 < p`), `List.getLastD_eq_getElem?`-type lemma and
   `evalProg_length`.
-/

namespace GwPaper.Qg

variable {K : Type*}

private lemma qgc_Q_ge (p : ℕ) : 4 * p + 4 ≤ Q p := by
  unfold Q; nlinarith

private lemma qgc_regBase_succ (p nIn k : ℕ) : regBase p nIn (k + 1) = regBase p nIn k + Q p := by
  unfold regBase; ring

private lemma qgc_regBase_le (p nIn a k : ℕ) (h : a < k) : regBase p nIn a + Q p ≤ regBase p nIn k := by
  unfold regBase
  have : (a + 1) * Q p ≤ k * Q p := Nat.mul_le_mul_right _ h
  nlinarith

private lemma qgc_compile_nil (p nIn : ℕ) (κ : K → ℤ) : compile p nIn κ ([] : List (Instr K)) = [] := by
  simp [compile]

private lemma qgc_compile_snoc (p nIn : ℕ) (κ : K → ℤ) (P : List (Instr K)) (ins : Instr K) :
    compile p nIn κ (P ++ [ins]) =
      compile p nIn κ P ++ gadget p κ (regBase p nIn P.length) (regBase p nIn) ins := by
  unfold compile
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
  congr 1
  · apply List.flatMap_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [List.getElem?_append_left hk]
  · simp

private lemma qgc_WF_snoc {nIn : ℕ} {P : List (Instr K)} {ins : Instr K} (h : WF nIn (P ++ [ins])) :
    WF nIn P ∧ ins.ok nIn P.length := by
  constructor
  · intro k hk
    have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · have := h P.length (by simp)
    simpa using this

private lemma qgc_step_congr (p nIn k : ℕ) (κ : K → ℤ) (x y : ℕ → Bool) (vs : List (BitVec p)) (ins : Instr K)
    (hok : ins.ok nIn k) (hxy : ∀ w, w < nIn → y w = x w) :
    (bvInterp p y κ).step vs ins = (bvInterp p x κ).step vs ins := by
  cases ins with
  | inp s w =>
    have hs : s + w ≤ nIn := hok
    show inWord p y s w = inWord p x s w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_inWord, getLsbD_inWord]
    by_cases hiw : i < w
    · rw [hxy (s + i) (by omega)]
    · simp [hiw]
  | _ => rfl

private lemma qgc_gAddCore_wires (p o a b c : ℕ) (cin : Bool) (B : ℕ) (ha : a + p ≤ B) (hb : b + p ≤ B)
    (ho : o + p ≤ B) (hc : c + p + 1 ≤ B) :
    ∀ g ∈ gAddCore p o a b c cin, ∀ w ∈ g.wires, w < B := by
  intro g hg w hw
  unfold gAddCore at hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
  rcases hg with hg | ⟨j, hj, hg⟩
  · cases cin
    · simp at hg
    · simp only [ite_true, List.mem_singleton] at hg
      subst hg
      simp only [CGate.wires, List.mem_singleton] at hw
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega

private lemma qgc_gMul_wires (p o a b B : ℕ) (ha : a + p ≤ B) (hb : b + p ≤ B) (ho : o + Q p ≤ B) :
    ∀ g ∈ gMul p o a b, ∀ w ∈ g.wires, w < B := by
  intro g hg w hw
  unfold gMul at hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hg
  have hQ' : Q p = 4 * (p * p) + 4 * p + 4 := by unfold Q; ring
  rw [hQ'] at ho
  rcases hg with ⟨i, hi, hg | hg⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨j, ⟨hj, hij⟩, rfl⟩ := hg
    simp only [decide_eq_true_eq] at hij
    have h1 : i * p + j < p * p := by nlinarith
    simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega
  · refine qgc_gAddCore_wires p _ _ _ _ false B ?_ ?_ ?_ ?_ g hg w hw
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · nlinarith
    · nlinarith

private lemma qgc_gadget_wires (p : ℕ) (κ : K → ℤ) (nIn k : ℕ) (ins : Instr K) (hok : ins.ok nIn k) :
    ∀ g ∈ gadget p κ (regBase p nIn k) (regBase p nIn) ins, ∀ w ∈ g.wires,
      w < regBase p nIn k + Q p := by
  have hQ := qgc_Q_ge p
  have hnk : nIn ≤ regBase p nIn k := Nat.le_add_right _ _
  have hop : ∀ a, a < k → regBase p nIn a + Q p ≤ regBase p nIn k := fun a h => qgc_regBase_le p nIn a k h
  intro g hg w hw
  cases ins with
  | inp s w' =>
    have hs : s + w' ≤ nIn := hok
    simp only [gadget, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
    obtain ⟨j, ⟨hj, hjw⟩, rfl⟩ := hg
    simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  | cnst c =>
    simp only [gadget, List.mem_map, List.mem_filter, List.mem_range] at hg
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hg
    simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  | add a b =>
    have h1 := hop a hok.1
    have h2 := hop b hok.2
    exact qgc_gAddCore_wires p _ _ _ _ false _ (by omega) (by omega) (by omega) (by omega) g hg w hw
  | sub a b =>
    have h1 := hop a hok.1
    have h2 := hop b hok.2
    simp only [gadget, List.mem_append, List.mem_flatMap, List.mem_range] at hg
    rcases hg with ⟨j, hj, hg⟩ | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega
    · exact qgc_gAddCore_wires p _ _ _ _ true _ (by omega) (by omega) (by omega) (by unfold Q at *; nlinarith)
        g hg w hw
  | mul a b =>
    have h1 := hop a hok.1
    have h2 := hop b hok.2
    exact qgc_gMul_wires p _ _ _ _ (by omega) (by omega) le_rfl g hg w hw
  | sar a k' =>
    have h1 := hop a hok
    simp only [gadget, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    have : min (j + k') (p - 1) ≤ p - 1 := min_le_right _ _
    rcases hw with rfl | rfl <;> omega
  | ge0 a =>
    have h1 := hop a hok
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega
  | bnot a =>
    have h1 := hop a hok
    simp only [gadget, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨j, hj, hg⟩ := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega
  | band a b =>
    have h1 := hop a hok.1
    have h2 := hop b hok.2
    simp only [gadget, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega
  | bor a b =>
    have h1 := hop a hok.1
    have h2 := hop b hok.2
    simp only [gadget, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨j, hj, hg⟩ := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [CGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega

theorem compile_spec (p nIn : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) (hP : WF nIn P)
    (x : ℕ → Bool) (hx : ∀ w, nIn ≤ w → x w = false) :
    (∀ w, w < nIn → (compile p nIn κ P).act x w = x w) ∧
    (∀ w, nIn + P.length * Q p ≤ w → (compile p nIn κ P).act x w = false) ∧
    ∀ k < P.length, readReg p ((compile p nIn κ P).act x) (regBase p nIn k) =
      (evalProg (bvInterp p x κ) P).getD k 0 := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨fun w _ => by rw [qgc_compile_nil]; rfl, fun w _ => by rw [qgc_compile_nil]; exact hx w (by omega),
      fun k hk => by simp at hk⟩
  | append_singleton P ins ih =>
    obtain ⟨hWP, hok⟩ := qgc_WF_snoc hP
    obtain ⟨ih1, ih2, ih3⟩ := ih hWP
    have hQ := qgc_Q_ge p
    set y := (compile p nIn κ P).act x with hy
    set vs := evalProg (bvInterp p x κ) P with hvs_def
    have hvs : ∀ a < P.length, readReg p y (regBase p nIn a) = vs.getD a 0 := ih3
    have hblk : ∀ j < Q p, y (regBase p nIn P.length + j) = false := fun j _ =>
      ih2 _ (by unfold regBase; omega)
    obtain ⟨g1, g2⟩ := gadget_spec p hp κ nIn P.length ins hok y vs hvs hblk
    have hact : (compile p nIn κ (P ++ [ins])).act x =
        (gadget p κ (regBase p nIn P.length) (regBase p nIn) ins).act y := by
      rw [qgc_compile_snoc, CCircuit.act_append]
    have hlen : (P ++ [ins]).length = P.length + 1 := by simp
    have hvlen : vs.length = P.length := evalProg_length _ _
    have hnk : nIn ≤ regBase p nIn P.length := Nat.le_add_right _ _
    rw [hact, hlen]
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun k hk => ?_⟩
    · rw [g2 w (Or.inl (by omega))]; exact ih1 w hw
    · have hw' : regBase p nIn (P.length + 1) ≤ w := by unfold regBase; exact hw
      rw [g2 w (Or.inr hw')]
      exact ih2 w (by unfold regBase at hw'; nlinarith)
    · rw [evalProg_snoc, ← hvs_def]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [List.getD_append _ _ _ _ (by omega), ← hvs k hk]
        apply readReg_congr
        intro j hj
        have := qgc_regBase_le p nIn k P.length hk
        exact g2 _ (Or.inl (by omega))
      · rw [List.getD_append_right _ _ _ _ (by omega), hvlen, Nat.sub_self, g1]
        rw [qgc_step_congr p nIn P.length κ x y vs ins hok ih1]
        rfl

theorem compile_outBit (p nIn : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) (hP : WF nIn P)
    (hne : P ≠ []) (x : ℕ → Bool) (hx : ∀ w, nIn ≤ w → x w = false) :
    (compile p nIn κ P).act x (regBase p nIn (P.length - 1)) = outBit p x κ P := by
  have hlen : 0 < P.length := List.length_pos_iff.mpr hne
  have h := (compile_spec p nIn hp κ P hP x hx).2.2 (P.length - 1) (by omega)
  have hb := congrArg (fun v => BitVec.getLsbD v 0) h
  simp only [getLsbD_readReg, Nat.add_zero] at hb
  have hp0 : (0 < p) = True := by simp; omega
  simp only [show decide (0 < p) = true from by simp; omega, Bool.true_and] at hb
  rw [hb]
  unfold outBit
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, evalProg_length]

theorem compile_length_le (p nIn : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (P : List (Instr K)) :
    (compile p nIn κ P).length ≤ 16 * p ^ 2 * P.length := by
  induction P using List.reverseRecOn with
  | nil => simp [qgc_compile_nil]
  | append_singleton P ins ih =>
    rw [qgc_compile_snoc, List.length_append, List.length_append, List.length_singleton]
    have := gadget_length_le p hp κ (regBase p nIn P.length) (regBase p nIn) ins
    nlinarith

theorem compile_wires_lt (p nIn : ℕ) (κ : K → ℤ) (P : List (Instr K)) (hP : WF nIn P) :
    ∀ g ∈ compile p nIn κ P, ∀ w ∈ g.wires, w < nIn + P.length * Q p := by
  induction P using List.reverseRecOn with
  | nil => intro g hg; simp [qgc_compile_nil] at hg
  | append_singleton P ins ih =>
    obtain ⟨hWP, hok⟩ := qgc_WF_snoc hP
    intro g hg w hw
    rw [qgc_compile_snoc, List.mem_append] at hg
    rw [List.length_append, List.length_singleton]
    rcases hg with hg | hg
    · have := ih hWP g hg w hw
      nlinarith
    · have := qgc_gadget_wires p κ nIn P.length ins hok g hg w hw
      unfold regBase at this
      nlinarith

end GwPaper.Qg

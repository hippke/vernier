-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCircSubst
import GwPaper.YxDefs

/-!
# Yx: the threshold-OR circuit (package)

`thrCirc J R T` has `1 + J (2 R T + 3)` gates and its output `0` is `[∃ g < J, T ≤ #{i < R : x (g R + i)}]`; hence on
`bext β` it computes `thrOr J R T β`. Checked by `#eval` on all inputs for `J, R ≤ 3`, `T ≤ 4`.

Proof plan (absolute gate numbering; the builders are called with `k0 = prev.length`).
* Value of an appended gate: `gvals x (gs ++ [G]) = gvals x gs ++ [G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b)]`
  (`gvals`, `List.foldl_append`); with `yw_gvals_length`, `yw_gvals_append_getD`, `yw_wval_append` (YwCircSubst) the
  value of a gate never changes when gates are appended after it.
* `thrStep` invariant (induction on the number `c` of processed inputs, `List.foldl` over `List.range R` via
  `List.range_succ`, `List.foldl_append`): the state `(gs, k, cur)` satisfies `k = k0 + 2 + 2 T c`,
  `gs.length = 2 + 2 T c`, `cur.length = T + 1`, every wire of `cur` is `.gt g` with `g < k`, and
  `wval x (gvals x (pre ++ gs)) (cur.getD t _) = decide (t ≤ #{i < c : x (g R + i)})` for `t ≤ T`.
  Step: gates `2t` (AND of `cur[t]` and the input) and `2t + 1` (OR with `cur[t+1]`), so the new `cur[t+1]` is
  `[t+1 ≤ N] ∨ ([t ≤ N] ∧ x_c) = [t + 1 ≤ N + [x_c]]` (`omega` after `decide_eq_decide`/`Bool` cases); `cur[0]` is the
  constant-true gate. The `flatMap` list: `List.length_flatMap`, `List.getElem_flatMap`-free argument by induction on `T`
  (`List.range_succ`, `List.flatMap_append`) is simplest.
* Block: start `cur = [true-gate] ++ replicate T false-gate` gives `decide (t ≤ 0)`; output `cur[T]`.
* `thrAll` by induction on `g`: output wire value `= decide (∃ g' < g, T ≤ count g')` (`Nat.lt_succ_iff`,
  `or_comm`); gate count `1 + g (2 R T + 3)`.
* `yx_thrCirc_out`: `Circ.out` with `outs = [w]`; `yx_thrOr_circ`: unfold `thrOr`, `rfl`-level after `yx_thrCirc_out`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_gvals_snoc (x : ℕ → Bool) (gs : List Gate) (G : Gate) :
    gvals x (gs ++ [G]) = gvals x gs ++ [G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b)] := by
  unfold gvals
  rw [List.foldl_append]
  rfl

theorem yx_gate_val (x : ℕ → Bool) (gs : List Gate) (p : ℕ) (G : Gate) (hG : gs[p]? = some G)
    (ha : ∀ g, G.a = .gt g → g < p) (hb : ∀ g, G.b = .gt g → g < p) :
    (gvals x gs).getD p false = G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b) := by
  have hp : p < gs.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hG
    cases hG
  have hGp : gs[p] = G := by
    rw [List.getElem?_eq_getElem hp] at hG
    exact Option.some.inj hG
  have hlen : (gs.take p).length = p := by simp; omega
  have htake : gs.take (p + 1) = gs.take p ++ [G] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, hGp]
    rfl
  have e1 : (gvals x gs).getD p false = (gvals x (gs.take (p + 1))).getD p false := by
    conv_lhs => rw [← List.take_append_drop (p + 1) gs]
    exact yw_gvals_append_getD x _ _ p (by simp; omega)
  have e2 : ∀ w : Wire, (∀ g, w = .gt g → g < p) →
      wval x (gvals x gs) w = wval x (gvals x (gs.take p)) w := by
    intro w hw
    conv_lhs => rw [← List.take_append_drop p gs]
    exact yw_wval_append x _ _ w (fun g hg => by rw [hlen]; exact hw g hg)
  rw [e1, htake, yx_gvals_snoc, e2 _ ha, e2 _ hb]
  have : (gvals x (gs.take p)).length = p := by rw [yw_gvals_length, hlen]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [this]


theorem yx_flat_len (A B : ℕ → Gate) (T : ℕ) :
    ((List.range T).flatMap (fun t => [A t, B t])).length = 2 * T := by
  induction T with
  | zero => simp
  | succ T ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega

theorem yx_flat_get (A B : ℕ → Gate) (T t : ℕ) (ht : t < T) :
    ((List.range T).flatMap (fun t => [A t, B t]))[2 * t]? = some (A t) ∧
    ((List.range T).flatMap (fun t => [A t, B t]))[2 * t + 1]? = some (B t) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · obtain ⟨h1, h2⟩ := ih h
      rw [List.getElem?_append_left (by have := yx_flat_len A B T; omega),
        List.getElem?_append_left (by have := yx_flat_len A B T; omega)]
      exact ⟨h1, h2⟩
    · subst h
      rw [List.getElem?_append_right (by have := yx_flat_len A B t; omega),
        List.getElem?_append_right (by have := yx_flat_len A B t; omega)]
      rw [yx_flat_len]
      simp

/-- Invariant of the counter state after `m` processed inputs with `n` ones. -/
def YInv (T : ℕ) (x : ℕ → Bool) (pre : List Gate) (m n : ℕ) (st : List Gate × ℕ × List Wire) : Prop :=
  st.1.length = 2 + 2 * T * m ∧ st.2.1 = pre.length + st.1.length ∧ st.2.2.length = T + 1 ∧
  (∀ t ≤ T, ∃ j, st.2.2.getD t (.inp 0) = .gt j ∧ j < st.2.1) ∧
  ∀ t ≤ T, wval x (gvals x (pre ++ st.1)) (st.2.2.getD t (.inp 0)) = decide (t ≤ n)

theorem yx_step (T : ℕ) (x : ℕ → Bool) (pre : List Gate) (j m n : ℕ)
    (st : List Gate × ℕ × List Wire) (h : YInv T x pre m n st) :
    YInv T x pre (m + 1) (n + if x j = true then 1 else 0) (thrStep T (.inp j) st) := by
  obtain ⟨gs, k, cur⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  set A : ℕ → Gate := fun t => (⟨fun a b => a && b, cur.getD t (.inp 0), .inp j⟩ : Gate) with hA
  set B : ℕ → Gate := fun t => (⟨fun a b => a || b, cur.getD (t + 1) (.inp 0), .gt (k + 2 * t)⟩ : Gate) with hB
  have hstep : thrStep T (.inp j) (gs, k, cur) =
      (gs ++ (List.range T).flatMap (fun t => [A t, B t]), k + 2 * T,
        cur.getD 0 (.inp 0) :: (List.range T).map (fun t => Wire.gt (k + 2 * t + 1))) := rfl
  rw [hstep]
  set new := (List.range T).flatMap (fun t => [A t, B t]) with hnew
  have hnl : new.length = 2 * T := yx_flat_len A B T
  have hL : (pre ++ gs).length = k := by rw [List.length_append]; omega
  have hassoc : pre ++ (gs ++ new) = (pre ++ gs) ++ new := by simp
  set V := gvals x (pre ++ gs) with hV
  set V' := gvals x ((pre ++ gs) ++ new) with hV'
  -- stability of old wires
  have hstab : ∀ w : Wire, (∀ i, w = .gt i → i < k) → wval x V' w = wval x V w := by
    intro w hw
    exact yw_wval_append x (pre ++ gs) new w (fun i hi => by rw [hL]; exact hw i hi)
  -- values of new gates
  have hgate : ∀ t, t < T →
      V'.getD (k + 2 * t) false = (decide (t ≤ n) && x j) ∧
      V'.getD (k + 2 * t + 1) false = (decide (t + 1 ≤ n) || (decide (t ≤ n) && x j)) := by
    intro t ht
    obtain ⟨g1, g2⟩ := yx_flat_get A B T t ht
    have e1 : ((pre ++ gs) ++ new)[k + 2 * t]? = some (A t) := by
      rw [List.getElem?_append_right (by omega), hL, show k + 2 * t - k = 2 * t by omega]; exact g1
    have e2 : ((pre ++ gs) ++ new)[k + 2 * t + 1]? = some (B t) := by
      rw [List.getElem?_append_right (by omega), hL, show k + 2 * t + 1 - k = 2 * t + 1 by omega]; exact g2
    have hw : ∀ t' ≤ T, wval x V' (cur.getD t' (.inp 0)) = decide (t' ≤ n) := by
      intro t' ht'
      obtain ⟨i, hi, hik⟩ := h4 t' ht'
      rw [hstab _ (fun i' hi' => by rw [hi] at hi'; cases hi'; exact hik), h5 t' ht']
    obtain ⟨i0, hi0, hi0k⟩ := h4 t (by omega)
    obtain ⟨i1, hi1, hi1k⟩ := h4 (t + 1) (by omega)
    have r1 : V'.getD (k + 2 * t) false = (decide (t ≤ n) && x j) := by
      have this : V'.getD (k + 2 * t) false =
          (A t).f (wval x V' (A t).a) (wval x V' (A t).b) := yx_gate_val x ((pre ++ gs) ++ new) (k + 2 * t) (A t) e1
        (fun g hg => by simp only [hA, hi0] at hg; cases hg; omega)
        (fun g hg => by simp only [hA] at hg; cases hg)
      rw [this]
      simp only [hA]
      rw [hw t (by omega)]
      rfl
    refine ⟨r1, ?_⟩
    have this : V'.getD (k + 2 * t + 1) false =
        (B t).f (wval x V' (B t).a) (wval x V' (B t).b) := yx_gate_val x ((pre ++ gs) ++ new) (k + 2 * t + 1) (B t) e2
      (fun g hg => by simp only [hB, hi1] at hg; cases hg; omega)
      (fun g hg => by simp only [hB] at hg; cases hg; omega)
    rw [this]
    simp only [hB]
    rw [hw (t + 1) (by omega)]
    show (decide (t + 1 ≤ n) || V'.getD (k + 2 * t) false) = _
    rw [r1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, hnl, h1]; ring
  · simp only [List.length_append, hnl, h2]; ring
  · simp
  · intro t ht
    cases t with
    | zero =>
      obtain ⟨i0, hi0, hi0k⟩ := h4 0 (by omega)
      exact ⟨i0, by simpa using hi0, by show i0 < k + 2 * T; omega⟩
    | succ t =>
      refine ⟨k + 2 * t + 1, ?_, by show k + 2 * t + 1 < k + 2 * T; omega⟩
      simp [List.getD_eq_getElem?_getD, show t < T by omega]
  · intro t ht
    rw [hassoc]
    cases t with
    | zero =>
      obtain ⟨i0, hi0, hi0k⟩ := h4 0 (by omega)
      have : (cur.getD 0 (.inp 0) :: List.map (fun t => Wire.gt (k + 2 * t + 1)) (List.range T)).getD 0 (.inp 0) = cur.getD 0 (.inp 0) := rfl
      rw [this, hi0]
      rw [← hV', hstab _ (fun i hi => by cases hi; exact hi0k)]
      have := h5 0 (by omega)
      rw [hi0] at this
      rw [this]; simp
    | succ t =>
      have ht' : t < T := by omega
      have : (cur.getD 0 (.inp 0) :: List.map (fun t => Wire.gt (k + 2 * t + 1)) (List.range T)).getD (t + 1) (.inp 0) = .gt (k + 2 * t + 1) := by
        simp [List.getD_eq_getElem?_getD, ht']
      rw [this]
      simp only [wval]
      rw [(hgate t ht').2]
      cases hx : x j <;> simp [hx] <;> omega


theorem yx_card_succ (p : ℕ → Prop) [DecidablePred p] (c : ℕ) :
    ((Finset.range (c + 1)).filter p).card = ((Finset.range c).filter p).card + if p c then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem yx_block (T R g : ℕ) (x : ℕ → Bool) (pre : List Gate) :
    (thrBlock T R g pre.length).1.length = 2 + 2 * T * R ∧
    ∃ j, (thrBlock T R g pre.length).2 = .gt j ∧ j < pre.length + (thrBlock T R g pre.length).1.length ∧
      wval x (gvals x (pre ++ (thrBlock T R g pre.length).1)) (thrBlock T R g pre.length).2 =
        decide (T ≤ ((Finset.range R).filter (fun i => x (g * R + i) = true)).card) := by
  have key : ∀ c, YInv T x pre c ((Finset.range c).filter (fun i => x (g * R + i) = true)).card
      ((List.range c).foldl (fun st i => thrStep T (.inp (g * R + i)) st)
        (([⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩] : List Gate), pre.length + 2,
          Wire.gt pre.length :: List.replicate T (Wire.gt (pre.length + 1)))) := by
    intro c
    induction c with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      have hv0 : (gvals x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩])).getD
          pre.length false = true := by
        have := yx_gate_val x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩])
          pre.length ⟨fun _ _ => true, .inp 0, .inp 0⟩ (by simp)
          (fun g hg => by cases hg) (fun g hg => by cases hg)
        rw [this]
      have hv1 : (gvals x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩])).getD
          (pre.length + 1) false = false := by
        have := yx_gate_val x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩, ⟨fun _ _ => false, .inp 0, .inp 0⟩])
          (pre.length + 1) ⟨fun _ _ => false, .inp 0, .inp 0⟩ (by simp)
          (fun g hg => by cases hg) (fun g hg => by cases hg)
        rw [this]
      refine ⟨by simp, by simp, by simp, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨pre.length, rfl, by simp⟩
        | succ t =>
          refine ⟨pre.length + 1, ?_, by simp⟩
          simp [List.getD_eq_getElem?_getD, show t < T by omega]
      · intro t ht
        cases t with
        | zero => simpa [wval] using hv0
        | succ t =>
          have : (Wire.gt pre.length :: List.replicate T (Wire.gt (pre.length + 1))).getD (t + 1) (.inp 0) =
              .gt (pre.length + 1) := by
            simp [List.getD_eq_getElem?_getD, show t < T by omega]
          simp only [] 
          rw [this]
          simpa [wval] using hv1
    | succ c ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, yx_card_succ]
      exact yx_step T x pre (g * R + c) c _ _ ih
  obtain ⟨h1, h2, h3, h4, h5⟩ := key R
  unfold thrBlock
  simp only []
  refine ⟨h1, ?_⟩
  obtain ⟨j, hj, hjk⟩ := h4 T le_rfl
  refine ⟨j, hj, by rw [← h2]; exact hjk, ?_⟩
  rw [h5 T le_rfl]


theorem yx_all (R T : ℕ) (x : ℕ → Bool) (g : ℕ) :
    (thrAll R T g).1.length = 1 + g * (2 * R * T + 3) ∧
    ∃ j, (thrAll R T g).2 = .gt j ∧ j < (thrAll R T g).1.length ∧
      wval x (gvals x (thrAll R T g).1) (thrAll R T g).2 =
        decide (∃ g' < g, T ≤ ((Finset.range R).filter (fun i => x (g' * R + i) = true)).card) := by
  induction g with
  | zero =>
    refine ⟨by simp [thrAll], 0, rfl, by simp [thrAll], ?_⟩
    have := yx_gate_val x [⟨fun _ _ => false, .inp 0, .inp 0⟩] 0 ⟨fun _ _ => false, .inp 0, .inp 0⟩ (by simp)
      (fun g hg => by cases hg) (fun g hg => by cases hg)
    simp only [thrAll, wval]
    rw [this]
    simp
  | succ g ih =>
    obtain ⟨ihl, j, hj, hjl, hjv⟩ := ih
    obtain ⟨bl, jb, hjb, hjbl, hjbv⟩ := yx_block T R g x (thrAll R T g).1
    set pr := thrAll R T g with hpr
    set blk := thrBlock T R g pr.1.length with hblk
    have e : thrAll R T (g + 1) = (pr.1 ++ blk.1 ++ [⟨fun a b => a || b, pr.2, blk.2⟩],
        Wire.gt (pr.1.length + blk.1.length)) := rfl
    rw [e]
    simp only []
    have hlen : (pr.1 ++ blk.1).length = pr.1.length + blk.1.length := List.length_append
    have hgate := yx_gate_val x (pr.1 ++ blk.1 ++ [⟨fun a b => a || b, pr.2, blk.2⟩])
      (pr.1.length + blk.1.length) ⟨fun a b => a || b, pr.2, blk.2⟩
      (by rw [← hlen]; simp)
      (fun g' hg => by simp only [hj] at hg; cases hg; omega)
      (fun g' hg => by simp only [hjb] at hg; cases hg; omega)
    have hstab : ∀ w : Wire, (∀ i, w = .gt i → i < pr.1.length + blk.1.length) →
        wval x (gvals x (pr.1 ++ blk.1 ++ [⟨fun a b => a || b, pr.2, blk.2⟩])) w =
          wval x (gvals x (pr.1 ++ blk.1)) w := fun w hw =>
      yw_wval_append x (pr.1 ++ blk.1) _ w (fun i hi => by rw [hlen]; exact hw i hi)
    have hpv : wval x (gvals x (pr.1 ++ blk.1)) pr.2 = wval x (gvals x pr.1) pr.2 :=
      yw_wval_append x pr.1 blk.1 pr.2 (fun i hi => by rw [hj] at hi; cases hi; exact hjl)
    refine ⟨?_, pr.1.length + blk.1.length, rfl, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, bl, ihl]; ring
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [wval]
      rw [hgate, hstab _ (fun i hi => by rw [hj] at hi; cases hi; omega),
        hstab _ (fun i hi => by rw [hjb] at hi; cases hi; omega), hpv, hjv, hjbv]
      have hiff : (∃ g' < g + 1, T ≤ ((Finset.range R).filter (fun i => x (g' * R + i) = true)).card) ↔
          (∃ g' < g, T ≤ ((Finset.range R).filter (fun i => x (g' * R + i) = true)).card) ∨
            T ≤ ((Finset.range R).filter (fun i => x (g * R + i) = true)).card := by
        constructor
        · rintro ⟨g', h, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact Or.inl ⟨g', h, hp⟩
          · subst h; exact Or.inr hp
        · rintro (⟨g', h, hp⟩ | hp)
          · exact ⟨g', by omega, hp⟩
          · exact ⟨g, by omega, hp⟩
      rw [decide_eq_decide.mpr hiff, Bool.decide_or]

theorem yx_thrCirc_size (J R T : ℕ) : (thrCirc J R T).size = 1 + J * (2 * R * T + 3) := by
  exact (yx_all R T (fun _ => false) J).1

theorem yx_thrCirc_out (J R T : ℕ) (x : ℕ → Bool) :
    (thrCirc J R T).out x 0 =
      decide (∃ g < J, T ≤ ((Finset.range R).filter (fun i => x (g * R + i) = true)).card) := by
  obtain ⟨_, j, hj, hjl, hv⟩ := yx_all R T x J
  unfold Circ.out thrCirc
  simp only [List.getElem?_cons_zero]
  exact hv

theorem yx_thrOr_circ (J R T : ℕ) {K : ℕ} (β : Fin K → Bool) :
    (thrCirc J R T).out (bext β) 0 = thrOr J R T β := by
  rw [yx_thrCirc_out]
  rfl

end GwPaper.Yw

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCmpEq

/-!
# Yw: the per-sample simulation circuit (package)

`simSample B t r tau uIn rBase k` outputs `σ = u` if `U < τ(top_t K)` and `σ = ¬u` otherwise, where `u` is input
`uIn`, `K = bitsVal x rBase B`, `U = bitsVal x (rBase + B) r`; size at most `simCost t r = 2^t (t + 3 r + 6) + 2`.
(The table is a multiplexer: for each `i < 2^t`, `[top_t K = i] ∧ [U < τ_i]`, OR-ed; exactly one `i` matches.)
Checked by `#eval` (`B = 3`, `t = 2`, `r = 3`, all inputs).

Proof plan.
* `yw_simStep_length`: one step adds `(t + 1) + |cmp| + 2 ≤ t + 3 r + 5` gates (`yw_eq_size`, `yw_cmp_size`) and
  advances the gate counter by the same amount: `(simStep .. st i).2.1 = st.2.1 + ((simStep .. st i).1.length -
  st.1.length)`. Fold over `List.range (2^t)` (`List.foldl` induction with `List.range_succ`,
  `List.foldl_append`): total `1 + 2^t (t + 3r + 5) + 1 ≤ simCost t r`.
* `yw_simSample_correct`: invariant after the entries `0..i-1`: the gate counter equals `pre.length + #gates`,
  and the accumulator wire holds `∃ i' < i, top_t K = i' ∧ U < τ_{i'}` (as a `Bool`); step: `yw_eq_correct`
  with `base = rBase` (the leading `t` of the `B` bits: `bitsVal x rBase t = topBits B t (bitsVal x rBase B)`,
  lemma `yw_bitsVal_top` by `Nat.div` of the binary sum, `t ≤ B`), `yw_cmp_correct` with `base = rBase + B`,
  `yw_wval_append` to read the earlier wires. At `i = 2^t`: `top_t K < 2^t` (`yw_bitsVal_lt`,
  `Nat.div_lt_iff_lt_mul`) so the accumulator is `[U < τ(top_t K)]`. Last gate `!(xor keep u)` gives `σ`
  (`cases` on the two Booleans).
* `yw_simSample_wf`: every gate reads `.inp 0`, `.inp uIn`, `.inp (rBase + p)` (`p < B + r`) or an earlier gate
  (from the invariant of the counters); output is the last gate.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private theorem yws_bitsVal_succ (x : ℕ → Bool) (base n : ℕ) :
    bitsVal x base (n + 1) = 2 * bitsVal x base n + (if x (base + n) then 1 else 0) := by
  unfold bitsVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    split_ifs
    · have : n + 1 - 1 - p = (n - 1 - p) + 1 := by omega
      rw [this, pow_succ]; ring
    · simp
  · simp

theorem yw_bitsVal_top (x : ℕ → Bool) (base B t : ℕ) (ht : t ≤ B) :
    bitsVal x base t = topBits B t (bitsVal x base B) := by
  unfold topBits
  induction B, ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [yws_bitsVal_succ, ih]
    have : n + 1 - t = (n - t) + 1 := by omega
    rw [this, pow_succ, mul_comm (2 ^ (n - t)) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    split_ifs <;> omega

private def ywsG0 : Gate := ⟨fun _ _ => false, .inp 0, .inp 0⟩

private def ywsSt (B t r : ℕ) (tau : ℕ → ℕ) (rBase k n : ℕ) : List Gate × ℕ × Wire :=
  (List.range n).foldl (simStep B t r tau rBase) ([ywsG0], k + 1, .gt k)

private theorem ywsSt_succ (B t r : ℕ) (tau : ℕ → ℕ) (rBase k n : ℕ) :
    ywsSt B t r tau rBase k (n + 1) = simStep B t r tau rBase (ywsSt B t r tau rBase k n) n := by
  unfold ywsSt
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem ywsSample_eq (B t r : ℕ) (tau : ℕ → ℕ) (uIn rBase k : ℕ) :
    simSample B t r tau uIn rBase k =
      ((ywsSt B t r tau rBase k (2 ^ t)).1 ++
        [⟨fun kp u => !(xor kp u), (ywsSt B t r tau rBase k (2 ^ t)).2.2, .inp uIn⟩],
       .gt (k + (ywsSt B t r tau rBase k (2 ^ t)).1.length)) := rfl

/-- structure of one step -/
private theorem ywsStep_eq (B t r : ℕ) (tau : ℕ → ℕ) (rBase : ℕ) (st : List Gate × ℕ × Wire) (i : ℕ) :
    simStep B t r tau rBase st i =
      (st.1 ++ (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1 ++
        (cmpGates (tau i) r (fun p => .inp (rBase + B + p))
          (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length)).1 ++
        [⟨fun x y => x && y, (eqGates i t (fun p => .inp (rBase + p)) st.2.1).2,
          (cmpGates (tau i) r (fun p => .inp (rBase + B + p))
          (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length)).2⟩,
         ⟨fun x y => x || y, st.2.2, .gt (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length +
           (cmpGates (tau i) r (fun p => .inp (rBase + B + p))
          (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length)).1.length)⟩],
       st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length +
           (cmpGates (tau i) r (fun p => .inp (rBase + B + p))
          (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length)).1.length + 2,
       .gt (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length +
           (cmpGates (tau i) r (fun p => .inp (rBase + B + p))
          (st.2.1 + (eqGates i t (fun p => .inp (rBase + p)) st.2.1).1.length)).1.length + 1)) := rfl

/-- structural invariant -/
private theorem ywsSt_struct (B t r : ℕ) (tau : ℕ → ℕ) (rBase k n : ℕ) :
    (ywsSt B t r tau rBase k n).2.1 = k + (ywsSt B t r tau rBase k n).1.length ∧
    1 ≤ (ywsSt B t r tau rBase k n).1.length ∧
    (ywsSt B t r tau rBase k n).2.2 = .gt (k + (ywsSt B t r tau rBase k n).1.length - 1) ∧
    (ywsSt B t r tau rBase k n).1.length ≤ 1 + n * (t + 3 * r + 5) := by
  induction n with
  | zero => simp [ywsSt, ywsG0]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [ywsSt_succ, ywsStep_eq]
    generalize ywsSt B t r tau rBase k n = st at *
    have he := yw_eq_size n t (fun p => .inp (rBase + p)) st.2.1
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [he]
    have hc := yw_cmp_size (tau n) r (fun p => .inp (rBase + B + p)) (st.2.1 + (t + 1))
    generalize (cmpGates (tau n) r (fun p => .inp (rBase + B + p)) (st.2.1 + (t + 1))).1.length = lc at *
    refine ⟨by omega, by omega, ?_, by nlinarith⟩
    congr 1
    omega

theorem yw_simSample_size (B t r : ℕ) (tau : ℕ → ℕ) (uIn rBase k : ℕ) :
    (simSample B t r tau uIn rBase k).1.length ≤ simCost t r := by
  rw [ywsSample_eq]
  obtain ⟨-, -, -, h4⟩ := ywsSt_struct B t r tau rBase k (2 ^ t)
  simp only [List.length_append, List.length_cons, List.length_nil, simCost]
  nlinarith [Nat.two_pow_pos t]

theorem yw_simSample_out_gate (B t r : ℕ) (tau : ℕ → ℕ) (uIn rBase k : ℕ) :
    (simSample B t r tau uIn rBase k).2 = .gt (k + (simSample B t r tau uIn rBase k).1.length - 1) ∧
      1 ≤ (simSample B t r tau uIn rBase k).1.length := by
  rw [ywsSample_eq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  refine ⟨?_, by omega⟩
  congr 1


private theorem yws_gvals_snoc (x : ℕ → Bool) (P : List Gate) (G : Gate) :
    gvals x (P ++ [G]) = gvals x P ++ [G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b)] := by
  unfold gvals
  rw [List.foldl_append]
  rfl

private theorem yws_wval_last (x : ℕ → Bool) (P : List Gate) (G : Gate) :
    wval x (gvals x (P ++ [G])) (.gt P.length) =
      G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b) := by
  rw [yws_gvals_snoc]
  simp only [wval]
  rw [List.getD_append_right _ _ _ _ (by rw [yw_gvals_length])]
  simp [yw_gvals_length]

private theorem yws_wval_last' (x : ℕ → Bool) (P : List Gate) (G : Gate) (m : ℕ) (hm : P.length = m) :
    wval x (gvals x (P ++ [G])) (.gt m) =
      G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b) := by
  subst hm; exact yws_wval_last x P G

private theorem ywsSt_corr (B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (rBase : ℕ) (pre : List Gate)
    (x : ℕ → Bool) (n : ℕ) (hn : n ≤ 2 ^ t) :
    wval x (gvals x (pre ++ (ywsSt B t r tau rBase pre.length n).1)) (ywsSt B t r tau rBase pre.length n).2.2 =
      decide (∃ i < n, topBits B t (bitsVal x rBase B) = i ∧ bitsVal x (rBase + B) r < tau i) := by
  induction n with
  | zero =>
    have := yws_wval_last x pre ywsG0
    simpa [ywsSt, ywsG0, wval] using this
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := ywsSt_struct B t r tau rBase pre.length n
    rw [ywsSt_succ, ywsStep_eq]
    generalize ywsSt B t r tau rBase pre.length n = st at *
    have h1' : st.2.1 = (pre ++ st.1).length := by simp [h1]
    rw [h1']
    have hi : n < 2 ^ t := hn
    generalize hP0 : pre ++ st.1 = P0 at *
    have hEc := yw_eq_correct n t rBase hi P0 x
    have hEs := yw_eq_size n t (fun p => .inp (rBase + p)) P0.length
    have hEo := yw_eq_out_gate n t (fun p => .inp (rBase + p)) P0.length
    have hCc := yw_cmp_correct (tau n) r (rBase + B) (P0 ++ (eqGates n t (fun p => .inp (rBase + p)) P0.length).1) x
    have hCo := yw_cmp_out_gate (tau n) r (fun p => .inp (rBase + B + p))
      (P0.length + (eqGates n t (fun p => .inp (rBase + p)) P0.length).1.length)
    simp only [List.length_append] at hCc
    generalize (eqGates n t (fun p => .inp (rBase + p)) P0.length).1 = E at *
    generalize (eqGates n t (fun p => .inp (rBase + p)) P0.length).2 = Ew at *
    generalize (cmpGates (tau n) r (fun p => .inp (rBase + B + p)) (P0.length + E.length)).1 = C at *
    generalize (cmpGates (tau n) r (fun p => .inp (rBase + B + p)) (P0.length + E.length)).2 = Cw at *
    have key : ∀ (A O : Gate), pre ++ (st.1 ++ E ++ C ++ [A, O]) = ((P0 ++ E ++ C) ++ [A]) ++ [O] := by
      intro A O; subst hP0; simp
    rw [key]
    rw [yws_wval_last' x _ _ _ (by simp; omega)]
    have hA : wval x (gvals x (P0 ++ E ++ C ++ [(⟨fun x y => x && y, Ew, Cw⟩ : Gate)]))
        (.gt (P0.length + E.length + C.length)) =
        (wval x (gvals x (P0 ++ E ++ C)) Ew && wval x (gvals x (P0 ++ E ++ C)) Cw) :=
      yws_wval_last' x _ _ _ (by simp; omega)
    have hO1 : wval x (gvals x (P0 ++ E ++ C ++ [(⟨fun x y => x && y, Ew, Cw⟩ : Gate)])) st.2.2 =
        wval x (gvals x P0) st.2.2 := by
      rw [show P0 ++ E ++ C ++ [(⟨fun x y => x && y, Ew, Cw⟩ : Gate)] =
        P0 ++ (E ++ C ++ [(⟨fun x y => x && y, Ew, Cw⟩ : Gate)]) by simp]
      apply yw_wval_append
      intro g hg
      rw [h3] at hg
      cases hg
      have : P0.length = pre.length + st.1.length := by rw [← hP0]; simp
      omega
    have hEw : wval x (gvals x (P0 ++ E ++ C)) Ew = decide (bitsVal x rBase t = n) := by
      rw [← hEc]
      apply yw_wval_append
      intro g hg
      rw [hEo] at hg
      cases hg
      simp; omega
    simp only [hA, hO1, hEw, hCc, ih]
    rw [yw_bitsVal_top x rBase B t ht]
    have hiff : (∃ i < n + 1, topBits B t (bitsVal x rBase B) = i ∧ bitsVal x (rBase + B) r < tau i) ↔
        (∃ i < n, topBits B t (bitsVal x rBase B) = i ∧ bitsVal x (rBase + B) r < tau i) ∨
        (topBits B t (bitsVal x rBase B) = n ∧ bitsVal x (rBase + B) r < tau n) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
        · exact Or.inl ⟨i, h', h⟩
        · subst h'; exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hiff.symm


theorem yw_simSample_correct (B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (uIn rBase : ℕ) (pre : List Gate)
    (x : ℕ → Bool) :
    wval x (gvals x (pre ++ (simSample B t r tau uIn rBase pre.length).1))
        (simSample B t r tau uIn rBase pre.length).2 =
      if bitsVal x (rBase + B) r < tau (topBits B t (bitsVal x rBase B)) then x uIn else !x uIn := by
  rw [ywsSample_eq]
  have hc := ywsSt_corr B t r tau ht rBase pre x (2 ^ t) le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := ywsSt_struct B t r tau rBase pre.length (2 ^ t)
  generalize ywsSt B t r tau rBase pre.length (2 ^ t) = st at *
  rw [← List.append_assoc, yws_wval_last' x (pre ++ st.1) _ _ (by simp)]
  have hK : topBits B t (bitsVal x rBase B) < 2 ^ t := by
    unfold topBits
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' ht]
    exact yw_bitsVal_lt x rBase B
  have hacc : decide (∃ i < 2 ^ t, topBits B t (bitsVal x rBase B) = i ∧ bitsVal x (rBase + B) r < tau i) =
      decide (bitsVal x (rBase + B) r < tau (topBits B t (bitsVal x rBase B))) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, rfl, h⟩; exact h
    · intro h; exact ⟨_, hK, rfl, h⟩
  show (!(xor (wval x (gvals x (pre ++ st.1)) st.2.2) (wval x (gvals x (pre ++ st.1)) (.inp uIn)))) = _
  rw [hc, hacc]
  simp only [wval]
  by_cases h : bitsVal x (rBase + B) r < tau (topBits B t (bitsVal x rBase B)) <;> simp [h]


/-! ### well-formedness -/

private def ywsWfG (N k : ℕ) (gs : List Gate) : Prop :=
  ∀ p (hp : p < gs.length), (gs[p]'hp).a.Below N (k + p) ∧ (gs[p]'hp).b.Below N (k + p)

private theorem ywsWfG_nil (N k : ℕ) : ywsWfG N k [] := by
  intro p hp; simp at hp

private theorem ywsWfG_cons (N k : ℕ) (G : Gate) (gs : List Gate) (ha : G.a.Below N k) (hb : G.b.Below N k)
    (h : ywsWfG N (k + 1) gs) : ywsWfG N k (G :: gs) := by
  intro p hp
  cases p with
  | zero => simpa using ⟨ha, hb⟩
  | succ p =>
    have := h p (by simpa using hp)
    have e : k + (p + 1) = k + 1 + p := by omega
    simpa [e] using this

private theorem ywsWfG_append (N k k' : ℕ) (gs hs : List Gate) (hk : k' = k + gs.length)
    (h1 : ywsWfG N k gs) (h2 : ywsWfG N k' hs) : ywsWfG N k (gs ++ hs) := by
  intro p hp
  by_cases hlt : p < gs.length
  · have := h1 p hlt
    simpa [List.getElem_append_left hlt] using this
  · have h2' := h2 (p - gs.length) (by simp at hp; omega)
    rw [List.getElem_append_right (by omega)]
    have e : k' + (p - gs.length) = k + p := by omega
    rw [e] at h2'
    exact h2'

private theorem ywsBelow_mono (N k k' : ℕ) (w : Wire) (h : w.Below N k) (hk : k ≤ k') : w.Below N k' := by
  cases w <;> simp only [Wire.Below] at * <;> omega

private theorem ywsEq_wf (i t : ℕ) (kw : ℕ → Wire) (k N : ℕ) (hN : 0 < N)
    (hkw : ∀ p < t, ∃ j < N, kw p = .inp j) : ywsWfG N k (eqGates i t kw k).1 := by
  unfold eqGates
  simp only
  apply ywsWfG_cons
  · simpa [Wire.Below] using hN
  · simpa [Wire.Below] using hN
  · intro p hp
    simp only [List.length_map, List.length_range] at hp
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨j, hj, hj'⟩ := hkw p hp
    refine ⟨?_, ?_⟩
    · split_ifs <;> simp [Wire.Below] <;> omega
    · simp [hj', Wire.Below, hj]

private theorem ywsScan_wf (τ r : ℕ) (uw : ℕ → Wire) (N : ℕ) (huw : ∀ p < r, ∃ j < N, uw p = .inp j) :
    ∀ c, c ≤ r → ∀ k eq lt, eq.Below N k → lt.Below N k → ywsWfG N k (cmpScan τ r uw c k eq lt).1 := by
  intro c
  induction c with
  | zero => intro _ k eq lt _ _; exact ywsWfG_nil _ _
  | succ c ih =>
    intro hc k eq lt he hl
    obtain ⟨j, hj, hj'⟩ := huw (r - (c + 1)) (by omega)
    simp only [cmpScan]
    split_ifs
    · apply ywsWfG_cons
      · exact he
      · simp [hj', Wire.Below, hj]
      apply ywsWfG_cons
      · exact ywsBelow_mono _ _ _ _ hl (by omega)
      · simp [Wire.Below]
      apply ywsWfG_cons
      · exact ywsBelow_mono _ _ _ _ he (by omega)
      · simp [hj', Wire.Below, hj]
      exact ih (by omega) _ _ _ (by simp [Wire.Below]) (by simp [Wire.Below])
    · apply ywsWfG_cons
      · exact he
      · simp [hj', Wire.Below, hj]
      exact ih (by omega) _ _ _ (by simp [Wire.Below]) (ywsBelow_mono _ _ _ _ hl (by omega))

private theorem ywsCmp_wf (τ r : ℕ) (uw : ℕ → Wire) (k N : ℕ) (hN : 0 < N)
    (huw : ∀ p < r, ∃ j < N, uw p = .inp j) : ywsWfG N k (cmpGates τ r uw k).1 := by
  unfold cmpGates
  split_ifs
  · apply ywsWfG_cons
    · simpa [Wire.Below] using hN
    · simpa [Wire.Below] using hN
    · exact ywsWfG_nil _ _
  · simp only
    apply ywsWfG_cons
    · simpa [Wire.Below] using hN
    · simpa [Wire.Below] using hN
    apply ywsWfG_cons
    · simpa [Wire.Below] using hN
    · simpa [Wire.Below] using hN
    exact ywsScan_wf τ r uw N huw r le_rfl _ _ _ (by simp [Wire.Below]) (by simp [Wire.Below])


private theorem ywsSt_wf (B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (rBase k N : ℕ)
    (hr : rBase + B + r ≤ N) (hN : 0 < N) (n : ℕ) (hn : n ≤ 2 ^ t) :
    ywsWfG N k (ywsSt B t r tau rBase k n).1 := by
  induction n with
  | zero =>
    simp only [ywsSt, List.range_zero, List.foldl_nil]
    apply ywsWfG_cons
    · simpa [ywsG0, Wire.Below] using hN
    · simpa [ywsG0, Wire.Below] using hN
    · exact ywsWfG_nil _ _
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := ywsSt_struct B t r tau rBase k n
    rw [ywsSt_succ, ywsStep_eq]
    generalize ywsSt B t r tau rBase k n = st at *
    simp only
    rw [h1]
    have hEw := ywsEq_wf n t (fun p => .inp (rBase + p)) (k + st.1.length) N hN
      (fun p hp => ⟨rBase + p, by omega, rfl⟩)
    have hEs := yw_eq_size n t (fun p => .inp (rBase + p)) (k + st.1.length)
    have hEo := yw_eq_out_gate n t (fun p => .inp (rBase + p)) (k + st.1.length)
    have hCw := ywsCmp_wf (tau n) r (fun p => .inp (rBase + B + p))
      (k + st.1.length + (eqGates n t (fun p => .inp (rBase + p)) (k + st.1.length)).1.length) N hN
      (fun p hp => ⟨rBase + B + p, by omega, rfl⟩)
    have hCo := yw_cmp_out_gate (tau n) r (fun p => .inp (rBase + B + p))
      (k + st.1.length + (eqGates n t (fun p => .inp (rBase + p)) (k + st.1.length)).1.length)
    generalize (eqGates n t (fun p => .inp (rBase + p)) (k + st.1.length)).1 = E at *
    generalize (eqGates n t (fun p => .inp (rBase + p)) (k + st.1.length)).2 = Ew at *
    generalize (cmpGates (tau n) r (fun p => .inp (rBase + B + p)) (k + st.1.length + E.length)).1 = C at *
    generalize (cmpGates (tau n) r (fun p => .inp (rBase + B + p)) (k + st.1.length + E.length)).2 = Cw at *
    obtain ⟨g, hg, hg1, hg2⟩ := hCo
    refine ywsWfG_append N k (k + st.1.length + E.length + C.length) _ _
      (by simp only [List.length_append]; omega) ?_ ?_
    · refine ywsWfG_append N k (k + st.1.length + E.length) _ _
        (by simp only [List.length_append]; omega) ?_ hCw
      · exact ywsWfG_append N k (k + st.1.length) _ _ rfl ih hEw
    · apply ywsWfG_cons
      · simp only [hEo, Wire.Below]; omega
      · simp only [hg, Wire.Below]; omega
      apply ywsWfG_cons
      · simp only [h3, Wire.Below]; omega
      · simp only [Wire.Below]; omega
      exact ywsWfG_nil _ _

theorem yw_simSample_wf (B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (uIn rBase k N : ℕ) (hu : uIn < N)
    (hr : rBase + B + r ≤ N) (hN : 0 < N) (p : ℕ) (hp : p < (simSample B t r tau uIn rBase k).1.length) :
    ((simSample B t r tau uIn rBase k).1[p]'hp).a.Below N (k + p) ∧
      ((simSample B t r tau uIn rBase k).1[p]'hp).b.Below N (k + p) := by
  have key : ywsWfG N k (simSample B t r tau uIn rBase k).1 := by
    rw [ywsSample_eq]
    obtain ⟨h1, h2, h3, h4⟩ := ywsSt_struct B t r tau rBase k (2 ^ t)
    have hw := ywsSt_wf B t r tau ht rBase k N hr hN (2 ^ t) le_rfl
    generalize ywsSt B t r tau rBase k (2 ^ t) = st at *
    refine ywsWfG_append N k (k + st.1.length) _ _ rfl hw ?_
    apply ywsWfG_cons
    · simp only [h3, Wire.Below]; omega
    · simpa [Wire.Below] using hu
    · exact ywsWfG_nil _ _
  exact key p hp

end GwPaper.Yw

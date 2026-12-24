-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCmpEq
import GwPaper.YxDefs

/-!
# Yx: the thinning circuit (package)

`thinCirc q K N0` (data: `N0` signs; random block of coordinate `e` at `N0 + e (q + K)`: `q` index bits, most
significant first, then `K` fair bits) has `K N0 (q + 4)` gates, `K N0` outputs, is well formed on `N0 + N0 (q + K)`
inputs, and its output `k N0 + e` (`k < K ≤ 2^q`, `e < N0`) is the sign `e` if the index of `e` equals `k`, else the
fair bit `(e, k)`. Checked by `#eval` for `N0 = 2`, `q = 2`, `K ≤ 4`, all inputs.

Proof plan.
* `yx_mux_correct`: `muxGates s x y k` appends three gates; values by the appended-gate formula
  (`gvals`, `List.foldl_append`, `yw_gvals_length`, `yw_gvals_append_getD`); the wires `s, x, y` refer to gates
  `< pre.length` (hypothesis) so their values are read in `gvals x pre` (`yw_wval_append`); `Bool` cases.
* `thinOne` = `eqGates` (`q + 1` gates, `yw_eq_size`, output `.gt (g0 + q)` by `yw_eq_out_gate`) then `muxGates` at
  `g0 + q + 1`; output `.gt (g0 + q + 3)`. Value: `yw_eq_correct` (needs `k < 2^q`: `k < K ≤ 2^q`) and
  `yx_mux_correct` with `pre' = pre ++ eqGates..`.
* `thinAll` by induction on `i`: length `i (q + 4)`, outputs `i` wires, each `.gt` below the current length; the value
  of output `i' < i` is unchanged by later gates (`yw_wval_append`); output `i' = k N0 + e` has
  `i' / N0 = k`, `i' % N0 = e` (`Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`, `Nat.mod_eq_of_lt`; `N0 > 0`
  from `e < N0`).
* `yx_thinCirc_wf`: every gate reads `.inp 0` (`0 < N0`), index wires `N0 + e (q + K) + p` (`p < q`), the sign `e`,
  the fair bit `N0 + e (q + K) + q + k` (all `< N0 + N0 (q + K)` for `e < N0`, `k < K`: `nlinarith`), or earlier gates;
  the eqGates chain reads `.gt k` / `.gt (k + p)` of its own earlier gates. Outputs are `.gt` below the size.
* `yx_thinCirc_out`: `Circ.out`, `List.getElem?` of the output list (`yx`-induction lemma above).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_new (x : ℕ → Bool) (gs : List Gate) (G : Gate) :
    wval x (gvals x (gs ++ [G])) (.gt gs.length) =
      G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b) := by
  have e : gvals x (gs ++ [G]) = gvals x gs ++ [G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b)] := by
    simp [gvals, List.foldl_append]
  rw [wval, e, List.getD_append_right _ _ _ _ (by simp [yw_gvals_length])]
  simp [yw_gvals_length]

private lemma yx_old (x : ℕ → Bool) (gs : List Gate) (G : Gate) (w : Wire)
    (hw : ∀ g, w = .gt g → g < gs.length) :
    wval x (gvals x (gs ++ [G])) w = wval x (gvals x gs) w :=
  yw_wval_append x gs [G] w hw

theorem yx_mux_correct (s x y : Wire) (pre : List Gate) (xin : ℕ → Bool)
    (hs : ∀ g, s = Wire.gt g → g < pre.length) (hx : ∀ g, x = Wire.gt g → g < pre.length)
    (hy : ∀ g, y = Wire.gt g → g < pre.length) :
    wval xin (gvals xin (pre ++ muxGates s x y pre.length)) (Wire.gt (pre.length + 2)) =
      if wval xin (gvals xin pre) s then wval xin (gvals xin pre) x else wval xin (gvals xin pre) y := by
  have e : pre ++ muxGates s x y pre.length =
      ((pre ++ [(⟨fun s x => s && x, s, x⟩ : Gate)]) ++ [⟨fun s y => !s && y, s, y⟩]) ++
        [⟨fun p q => p || q, .gt pre.length, .gt (pre.length + 1)⟩] := by
    simp [muxGates]
  rw [e]
  set G0 : Gate := ⟨fun s x => s && x, s, x⟩
  set G1 : Gate := ⟨fun s y => !s && y, s, y⟩
  have l1 : (pre ++ [G0]).length = pre.length + 1 := by simp
  have l2 : ((pre ++ [G0]) ++ [G1]).length = pre.length + 2 := by simp
  have h2 := yx_new xin ((pre ++ [G0]) ++ [G1]) ⟨fun p q => p || q, .gt pre.length, .gt (pre.length + 1)⟩
  rw [l2] at h2
  rw [h2]
  simp only []
  have a0 : wval xin (gvals xin ((pre ++ [G0]) ++ [G1])) (.gt pre.length) =
      (wval xin (gvals xin pre) s && wval xin (gvals xin pre) x) := by
    rw [yx_old xin _ _ _ (by intro g hg; cases hg; simp)]
    exact yx_new xin pre G0
  have a1 : wval xin (gvals xin ((pre ++ [G0]) ++ [G1])) (.gt (pre.length + 1)) =
      (!wval xin (gvals xin pre) s && wval xin (gvals xin pre) y) := by
    have := yx_new xin (pre ++ [G0]) G1
    rw [l1] at this
    rw [this]
    simp only [G1]
    rw [yx_old xin _ _ _ (fun g hg => by have := hs g hg; simp; omega),
        yx_old xin _ _ _ (fun g hg => by have := hy g hg; simp; omega)]
  show (wval xin (gvals xin ((pre ++ [G0]) ++ [G1])) (.gt pre.length) ||
      wval xin (gvals xin ((pre ++ [G0]) ++ [G1])) (.gt (pre.length + 1))) = _
  rw [a0, a1]
  cases wval xin (gvals xin pre) s <;> simp

private lemma yx_thinOne_val (q K N0 k e : ℕ) (pre : List Gate) (x : ℕ → Bool) (hk : k < 2 ^ q) :
    wval x (gvals x (pre ++ (thinOne q K N0 k e pre.length).1)) (thinOne q K N0 k e pre.length).2 =
      if bitsVal x (N0 + e * (q + K)) q = k then x e else x (N0 + e * (q + K) + q + k) := by
  have hE := yw_eq_size k q (fun p => Wire.inp (N0 + e * (q + K) + p)) pre.length
  have hcor := yw_eq_correct k q (N0 + e * (q + K)) hk pre x
  have hout := yw_eq_out_gate k q (fun p => Wire.inp (N0 + e * (q + K) + p)) pre.length
  set E := (eqGates k q (fun p => Wire.inp (N0 + e * (q + K) + p)) pre.length).1 with hEdef
  have hl : (pre ++ E).length = pre.length + q + 1 := by simp [hE]; omega
  have hmux := yx_mux_correct (.gt (pre.length + q)) (.inp e) (.inp (N0 + e * (q + K) + q + k))
    (pre ++ E) x (fun g hg => by cases hg; simp [hl]) (fun g hg => by cases hg)
    (fun g hg => by cases hg)
  rw [hl] at hmux
  have h2 : wval x (gvals x (pre ++ E)) (.gt (pre.length + q)) =
      decide (bitsVal x (N0 + e * (q + K)) q = k) := by
    rw [← hout]; exact hcor
  have e1 : pre ++ (thinOne q K N0 k e pre.length).1 =
      (pre ++ E) ++ muxGates (.gt (pre.length + q)) (.inp e) (.inp (N0 + e * (q + K) + q + k))
        (pre.length + q + 1) := by
    simp only [thinOne, List.append_assoc, hout]
    rfl
  rw [e1]
  have e2 : (thinOne q K N0 k e pre.length).2 = .gt (pre.length + q + 3) := rfl
  rw [e2]
  have := hmux
  simp only [h2] at this
  show wval x (gvals x ((pre ++ E) ++ _)) (.gt (pre.length + q + 1 + 2)) = _
  rw [this]
  by_cases hb : bitsVal x (N0 + e * (q + K)) q = k <;> simp [hb, wval]

private lemma yx_thinOne_length (q K N0 k e g0 : ℕ) : (thinOne q K N0 k e g0).1.length = q + 4 := by
  simp [thinOne, muxGates, yw_eq_size]

private lemma yx_thinAll_basic (q K N0 : ℕ) : ∀ i, (thinAll q K N0 i).1.length = i * (q + 4) ∧
    (thinAll q K N0 i).2.length = i ∧
      ∀ w ∈ (thinAll q K N0 i).2, ∃ g, w = .gt g ∧ g < (thinAll q K N0 i).1.length := by
  intro i
  induction i with
  | zero => simp [thinAll]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hl := yx_thinOne_length q K N0 (i / N0) (i % N0) (thinAll q K N0 i).1.length
    refine ⟨?_, ?_, ?_⟩
    · have e : (thinAll q K N0 (i + 1)).1.length =
          (thinAll q K N0 i).1.length + (thinOne q K N0 (i / N0) (i % N0) (thinAll q K N0 i).1.length).1.length := by
        simp [thinAll]
      rw [e, hl, h1]; ring
    · simp [thinAll, h2]
    · intro w hw
      simp only [thinAll, List.length_append, hl, List.mem_append, List.mem_singleton] at hw ⊢
      rcases hw with hw | hw
      · obtain ⟨g, hg, hg2⟩ := h3 w hw
        exact ⟨g, hg, by omega⟩
      · refine ⟨(thinAll q K N0 i).1.length + q + 3, ?_, by omega⟩
        rw [hw]; rfl

private lemma yx_thinAll_val (q K N0 : ℕ) (hK : K ≤ 2 ^ q) (x : ℕ → Bool) :
    ∀ i, i ≤ K * N0 → ∀ i' (_ : i' < i), ∃ w, (thinAll q K N0 i).2[i']? = some w ∧
      (∀ g, w = .gt g → g < (thinAll q K N0 i).1.length) ∧
      wval x (gvals x (thinAll q K N0 i).1) w =
        if bitsVal x (N0 + (i' % N0) * (q + K)) q = i' / N0 then x (i' % N0)
        else x (N0 + (i' % N0) * (q + K) + q + i' / N0) := by
  intro i
  induction i with
  | zero => intro _ i' h; omega
  | succ i ih =>
    intro hi i' hi'
    obtain ⟨h1, h2, h3⟩ := yx_thinAll_basic q K N0 i
    have hN : 0 < N0 := by
      rcases Nat.eq_zero_or_pos N0 with h | h
      · subst h; simp at hi
      · exact h
    have hkK : i / N0 < K := (Nat.div_lt_iff_lt_mul hN).2 (by omega)
    have hl := yx_thinOne_length q K N0 (i / N0) (i % N0) (thinAll q K N0 i).1.length
    rcases Nat.lt_or_ge i' i with hlt | hge
    · obtain ⟨w, hw1, hw2, hw3⟩ := ih (by omega) i' hlt
      refine ⟨w, ?_, ?_, ?_⟩
      · simp only [thinAll]
        rw [List.getElem?_append_left (by omega)]; exact hw1
      · intro g hg
        simp only [thinAll, List.length_append, hl]
        have := hw2 g hg; omega
      · simp only [thinAll]
        rw [yw_wval_append x _ _ w hw2, hw3]
    · have hii : i' = i := by omega
      subst hii
      refine ⟨.gt ((thinAll q K N0 i').1.length + q + 3), ?_, ?_, ?_⟩
      · simp only [thinAll]
        rw [List.getElem?_append_right (by omega)]
        simp [h2]; rfl
      · intro g hg
        simp only [thinAll, List.length_append, hl]
        cases hg; omega
      · have := yx_thinOne_val q K N0 (i' / N0) (i' % N0) (thinAll q K N0 i').1 x
          (lt_of_lt_of_le hkK hK)
        simp only [thinAll]
        exact this

private def yxGwfAt (N g0 : ℕ) (B : List Gate) : Prop :=
  ∀ j (G : Gate), B[j]? = some G → G.a.Below N (g0 + j) ∧ G.b.Below N (g0 + j)

private lemma yxGwfAt_append {N g0 : ℕ} {A B : List Gate} (hA : yxGwfAt N g0 A)
    (hB : yxGwfAt N (g0 + A.length) B) : yxGwfAt N g0 (A ++ B) := by
  intro j G hG
  rcases Nat.lt_or_ge j A.length with h | h
  · rw [List.getElem?_append_left h] at hG; exact hA j G hG
  · rw [List.getElem?_append_right h] at hG
    have := hB (j - A.length) G hG
    have e : g0 + A.length + (j - A.length) = g0 + j := by omega
    rw [e] at this; exact this

private lemma yx_thinOne_wf (q K N0 k e g0 : ℕ) (hN : 0 < N0) (hk : k < K) (he : e < N0) :
    yxGwfAt (N0 + N0 * (q + K)) g0 (thinOne q K N0 k e g0).1 := by
  have hb : ∀ p, p < q + K → N0 + e * (q + K) + p < N0 + N0 * (q + K) := by
    intro p hp
    have : (e + 1) * (q + K) ≤ N0 * (q + K) := Nat.mul_le_mul_right _ he
    nlinarith
  simp only [thinOne]
  apply yxGwfAt_append
  · intro j G hG
    rcases j with _ | p
    · simp [eqGates] at hG
      subst hG
      simp [Wire.Below]; omega
    · simp [eqGates] at hG
      obtain ⟨p', hp', hG'⟩ := hG
      rw [← hG']
      have hpp : p < q ∧ p = p' := by
        by_cases hpq : p < q
        · rw [List.getElem?_range hpq] at hp'
          exact ⟨hpq, Option.some.inj hp'⟩
        · rw [List.getElem?_eq_none (by simp; omega)] at hp'
          cases hp'
      obtain ⟨hpq, rfl⟩ := hpp
      refine ⟨?_, ?_⟩
      · by_cases h0 : p = 0 <;> simp [Wire.Below, h0]
      · have := hb p (by omega); simpa [Wire.Below] using this
  · have hE : (eqGates k q (fun p => Wire.inp (N0 + e * (q + K) + p)) g0).1.length = q + 1 :=
      yw_eq_size _ _ _ _
    rw [hE, yw_eq_out_gate]
    intro j G hG
    have h0 := hb 0 (by omega)
    have h1 := hb q (by omega)
    have h2 := hb (q + k) (by omega)
    simp only [muxGates] at hG
    rcases j with _ | _ | _ | j
    · simp at hG; subst hG; simp [Wire.Below]; omega
    · simp at hG; subst hG; simp [Wire.Below]; omega
    · simp at hG; subst hG; simp [Wire.Below]
    · simp at hG

private lemma yx_thinAll_gwf (q K N0 : ℕ) (hN : 0 < N0) :
    ∀ i, i ≤ K * N0 → yxGwfAt (N0 + N0 * (q + K)) 0 (thinAll q K N0 i).1 := by
  intro i
  induction i with
  | zero => intro _ j G hj; simp [thinAll] at hj
  | succ i ih =>
    intro hi
    have hkK : i / N0 < K := (Nat.div_lt_iff_lt_mul hN).2 (by omega)
    have hlt : i % N0 < N0 := Nat.mod_lt _ hN
    simp only [thinAll]
    apply yxGwfAt_append (ih (by omega))
    simpa using yx_thinOne_wf q K N0 (i / N0) (i % N0) (thinAll q K N0 i).1.length hN hkK hlt

theorem yx_thinCirc_size (q K N0 : ℕ) : (thinCirc q K N0).size = K * N0 * (q + 4) := by
  simp [thinCirc, Circ.size, (yx_thinAll_basic q K N0 (K * N0)).1]

theorem yx_thinCirc_outs_length (q K N0 : ℕ) : (thinCirc q K N0).outs.length = K * N0 := by
  simp [thinCirc, (yx_thinAll_basic q K N0 (K * N0)).2.1]

theorem yx_thinCirc_wf (q K N0 : ℕ) (hN : 0 < N0) : (thinCirc q K N0).WF (N0 + N0 * (q + K)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have := yx_thinAll_gwf q K N0 hN (K * N0) le_rfl p _ (List.getElem?_eq_getElem hp)
    simpa [thinCirc] using this
  · intro w hw
    obtain ⟨g, hg, hg2⟩ := (yx_thinAll_basic q K N0 (K * N0)).2.2 w hw
    subst hg
    simpa [Circ.size, thinCirc, Wire.Below] using hg2

theorem yx_thinCirc_out (q K N0 : ℕ) (hK : K ≤ 2 ^ q) (x : ℕ → Bool) (k e : ℕ) (hk : k < K) (he : e < N0) :
    (thinCirc q K N0).out x (k * N0 + e) =
      if bitsVal x (N0 + e * (q + K)) q = k then x e else x (N0 + e * (q + K) + q + k) := by
  have hN : 0 < N0 := by omega
  have hi : k * N0 + e < K * N0 := by nlinarith
  obtain ⟨w, hw1, _, hw3⟩ := yx_thinAll_val q K N0 hK x (K * N0) le_rfl (k * N0 + e) hi
  have hd : (k * N0 + e) / N0 = k := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt he]; simp
  have hm : (k * N0 + e) % N0 = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  rw [hd, hm] at hw3
  unfold Circ.out
  simp only [thinCirc]
  rw [hw1]
  exact hw3

end GwPaper.Yw

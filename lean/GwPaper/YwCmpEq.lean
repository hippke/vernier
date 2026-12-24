-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCircSubst

/-!
# Yw: comparator with a constant and equality of leading bits (package)

`cmpGates τ r uw k` computes `[U < τ]` for the `r`-bit number `U = bitsVal x base r` on the input wires
`base, ..., base + r - 1` (most significant first) with at most `3 r + 2` gates; `eqGates i t kw k` computes
`[bitsVal x base t = i]` with `t + 1` gates. Both are stated after an arbitrary prefix `pre` of gates (absolute
gate numbering: the builders are called with `k = pre.length`). Checked by `#eval` for `r ≤ 4`, `t ≤ 3`
(all `τ ≤ 2^r + 1`, all `U`, `i`, `K`).

Proof plan.
* Sizes: `yw_cmp_size`: unfold `cmpGates`; `split_ifs`; induction on the scan counter `c` with
  `(cmpScan τ r uw c k eq lt).1.length ≤ 3 c` (each step adds 3 or 1 gates). `yw_eq_size`: `List.length_cons`,
  `List.length_map`, `List.length_range`.
* Output wires: `yw_cmp_out_gate`, `yw_eq_out_gate`: unfold; induction on `c` for the scan (`lt` is either the
  initial wire `.gt (k+1)` or a gate of the scan).
* `yw_cmp_correct`: if `2^r ≤ τ` the output is the constant-true gate and `bitsVal x base r < 2^r ≤ τ`
  (`yw_bitsVal_lt`: `bitsVal x base r < 2^r`, by induction on `r` with `Finset.sum_range_succ`, weights
  `2^(r-1-p)`). Otherwise invariant of the scan after processing bits `0..p-1` (`p = r - c`):
  `eq = [bits 0..p-1 of U equal bits r-1..r-p of τ]`, `lt = [U's prefix < τ's prefix]` (prefix values
  `⌊U / 2^(r-p)⌋`, `⌊τ / 2^(r-p)⌋`; `Nat.testBit` of `τ` at `r - 1 - p` is the next bit); induction on `c`
  generalising `k`, `eq`, `lt` and the gate prefix, using `yw_wval_append` to read earlier wires after appending.
  At `c = 0`, `lt = [U < τ]` because `τ < 2^r`. Helper: `Nat.testBit_eq_decide_div_mod_eq`,
  `Nat.div_add_mod`.
* `yw_eq_correct`: gate `p` (index `k + 1 + p`) holds `[bits 0..p of the input equal bits t-1..t-1-p of i]`;
  induction on `p`; at `p = t - 1` this is `[bitsVal x base t = i]` (`Nat.eq_of_testBit_eq` on the `t`-bit
  numbers, `i < 2^t`); `t = 0`: both sides `true` (`i = 0`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma ywce_bitsVal_zero (x : ℕ → Bool) (base : ℕ) : bitsVal x base 0 = 0 := by
  simp [bitsVal]

private lemma ywce_bitsVal_succ (x : ℕ → Bool) (base r : ℕ) :
    bitsVal x base (r + 1) = 2 * bitsVal x base r + (if x (base + r) then 1 else 0) := by
  unfold bitsVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.1 hp
    have h : r - p = (r - 1 - p) + 1 := by omega
    by_cases hx : x (base + p) <;> simp [hx, h, pow_succ, mul_comm]
  · simp

theorem yw_bitsVal_lt (x : ℕ → Bool) (base r : ℕ) : bitsVal x base r < 2 ^ r := by
  induction r with
  | zero => simp [bitsVal]
  | succ r ih =>
    rw [ywce_bitsVal_succ, pow_succ]
    split_ifs <;> omega

private lemma ywce_gvals_snoc (x : ℕ → Bool) (gs : List Gate) (G : Gate) :
    gvals x (gs ++ [G]) =
      gvals x gs ++ [G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b)] := by
  simp [gvals, List.foldl_append]

private lemma ywce_new (x : ℕ → Bool) (gs : List Gate) (G : Gate) :
    wval x (gvals x (gs ++ [G])) (.gt gs.length) =
      G.f (wval x (gvals x gs) G.a) (wval x (gvals x gs) G.b) := by
  rw [wval, ywce_gvals_snoc, List.getD_append_right _ _ _ _ (by simp [yw_gvals_length])]
  simp [yw_gvals_length]

private lemma ywce_old (x : ℕ → Bool) (gs : List Gate) (G : Gate) (j : ℕ) (hj : j < gs.length) :
    wval x (gvals x (gs ++ [G])) (.gt j) = wval x (gvals x gs) (.gt j) :=
  yw_wval_append x gs [G] (.gt j) (by intro g hg; cases hg; exact hj)

private lemma ywce_scan_size (τ r : ℕ) (uw : ℕ → Wire) :
    ∀ (c k : ℕ) (e l : Wire), (cmpScan τ r uw c k e l).1.length ≤ 3 * c := by
  intro c
  induction c with
  | zero => intro k e l; simp [cmpScan]
  | succ c ih =>
    intro k e l
    simp only [cmpScan]
    split_ifs
    · have := ih (k + 3) (.gt (k + 2)) (.gt (k + 1))
      simp only [List.length_cons]; omega
    · have := ih (k + 1) (.gt k) l
      simp only [List.length_cons]; omega

theorem yw_cmp_size (τ r : ℕ) (uw : ℕ → Wire) (k : ℕ) : (cmpGates τ r uw k).1.length ≤ 3 * r + 2 := by
  unfold cmpGates
  split_ifs
  · simp
  · have := ywce_scan_size τ r uw r (k + 2) (.gt k) (.gt (k + 1))
    simp only [List.length_cons]; omega

theorem yw_eq_size (i t : ℕ) (kw : ℕ → Wire) (k : ℕ) : (eqGates i t kw k).1.length = t + 1 := by
  simp [eqGates]

private lemma ywce_scan_out (τ r : ℕ) (uw : ℕ → Wire) :
    ∀ (c k : ℕ) (e l : Wire), (cmpScan τ r uw c k e l).2 = l ∨
      ∃ g, (cmpScan τ r uw c k e l).2 = .gt g ∧ k ≤ g ∧ g < k + (cmpScan τ r uw c k e l).1.length := by
  intro c
  induction c with
  | zero => intro k e l; left; simp [cmpScan]
  | succ c ih =>
    intro k e l
    simp only [cmpScan]
    split_ifs
    · rcases ih (k + 3) (.gt (k + 2)) (.gt (k + 1)) with h | ⟨g, hg, h1, h2⟩
      · right; refine ⟨k + 1, ?_, by omega, ?_⟩
        · simpa using h
        · simp only [List.length_cons]; omega
      · right; refine ⟨g, by simpa using hg, by omega, ?_⟩
        simp only [List.length_cons]; omega
    · rcases ih (k + 1) (.gt k) l with h | ⟨g, hg, h1, h2⟩
      · left; simpa using h
      · right; refine ⟨g, by simpa using hg, by omega, ?_⟩
        simp only [List.length_cons]; omega

theorem yw_cmp_out_gate (τ r : ℕ) (uw : ℕ → Wire) (k : ℕ) :
    ∃ g, (cmpGates τ r uw k).2 = .gt g ∧ k ≤ g ∧ g < k + (cmpGates τ r uw k).1.length := by
  unfold cmpGates
  split_ifs
  · exact ⟨k, rfl, le_refl _, by simp⟩
  · rcases ywce_scan_out τ r uw r (k + 2) (.gt k) (.gt (k + 1)) with h | ⟨g, hg, h1, h2⟩
    · refine ⟨k + 1, ?_, by omega, ?_⟩
      · simpa using h
      · simp only [List.length_cons]; omega
    · refine ⟨g, by simpa using hg, by omega, ?_⟩
      simp only [List.length_cons]; omega

theorem yw_eq_out_gate (i t : ℕ) (kw : ℕ → Wire) (k : ℕ) :
    (eqGates i t kw k).2 = .gt (k + t) := by
  simp [eqGates]

/-- The gate of `eqGates` for bit `p`. -/
private def ywceF (i t : ℕ) (kw : ℕ → Wire) (k p : ℕ) : Gate :=
  ⟨fun acc v => acc && (v == Nat.testBit i (t - 1 - p)),
      (if p = 0 then .gt k else .gt (k + p)), kw p⟩

private lemma ywce_eq_unfold (i t : ℕ) (kw : ℕ → Wire) (k : ℕ) :
    (eqGates i t kw k).1 =
      (⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) :: (List.range t).map (ywceF i t kw k) := rfl

private lemma ywce_step_arith (U T : ℕ) (u : Bool) (i : ℕ) (j : ℕ)
    (hT : T = i / 2 ^ (j + 1)) :
    decide (2 * U + (if u then 1 else 0) = i / 2 ^ j) =
      (decide (U = T) && (u == Nat.testBit i j)) := by
  have h1 : T = i / 2 ^ j / 2 := by
    rw [hT, Nat.div_div_eq_div_mul, pow_succ]
  have h2 : Nat.testBit i j = decide (i / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h2]
  generalize i / 2 ^ j = T' at h1 ⊢
  subst h1
  cases u <;> by_cases ha : U = T' / 2 <;> by_cases hb : T' % 2 = 1 <;> simp [ha, hb] <;> omega

private lemma ywce_eq_inv (i t base : ℕ) (hi : i < 2 ^ t) (pre : List Gate) (x : ℕ → Bool) :
    ∀ s, s ≤ t → ∀ q ≤ s,
      (gvals x (pre ++ ((⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) ::
          (List.range s).map (ywceF i t (fun p => .inp (base + p)) pre.length)))).getD (pre.length + q) false
        = decide (bitsVal x base q = i / 2 ^ (t - q)) := by
  intro s
  induction s with
  | zero =>
    intro _ q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have h0 : (⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) = ⟨fun _ _ => true, .inp 0, .inp 0⟩ := rfl
    have := ywce_new x pre ⟨fun _ _ => true, .inp 0, .inp 0⟩
    have e : pre ++ ((⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) :: (List.range 0).map (ywceF i t (fun p => .inp (base + p)) pre.length)) = pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩] := by simp
    rw [e]
    have h3 : (gvals x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩])).getD pre.length false = true := by
      simpa [wval] using this
    simp only [Nat.add_zero]
    rw [h3, ywce_bitsVal_zero, Nat.sub_zero, Nat.div_eq_of_lt hi]
    simp
  | succ s ih =>
    intro hs q hq
    have e : pre ++ ((⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) ::
        (List.range (s + 1)).map (ywceF i t (fun p => .inp (base + p)) pre.length)) =
        (pre ++ ((⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) ::
        (List.range s).map (ywceF i t (fun p => .inp (base + p)) pre.length))) ++
          [ywceF i t (fun p => .inp (base + p)) pre.length s] := by
      simp [List.range_succ]
    rw [e]
    set Q := pre ++ ((⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate) ::
        (List.range s).map (ywceF i t (fun p => .inp (base + p)) pre.length)) with hQ
    have hQlen : Q.length = pre.length + 1 + s := by simp [hQ]; omega
    rcases Nat.lt_or_ge q (s + 1) with hlt | hge
    · have hq' : q ≤ s := by omega
      have := yw_gvals_append_getD x Q [ywceF i t (fun p => .inp (base + p)) pre.length s]
        (pre.length + q) (by omega)
      rw [this]
      exact ih (by omega) q hq'
    · have hqs : q = s + 1 := by omega
      subst hqs
      have hidx : pre.length + (s + 1) = Q.length := by omega
      have hnew := ywce_new x Q (ywceF i t (fun p => .inp (base + p)) pre.length s)
      have hget : (gvals x (Q ++ [ywceF i t (fun p => .inp (base + p)) pre.length s])).getD
          (pre.length + (s + 1)) false = wval x (gvals x (Q ++ [ywceF i t (fun p => .inp (base + p)) pre.length s])) (.gt Q.length) := by
        rw [hidx]; rfl
      rw [hget, hnew]
      have hacc : wval x (gvals x Q) (ywceF i t (fun p => .inp (base + p)) pre.length s).a
          = decide (bitsVal x base s = i / 2 ^ (t - s)) := by
        have : (ywceF i t (fun p => .inp (base + p)) pre.length s).a = .gt (pre.length + s) := by
          unfold ywceF; split_ifs with h
          · subst h; rfl
          · rfl
        rw [this]
        simpa [wval] using ih (by omega) s le_rfl
      have hv : wval x (gvals x Q) (ywceF i t (fun p => .inp (base + p)) pre.length s).b = x (base + s) := rfl
      simp only [ywceF] at hacc hv ⊢
      rw [hacc, hv]
      rw [ywce_bitsVal_succ]
      have hts : t - s = (t - 1 - s) + 1 := by omega
      have := ywce_step_arith (bitsVal x base s) (i / 2 ^ (t - s)) (x (base + s)) i (t - 1 - s)
        (by rw [hts])
      have hts' : t - (s + 1) = t - 1 - s := by omega
      rw [hts', this]

theorem yw_eq_correct (i t base : ℕ) (hi : i < 2 ^ t) (pre : List Gate) (x : ℕ → Bool) :
    wval x (gvals x (pre ++ (eqGates i t (fun p => .inp (base + p)) pre.length).1))
        (eqGates i t (fun p => .inp (base + p)) pre.length).2 = decide (bitsVal x base t = i) := by
  rw [yw_eq_out_gate, ywce_eq_unfold]
  have := ywce_eq_inv i t base hi pre x t le_rfl t le_rfl
  simpa [wval] using this

private def ywceWf (n : ℕ) (w : Wire) : Prop := ∀ g, w = .gt g → g < n

private lemma ywce_wf_mono {n m : ℕ} {w : Wire} (h : ywceWf n w) (hnm : n ≤ m) : ywceWf m w :=
  fun g hg => lt_of_lt_of_le (h g hg) hnm

private lemma ywce_wval_snoc (x : ℕ → Bool) (gs : List Gate) (G : Gate) (w : Wire)
    (hw : ywceWf gs.length w) :
    wval x (gvals x (gs ++ [G])) w = wval x (gvals x gs) w :=
  yw_wval_append x gs [G] w hw

private lemma ywce_step_cmp1 (U T : ℕ) (u : Bool) (hb : T % 2 = 1)
    (E L : Bool) (hE : E = true ↔ U = T / 2) (hL : L = true ↔ U < T / 2) :
    ((E && u) = true ↔ 2 * U + (if u then 1 else 0) = T) ∧
    ((L || (E && !u)) = true ↔ 2 * U + (if u then 1 else 0) < T) := by
  cases u <;> cases E <;> cases L <;> simp at hE hL ⊢ <;> omega

private lemma ywce_step_cmp0 (U T : ℕ) (u : Bool) (hb : ¬ T % 2 = 1)
    (E L : Bool) (hE : E = true ↔ U = T / 2) (hL : L = true ↔ U < T / 2) :
    ((E && !u) = true ↔ 2 * U + (if u then 1 else 0) = T) ∧
    (L = true ↔ 2 * U + (if u then 1 else 0) < T) := by
  cases u <;> cases E <;> cases L <;> simp at hE hL ⊢ <;> omega

private lemma ywce_scan_correct (τ r base : ℕ) (x : ℕ → Bool) :
    ∀ (c p : ℕ) (P : List Gate) (e l : Wire), p + c = r → ywceWf P.length e → ywceWf P.length l →
      (wval x (gvals x P) e = true ↔ bitsVal x base p = τ / 2 ^ (r - p)) →
      (wval x (gvals x P) l = true ↔ bitsVal x base p < τ / 2 ^ (r - p)) →
      (wval x (gvals x (P ++ (cmpScan τ r (fun q => .inp (base + q)) c P.length e l).1))
          (cmpScan τ r (fun q => .inp (base + q)) c P.length e l).2 = true ↔ bitsVal x base r < τ) := by
  intro c
  induction c with
  | zero =>
    intro p P e l hp _ _ _ hl
    have : p = r := by omega
    subst this
    simp only [cmpScan, List.append_nil, Nat.sub_self, pow_zero, Nat.div_one] at hl ⊢
    exact hl
  | succ c ih =>
    intro p P e l hp he hl hE hL
    have hpr : r - (c + 1) = p := by omega
    have hsub : r - 1 - p = r - (p + 1) := by omega
    have hpow : τ / 2 ^ (r - p) = τ / 2 ^ (r - (p + 1)) / 2 := by
      have : r - p = (r - (p + 1)) + 1 := by omega
      rw [this, Nat.div_div_eq_div_mul, pow_succ]
    have hbit : Nat.testBit τ (r - 1 - p) = true ↔ τ / 2 ^ (r - (p + 1)) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hsub]; simp
    have hbit' : Nat.testBit τ (r - 1 - p) = false ↔ ¬ τ / 2 ^ (r - (p + 1)) % 2 = 1 := by
      rw [← hbit]; cases Nat.testBit τ (r - 1 - p) <;> simp
    simp only [cmpScan, hpr]
    set T := τ / 2 ^ (r - (p + 1)) with hT
    set u := x (base + p) with hu
    have hE' : wval x (gvals x P) e = true ↔ bitsVal x base p = T / 2 := by rw [hE, hpow]
    have hL' : wval x (gvals x P) l = true ↔ bitsVal x base p < T / 2 := by rw [hL, hpow]
    split_ifs with hb
    · dsimp only
      have hb' := hbit.1 hb
      have hs := ywce_step_cmp1 (bitsVal x base p) T u hb' _ _ hE' hL'
      set g1 : Gate := ⟨fun e u => e && !u, e, .inp (base + p)⟩ with hg1
      set g2 : Gate := ⟨fun l v => l || v, l, .gt P.length⟩ with hg2
      set g3 : Gate := ⟨fun e u => e && u, e, .inp (base + p)⟩ with hg3
      have hl1 : (P ++ [g1]).length = P.length + 1 := by simp
      have hl2 : (P ++ [g1] ++ [g2]).length = P.length + 2 := by simp
      have hl3 : (P ++ [g1] ++ [g2] ++ [g3]).length = P.length + 3 := by simp
      have hv1 : wval x (gvals x (P ++ [g1])) (.gt P.length) =
          (wval x (gvals x P) e && !u) := ywce_new x P g1
      have hv2 : wval x (gvals x (P ++ [g1] ++ [g2])) (.gt (P.length + 1)) =
          (wval x (gvals x P) l || (wval x (gvals x P) e && !u)) := by
        have h := ywce_new x (P ++ [g1]) g2
        rw [hl1] at h
        rw [h]
        show (wval x (gvals x (P ++ [g1])) l || wval x (gvals x (P ++ [g1])) (.gt P.length)) = _
        rw [hv1, ywce_wval_snoc x P g1 l hl]
      have hv3 : wval x (gvals x (P ++ [g1] ++ [g2] ++ [g3])) (.gt (P.length + 2)) =
          (wval x (gvals x P) e && u) := by
        have h := ywce_new x (P ++ [g1] ++ [g2]) g3
        rw [hl2] at h
        rw [h]
        show (wval x (gvals x (P ++ [g1] ++ [g2])) e && x (base + p)) = _
        rw [ywce_wval_snoc x _ g2 e (by rw [hl1]; exact ywce_wf_mono he (by omega)),
          ywce_wval_snoc x _ g1 e he]
      have hv2' : wval x (gvals x (P ++ [g1] ++ [g2] ++ [g3])) (.gt (P.length + 1)) =
          (wval x (gvals x P) l || (wval x (gvals x P) e && !u)) := by
        rw [ywce_wval_snoc x _ g3 _ (by intro g hg; cases hg; rw [hl2]; omega)]
        exact hv2
      have key := ih (p + 1) (P ++ [g1] ++ [g2] ++ [g3]) (.gt (P.length + 2)) (.gt (P.length + 1))
        (by omega) (by intro g hg; cases hg; rw [hl3]; omega) (by intro g hg; cases hg; rw [hl3]; omega)
        (by rw [hv3, ywce_bitsVal_succ]
            have : r - (p + 1) = r - (p + 1) := rfl
            exact hs.1.trans (by rw [hT])) 
        (by rw [hv2', ywce_bitsVal_succ]
            exact hs.2.trans (by rw [hT]))
      rw [hl3] at key
      have e : P ++ (g1 :: g2 :: g3 :: (cmpScan τ r (fun q => Wire.inp (base + q)) c (P.length + 3) (Wire.gt (P.length + 2)) (Wire.gt (P.length + 1))).1) = (P ++ [g1] ++ [g2] ++ [g3]) ++ (cmpScan τ r (fun q => Wire.inp (base + q)) c (P.length + 3) (Wire.gt (P.length + 2)) (Wire.gt (P.length + 1))).1 := by simp
      rw [e]
      exact key
    · dsimp only
      have hb' : ¬ T % 2 = 1 := fun h => hb (hbit.2 h)
      have hs := ywce_step_cmp0 (bitsVal x base p) T u hb' _ _ hE' hL'
      set g1 : Gate := ⟨fun e u => e && !u, e, .inp (base + p)⟩ with hg1
      have hl1 : (P ++ [g1]).length = P.length + 1 := by simp
      have hv1 : wval x (gvals x (P ++ [g1])) (.gt P.length) =
          (wval x (gvals x P) e && !u) := ywce_new x P g1
      have hlv : wval x (gvals x (P ++ [g1])) l = wval x (gvals x P) l := ywce_wval_snoc x P g1 l hl
      have key := ih (p + 1) (P ++ [g1]) (.gt P.length) l
        (by omega) (by intro g hg; cases hg; rw [hl1]; omega)
        (by rw [hl1]; exact ywce_wf_mono hl (by omega))
        (by rw [hv1, ywce_bitsVal_succ]
            exact hs.1.trans (by rw [hT]))
        (by rw [hlv, ywce_bitsVal_succ]
            exact hs.2.trans (by rw [hT]))
      rw [hl1] at key
      have e : P ++ (g1 :: (cmpScan τ r (fun q => Wire.inp (base + q)) c (P.length + 1) (Wire.gt P.length) l).1) = (P ++ [g1]) ++ (cmpScan τ r (fun q => Wire.inp (base + q)) c (P.length + 1) (Wire.gt P.length) l).1 := by simp
      rw [e]
      exact key
  
theorem yw_cmp_correct (τ r base : ℕ) (pre : List Gate) (x : ℕ → Bool) :
    wval x (gvals x (pre ++ (cmpGates τ r (fun p => .inp (base + p)) pre.length).1))
        (cmpGates τ r (fun p => .inp (base + p)) pre.length).2 = decide (bitsVal x base r < τ) := by
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_eq]
  unfold cmpGates
  split_ifs with h
  · have := ywce_new x pre ⟨fun _ _ => true, .inp 0, .inp 0⟩
    have e : pre ++ [(⟨fun _ _ => true, .inp 0, .inp 0⟩ : Gate)] =
        pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩] := rfl
    have h3 : wval x (gvals x (pre ++ [⟨fun _ _ => true, .inp 0, .inp 0⟩])) (.gt pre.length) = true := this
    rw [h3]
    have := yw_bitsVal_lt x base r
    constructor <;> intro _ <;> first | rfl | omega
  · set g0 : Gate := ⟨fun _ _ => true, .inp 0, .inp 0⟩ with hg0
    set g1 : Gate := ⟨fun _ _ => false, .inp 0, .inp 0⟩ with hg1
    have hl1 : (pre ++ [g0]).length = pre.length + 1 := by simp
    have hl2 : (pre ++ [g0] ++ [g1]).length = pre.length + 2 := by simp
    have hv0 : wval x (gvals x (pre ++ [g0] ++ [g1])) (.gt pre.length) = true := by
      rw [ywce_wval_snoc x _ g1 _ (by intro g hg; cases hg; rw [hl1]; omega)]
      exact ywce_new x pre g0
    have hv1 : wval x (gvals x (pre ++ [g0] ++ [g1])) (.gt (pre.length + 1)) = false := by
      have h2 := ywce_new x (pre ++ [g0]) g1
      rw [hl1] at h2
      exact h2
    have hlt : τ < 2 ^ r := by omega
    have hdiv : τ / 2 ^ (r - 0) = 0 := Nat.div_eq_of_lt (by simpa using hlt)
    have key := ywce_scan_correct τ r base x r 0 (pre ++ [g0] ++ [g1]) (.gt pre.length) (.gt (pre.length + 1))
      (by omega) (by intro g hg; cases hg; rw [hl2]; omega) (by intro g hg; cases hg; rw [hl2]; omega)
      (by rw [hv0, ywce_bitsVal_zero, hdiv]; simp) (by rw [hv1, ywce_bitsVal_zero, hdiv]; simp)
    rw [hl2] at key
    have e : pre ++ (g0 :: g1 :: (cmpScan τ r (fun q => Wire.inp (base + q)) r (pre.length + 2) (Wire.gt pre.length) (Wire.gt (pre.length + 1))).1) = (pre ++ [g0] ++ [g1]) ++ (cmpScan τ r (fun q => Wire.inp (base + q)) r (pre.length + 2) (Wire.gt pre.length) (Wire.gt (pre.length + 1))).1 := by simp
    rw [e]
    exact key

end GwPaper.Yw

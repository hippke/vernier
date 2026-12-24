-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCmpEq

/-!
# Yw: the sign-rotation circuit (package)

`rotPair τp τk r fc fs l rb k` computes `rotOne` on the pair of inputs `2l`, `2l+1` with the random numbers read
from the block at `rb` (`S`, `K₀`, `K₁` of `r` bits, then two fair bits), size `≤ rotCost r = 9 r + 22`;
`rotCirc m δ ρ₀ r` does this for all `n` pairs (random block of pair `l` at `2n + l (3 r + 2)`), size
`≤ n · rotCost r`, `2n` outputs. Checked by `#eval` (`r = 2`, all constants and inputs).

Proof plan. `yw_rotPair_size`: three `yw_cmp_size` + 4 + 4·3 gates. `yw_rotPair_correct`: `yw_cmp_correct` three
times (bases `rb`, `rb + r`, `rb + 2r`; `bitsVal % 2^r = bitsVal` by `yw_bitsVal_lt`), then the literal and
multiplexer gates evaluate by `simp [gvals, wval, muxGates, List.foldl_append]` after locating the gate
indices (`yw_gvals_append_getD`, `yw_gvals_length`); compare with `rotOne` by `cases` on the Booleans.
`rotCirc`: induction on `l` in `rotAll` as for `simAll` (YwSimCirc).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private theorem ywrc_gate_val (x : ℕ → Bool) (P Q : List Gate) (G : Gate)
    (ha : ∀ g, G.a = .gt g → g < P.length) (hb : ∀ g, G.b = .gt g → g < P.length) :
    (gvals x (P ++ G :: Q)).getD P.length false =
      G.f (wval x (gvals x (P ++ G :: Q)) G.a) (wval x (gvals x (P ++ G :: Q)) G.b) := by
  have e1 : P ++ G :: Q = (P ++ [G]) ++ Q := by simp
  have h1 := yw_gvals_append_getD x (P ++ [G]) Q P.length (by simp)
  have h2 : gvals x (P ++ [G]) = gvals x P ++ [G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b)] := by
    unfold gvals
    rw [List.foldl_append]
    rfl
  rw [e1, h1, h2]
  have h3 : (gvals x P).length = P.length := yw_gvals_length x P
  have h4 : (gvals x P ++ [G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b)]).getD P.length false =
      G.f (wval x (gvals x P) G.a) (wval x (gvals x P) G.b) := by
    rw [← h3]
    simp
  rw [h4, ← e1, yw_wval_append x P (G :: Q) _ ha, yw_wval_append x P (G :: Q) _ hb]

/-- Gate `j` of a block `L` appended after `A`. -/
private theorem ywrc_gate_at (x : ℕ → Bool) (A L : List Gate) (j : ℕ) (hj : j < L.length)
    (ha : ∀ g, (L[j]'hj).a = .gt g → g < A.length + j) (hb : ∀ g, (L[j]'hj).b = .gt g → g < A.length + j) :
    (gvals x (A ++ L)).getD (A.length + j) false =
      (L[j]'hj).f (wval x (gvals x (A ++ L)) (L[j]'hj).a) (wval x (gvals x (A ++ L)) (L[j]'hj).b) := by
  have e : A ++ L = (A ++ L.take j) ++ L[j]'hj :: L.drop (j + 1) := by
    simp [List.append_assoc]
  have hl : (A ++ L.take j).length = A.length + j := by
    simp [List.length_take]; omega
  have := ywrc_gate_val x (A ++ L.take j) (L.drop (j + 1)) (L[j]'hj) (by rw [hl]; exact ha) (by rw [hl]; exact hb)
  rw [hl] at this
  rw [e]
  exact this

theorem yw_rotPair_size (τp τk r : ℕ) (fc fs : Bool) (l rb k : ℕ) :
    (rotPair τp τk r fc fs l rb k).1.length ≤ rotCost r := by
  have h1 := yw_cmp_size τp r (fun p => .inp (rb + p)) k
  have h2 := yw_cmp_size τk r (fun p => .inp (rb + r + p)) (k + (cmpGates τp r (fun p => .inp (rb + p)) k).1.length)
  have h3 := yw_cmp_size τk r (fun p => .inp (rb + 2 * r + p)) (k + (cmpGates τp r (fun p => .inp (rb + p)) k).1.length +
    (cmpGates τk r (fun p => .inp (rb + r + p)) (k + (cmpGates τp r (fun p => .inp (rb + p)) k).1.length)).1.length)
  unfold rotPair rotCost
  simp only [List.length_append, muxGates, List.length_cons, List.length_nil]
  omega

/-- The literal and multiplexer gates of `rotPair`, as an explicit list. -/
private def ywrc_tail (fc fs : Bool) (l rb r : ℕ) (wS w0 w1 : Wire) (k3 : ℕ) : List Gate :=
  [⟨fun u _ => xor u fc, .inp (2 * l), .inp (2 * l)⟩,
    ⟨fun u _ => xor u (!fs), .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fc, .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fs, .inp (2 * l), .inp (2 * l)⟩,
    ⟨fun s x => s && x, wS, .gt k3⟩, ⟨fun s y => !s && y, wS, .gt (k3 + 1)⟩,
    ⟨fun p q => p || q, .gt (k3 + 4), .gt (k3 + 5)⟩,
    ⟨fun s x => s && x, wS, .gt (k3 + 2)⟩, ⟨fun s y => !s && y, wS, .gt (k3 + 3)⟩,
    ⟨fun p q => p || q, .gt (k3 + 7), .gt (k3 + 8)⟩,
    ⟨fun s x => s && x, w0, .gt (k3 + 6)⟩, ⟨fun s y => !s && y, w0, .inp (rb + 3 * r)⟩,
    ⟨fun p q => p || q, .gt (k3 + 10), .gt (k3 + 11)⟩,
    ⟨fun s x => s && x, w1, .gt (k3 + 9)⟩, ⟨fun s y => !s && y, w1, .inp (rb + 3 * r + 1)⟩,
    ⟨fun p q => p || q, .gt (k3 + 13), .gt (k3 + 14)⟩]

private theorem ywrc_tail_len (fc fs : Bool) (l rb r : ℕ) (wS w0 w1 : Wire) (k3 : ℕ) :
    (ywrc_tail fc fs l rb r wS w0 w1 k3).length = 16 := rfl

private theorem ywrc_tail_eq (fc fs : Bool) (l rb r : ℕ) (wS w0 w1 : Wire) (k3 : ℕ) :
    ([⟨fun u _ => xor u fc, .inp (2 * l), .inp (2 * l)⟩,
    ⟨fun u _ => xor u (!fs), .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fc, .inp (2 * l + 1), .inp (2 * l + 1)⟩,
    ⟨fun u _ => xor u fs, .inp (2 * l), .inp (2 * l)⟩] : List Gate) ++
      muxGates wS (.gt k3) (.gt (k3 + 1)) (k3 + 4) ++ muxGates wS (.gt (k3 + 2)) (.gt (k3 + 3)) (k3 + 7) ++
      muxGates w0 (.gt (k3 + 6)) (.inp (rb + 3 * r)) (k3 + 10) ++
      muxGates w1 (.gt (k3 + 9)) (.inp (rb + 3 * r + 1)) (k3 + 13) =
    ywrc_tail fc fs l rb r wS w0 w1 k3 := rfl

private theorem ywrc_tail_val (x : ℕ → Bool) (fc fs : Bool) (l rb r : ℕ) (A : List Gate) (k3 : ℕ) (hk : A.length = k3) (wS w0 w1 : Wire)
    (bS b0 b1 : Bool) (hS : ∀ g, wS = .gt g → g < k3) (h0 : ∀ g, w0 = .gt g → g < k3)
    (h1 : ∀ g, w1 = .gt g → g < k3)
    (vS : wval x (gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3)) wS = bS)
    (v0 : wval x (gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3)) w0 = b0)
    (v1 : wval x (gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3)) w1 = b1) :
    ((gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3)).getD (k3 + 12) false,
      (gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3)).getD (k3 + 15) false) =
    (if b0 then (if bS then xor (x (2 * l)) fc else xor (x (2 * l + 1)) (!fs)) else x (rb + 3 * r),
      if b1 then (if bS then xor (x (2 * l + 1)) fc else xor (x (2 * l)) fs) else x (rb + 3 * r + 1)) := by
  subst hk
  set k3 := A.length with hk3
  set V := gvals x (A ++ ywrc_tail fc fs l rb r wS w0 w1 k3) with hV
  have gate : ∀ (j : ℕ) (G : Gate), (ywrc_tail fc fs l rb r wS w0 w1 k3)[j]? = some G →
      (∀ g, G.a = .gt g → g < k3 + j) → (∀ g, G.b = .gt g → g < k3 + j) →
      V.getD (k3 + j) false = G.f (wval x V G.a) (wval x V G.b) := by
    intro j G hG ha hb
    obtain ⟨hj, hjG⟩ := List.getElem?_eq_some_iff.1 hG
    subst hjG
    exact ywrc_gate_at x A _ j hj ha hb
  have g0 := gate 0 _ rfl (by simp) (by simp)
  have g1 := gate 1 _ rfl (by simp) (by simp)
  have g2 := gate 2 _ rfl (by simp) (by simp)
  have g3 := gate 3 _ rfl (by simp) (by simp)
  have g4 := gate 4 _ rfl (by intro g hg; have := hS g hg; omega) (by simp)
  have g5 := gate 5 _ rfl (by intro g hg; have := hS g hg; omega) (by simp)
  have g6 := gate 6 _ rfl (by simp) (by simp)
  have g7 := gate 7 _ rfl (by intro g hg; have := hS g hg; omega) (by simp)
  have g8 := gate 8 _ rfl (by intro g hg; have := hS g hg; omega) (by simp)
  have g9 := gate 9 _ rfl (by simp) (by simp)
  have g10 := gate 10 _ rfl (by intro g hg; have := h0 g hg; omega) (by simp)
  have g11 := gate 11 _ rfl (by intro g hg; have := h0 g hg; omega) (by simp)
  have g12 := gate 12 _ rfl (by simp) (by simp)
  have g13 := gate 13 _ rfl (by intro g hg; have := h1 g hg; omega) (by simp)
  have g14 := gate 14 _ rfl (by intro g hg; have := h1 g hg; omega) (by simp)
  have g15 := gate 15 _ rfl (by simp) (by simp)
  simp only [wval.eq_1, wval.eq_2] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15
  rw [vS] at g4 g5 g7 g8
  rw [v0] at g10 g11
  rw [v1] at g13 g14
  simp only [Nat.add_zero] at g0
  simp only [g12, g15, g10, g11, g6, g4, g5, g13, g14, g9, g7, g8, g0, g1, g2, g3]
  cases bS <;> cases b0 <;> cases b1 <;> simp

theorem yw_rotPair_correct (τp τk r : ℕ) (fc fs : Bool) (l rb : ℕ) (pre : List Gate) (x : ℕ → Bool) :
    (wval x (gvals x (pre ++ (rotPair τp τk r fc fs l rb pre.length).1))
        (rotPair τp τk r fc fs l rb pre.length).2.1,
      wval x (gvals x (pre ++ (rotPair τp τk r fc fs l rb pre.length).1))
        (rotPair τp τk r fc fs l rb pre.length).2.2) =
      rotOne τp τk fc fs (x (2 * l), x (2 * l + 1)) (r := r)
        (⟨bitsVal x rb r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩,
          ⟨bitsVal x (rb + r) r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩,
          ⟨bitsVal x (rb + 2 * r) r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩, x (rb + 3 * r), x (rb + 3 * r + 1)) := by
  unfold rotPair
  dsimp only
  set cS := cmpGates τp r (fun p => Wire.inp (rb + p)) pre.length with hcS
  set c0 := cmpGates τk r (fun p => Wire.inp (rb + r + p)) (pre.length + cS.1.length) with hc0
  set c1 := cmpGates τk r (fun p => Wire.inp (rb + 2 * r + p))
    (pre.length + cS.1.length + c0.1.length) with hc1
  set k3 := pre.length + cS.1.length + c0.1.length + c1.1.length with hk3
  have hS := yw_cmp_correct τp r rb pre x
  have hSg : ∃ g, cS.2 = Wire.gt g ∧ pre.length ≤ g ∧ g < pre.length + cS.1.length :=
    yw_cmp_out_gate τp r (fun p => Wire.inp (rb + p)) pre.length
  have h0 := yw_cmp_correct τk r (rb + r) (pre ++ cS.1) x
  have h0g : ∃ g, c0.2 = Wire.gt g ∧ pre.length + cS.1.length ≤ g ∧ g < pre.length + cS.1.length + c0.1.length :=
    yw_cmp_out_gate τk r (fun p => Wire.inp (rb + r + p)) (pre.length + cS.1.length)
  have h1 := yw_cmp_correct τk r (rb + 2 * r) (pre ++ cS.1 ++ c0.1) x
  have h1g : ∃ g, c1.2 = Wire.gt g ∧ pre.length + cS.1.length + c0.1.length ≤ g ∧
      g < pre.length + cS.1.length + c0.1.length + c1.1.length :=
    yw_cmp_out_gate τk r (fun p => Wire.inp (rb + 2 * r + p)) (pre.length + cS.1.length + c0.1.length)
  simp only [List.length_append] at h0 h1
  have eq1 : ∀ T : List Gate, pre ++ (cS.1 ++ (c0.1 ++ (c1.1 ++ T))) = (pre ++ cS.1 ++ c0.1 ++ c1.1) ++ T := by
    intro T; simp [List.append_assoc]
  have eqT := ywrc_tail_eq fc fs l rb r cS.2 c0.2 c1.2 k3
  simp only [List.append_assoc] at eqT ⊢
  rw [eqT, eq1]
  have hA : (pre ++ cS.1 ++ c0.1 ++ c1.1).length = k3 := by rw [hk3]; simp only [List.length_append]
  set T := ywrc_tail fc fs l rb r cS.2 c0.2 c1.2 k3 with hT
  obtain ⟨gS, hgS, hS1, hS2⟩ := hSg
  obtain ⟨g0, hg0, h01, h02⟩ := h0g
  obtain ⟨g1, hg1, h11, h12⟩ := h1g
  have vS : wval x (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)) cS.2 = decide (bitsVal x rb r < τp) := by
    rw [show pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T = (pre ++ cS.1) ++ (c0.1 ++ (c1.1 ++ T)) by simp [List.append_assoc],
      yw_wval_append _ _ _ _ (by intro g hg; rw [hgS] at hg; cases hg; simp; omega), hS]
  have v0 : wval x (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)) c0.2 = decide (bitsVal x (rb + r) r < τk) := by
    rw [show pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T = (pre ++ cS.1 ++ c0.1) ++ (c1.1 ++ T) by simp [List.append_assoc],
      yw_wval_append _ _ _ _ (by intro g hg; rw [hg0] at hg; cases hg; simp; omega), h0]
  have v1 : wval x (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)) c1.2 = decide (bitsVal x (rb + 2 * r) r < τk) := by
    rw [show pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T = (pre ++ cS.1 ++ c0.1 ++ c1.1) ++ T by simp [List.append_assoc],
      yw_wval_append _ _ _ _ (by intro g hg; rw [hg1] at hg; cases hg; simp; omega), h1]
  have key := ywrc_tail_val x fc fs l rb r (pre ++ cS.1 ++ c0.1 ++ c1.1) k3 hA cS.2 c0.2 c1.2 _ _ _
    (by intro g hg; rw [hgS] at hg; cases hg; omega) (by intro g hg; rw [hg0] at hg; cases hg; omega)
    (by intro g hg; rw [hg1] at hg; cases hg; omega) vS v0 v1
  have e12 : wval x (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)) (.gt (k3 + 12)) =
      (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)).getD (k3 + 12) false := rfl
  have e15 : wval x (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)) (.gt (k3 + 15)) =
      (gvals x (pre ++ cS.1 ++ c0.1 ++ c1.1 ++ T)).getD (k3 + 15) false := rfl
  rw [e12, e15, key]
  simp only [rotOne, Nat.mod_eq_of_lt (yw_bitsVal_lt x rb r), Nat.mod_eq_of_lt (yw_bitsVal_lt x (rb + r) r),
    Nat.mod_eq_of_lt (yw_bitsVal_lt x (rb + 2 * r) r), decide_eq_true_eq]

/-! ### Well-formedness and the whole circuit -/

private def ywrc_wfl (N : ℕ) : ℕ → List Gate → Prop
  | _, [] => True
  | k, G :: gs => G.a.Below N k ∧ G.b.Below N k ∧ ywrc_wfl N (k + 1) gs

private theorem ywrc_below_mono (N k k' : ℕ) (hk : k ≤ k') (w : Wire) (h : w.Below N k) : w.Below N k' := by
  cases w with
  | inp i => exact h
  | gt g => simp only [Wire.Below] at h ⊢; omega

private theorem ywrc_wfl_append (N : ℕ) (gs hs : List Gate) :
    ∀ k, ywrc_wfl N k (gs ++ hs) ↔ ywrc_wfl N k gs ∧ ywrc_wfl N (k + gs.length) hs := by
  induction gs with
  | nil => intro k; simp [ywrc_wfl]
  | cons G gs ih =>
    intro k
    simp only [List.cons_append, ywrc_wfl, ih, List.length_cons]
    have : k + 1 + gs.length = k + (gs.length + 1) := by omega
    rw [this]
    tauto

private theorem ywrc_wfl_get (N : ℕ) (gs : List Gate) :
    ∀ k, ywrc_wfl N k gs → ∀ p (hp : p < gs.length), (gs[p]'hp).a.Below N (k + p) ∧ (gs[p]'hp).b.Below N (k + p) := by
  induction gs with
  | nil => intro k _ p hp; simp at hp
  | cons G gs ih =>
    intro k h p hp
    obtain ⟨h1, h2, h3⟩ := h
    cases p with
    | zero => simpa using ⟨h1, h2⟩
    | succ p =>
      have := ih (k + 1) h3 p (by simpa using hp)
      simp only [List.getElem_cons_succ]
      have e : k + 1 + p = k + (p + 1) := by omega
      rwa [e] at this

private theorem ywrc_scan_wf (τ r : ℕ) (uw : ℕ → Wire) (N : ℕ) (huw : ∀ p, p < r → ∃ i, uw p = .inp i ∧ i < N) :
    ∀ c, c ≤ r → ∀ k eq lt, eq.Below N k → lt.Below N k →
      ywrc_wfl N k (cmpScan τ r uw c k eq lt).1 ∧
        (cmpScan τ r uw c k eq lt).2.Below N (k + (cmpScan τ r uw c k eq lt).1.length) := by
  intro c
  induction c with
  | zero =>
    intro _ k eq lt _ hl
    simpa [cmpScan, ywrc_wfl] using hl
  | succ c ih =>
    intro hc k eq lt he hl
    obtain ⟨i, hi, hiN⟩ := huw (r - (c + 1)) (by omega)
    have hb : ∀ k', (uw (r - (c + 1))).Below N k' := by intro k'; rw [hi]; exact hiN
    unfold cmpScan
    split_ifs
    · dsimp only
      have := ih (by omega) (k + 3) (.gt (k + 2)) (.gt (k + 1)) (by simp [Wire.Below]) (by simp [Wire.Below])
      refine ⟨?_, ?_⟩
      · simp only [ywrc_wfl]
        refine ⟨he, hb _, ywrc_below_mono N k (k + 1) (by omega) _ hl, (by show k < k + 1; omega),
          ywrc_below_mono N k (k + 2) (by omega) _ he, hb _, this.1⟩
      · have e : ∀ L, k + (L + 1 + 1 + 1) = k + 3 + L := fun L => by omega
        rw [List.length_cons, List.length_cons, List.length_cons, e]
        exact this.2
    · dsimp only
      have := ih (by omega) (k + 1) (.gt k) lt (by simp [Wire.Below]) (ywrc_below_mono N k (k + 1) (by omega) _ hl)
      refine ⟨?_, ?_⟩
      · simp only [ywrc_wfl]
        exact ⟨he, hb _, this.1⟩
      · have e : ∀ L, k + (L + 1) = k + 1 + L := fun L => by omega
        rw [List.length_cons, e]
        exact this.2

private theorem ywrc_cmp_wf (τ r : ℕ) (uw : ℕ → Wire) (N : ℕ) (hN : 0 < N)
    (huw : ∀ p, p < r → ∃ i, uw p = .inp i ∧ i < N) (k : ℕ) :
    ywrc_wfl N k (cmpGates τ r uw k).1 ∧ (cmpGates τ r uw k).2.Below N (k + (cmpGates τ r uw k).1.length) := by
  unfold cmpGates
  split_ifs
  · refine ⟨?_, ?_⟩
    · simp only [ywrc_wfl]
      exact ⟨hN, hN, trivial⟩
    · show k < k + 1
      omega
  · have := ywrc_scan_wf τ r uw N huw r le_rfl (k + 2) (.gt k) (.gt (k + 1)) (by simp [Wire.Below])
      (by simp [Wire.Below])
    refine ⟨?_, ?_⟩
    · simp only [ywrc_wfl]
      exact ⟨hN, hN, hN, hN, this.1⟩
    · have e : ∀ L, k + (L + 1 + 1) = k + 2 + L := fun L => by omega
      rw [List.length_cons, List.length_cons, e]
      exact this.2

private theorem ywrc_tail_wf (fc fs : Bool) (l rb r : ℕ) (N k3 : ℕ) (wS w0 w1 : Wire)
    (hS : wS.Below N k3) (h0 : w0.Below N k3) (h1 : w1.Below N k3) (hl : 2 * l + 1 < N)
    (hrb : rb + 3 * r + 2 ≤ N) :
    ywrc_wfl N k3 (ywrc_tail fc fs l rb r wS w0 w1 k3) := by
  simp only [ywrc_wfl, ywrc_tail]
  and_intros <;>
    first
    | exact ywrc_below_mono N k3 _ (by omega) _ hS
    | exact ywrc_below_mono N k3 _ (by omega) _ h0
    | exact ywrc_below_mono N k3 _ (by omega) _ h1
    | (simp only [Wire.Below] <;> omega)

private theorem ywrc_rotPair_wf (τp τk r : ℕ) (fc fs : Bool) (l rb k N : ℕ) (hN : 0 < N) (hl : 2 * l + 1 < N)
    (hrb : rb + 3 * r + 2 ≤ N) :
    ywrc_wfl N k (rotPair τp τk r fc fs l rb k).1 ∧
      (rotPair τp τk r fc fs l rb k).2.1.Below N (k + (rotPair τp τk r fc fs l rb k).1.length) ∧
      (rotPair τp τk r fc fs l rb k).2.2.Below N (k + (rotPair τp τk r fc fs l rb k).1.length) := by
  unfold rotPair
  dsimp only
  set cS := cmpGates τp r (fun p => Wire.inp (rb + p)) k with hcS
  set c0 := cmpGates τk r (fun p => Wire.inp (rb + r + p)) (k + cS.1.length) with hc0
  set c1 := cmpGates τk r (fun p => Wire.inp (rb + 2 * r + p)) (k + cS.1.length + c0.1.length) with hc1
  set k3 := k + cS.1.length + c0.1.length + c1.1.length with hk3
  have wS : ywrc_wfl N k cS.1 ∧ cS.2.Below N (k + cS.1.length) := ywrc_cmp_wf τp r (fun p => Wire.inp (rb + p)) N hN (fun p hp => ⟨rb + p, rfl, by omega⟩) k
  have w0 : ywrc_wfl N (k + cS.1.length) c0.1 ∧ c0.2.Below N (k + cS.1.length + c0.1.length) := ywrc_cmp_wf τk r (fun p => Wire.inp (rb + r + p)) N hN (fun p hp => ⟨rb + r + p, rfl, by omega⟩)
    (k + cS.1.length)
  have w1 : ywrc_wfl N (k + cS.1.length + c0.1.length) c1.1 ∧
      c1.2.Below N (k + cS.1.length + c0.1.length + c1.1.length) := ywrc_cmp_wf τk r (fun p => Wire.inp (rb + 2 * r + p)) N hN
    (fun p hp => ⟨rb + 2 * r + p, rfl, by omega⟩) (k + cS.1.length + c0.1.length)
  have eqT := ywrc_tail_eq fc fs l rb r cS.2 c0.2 c1.2 k3
  simp only [List.append_assoc] at eqT ⊢
  rw [eqT]
  have eq1 : cS.1 ++ (c0.1 ++ (c1.1 ++ ywrc_tail fc fs l rb r cS.2 c0.2 c1.2 k3)) =
      (cS.1 ++ c0.1 ++ c1.1) ++ ywrc_tail fc fs l rb r cS.2 c0.2 c1.2 k3 := by simp [List.append_assoc]
  rw [eq1]
  have hlen : k + ((cS.1 ++ c0.1 ++ c1.1) ++ ywrc_tail fc fs l rb r cS.2 c0.2 c1.2 k3).length = k3 + 16 := by
    simp only [List.length_append, ywrc_tail_len, hk3]
    omega
  rw [hlen]
  have hS' : cS.2.Below N k3 := ywrc_below_mono N _ _ (by omega) _ wS.2
  have h0' : c0.2.Below N k3 := ywrc_below_mono N _ _ (by omega) _ w0.2
  have h1' : c1.2.Below N k3 := ywrc_below_mono N _ _ (by omega) _ w1.2
  have L1 : ywrc_wfl N k (cS.1 ++ c0.1) := (ywrc_wfl_append N _ _ k).2 ⟨wS.1, w0.1⟩
  have L2 : ywrc_wfl N k (cS.1 ++ c0.1 ++ c1.1) := by
    refine (ywrc_wfl_append N _ _ k).2 ⟨L1, ?_⟩
    have e : k + (cS.1 ++ c0.1).length = k + cS.1.length + c0.1.length := by
      simp only [List.length_append]; omega
    rw [e]; exact w1.1
  have L3 : ywrc_wfl N k ((cS.1 ++ c0.1 ++ c1.1) ++ ywrc_tail fc fs l rb r cS.2 c0.2 c1.2 k3) := by
    refine (ywrc_wfl_append N _ _ k).2 ⟨L2, ?_⟩
    have e : k + (cS.1 ++ c0.1 ++ c1.1).length = k3 := by
      rw [hk3]; simp only [List.length_append]; omega
    rw [e]; exact ywrc_tail_wf fc fs l rb r N k3 _ _ _ hS' h0' h1' hl hrb
  refine ⟨L3, ?_, ?_⟩
  · show k3 + 12 < k3 + 16; omega
  · show k3 + 15 < k3 + 16; omega

private theorem ywrc_rotPair_outs (τp τk r : ℕ) (fc fs : Bool) (l rb k : ℕ) :
    ∃ g1 g2, (rotPair τp τk r fc fs l rb k).2.1 = .gt g1 ∧ (rotPair τp τk r fc fs l rb k).2.2 = .gt g2 ∧
      g1 < k + (rotPair τp τk r fc fs l rb k).1.length ∧ g2 < k + (rotPair τp τk r fc fs l rb k).1.length := by
  unfold rotPair
  dsimp only
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩ <;>
    simp only [List.length_append, muxGates, List.length_cons, List.length_nil] <;> omega

private noncomputable def ywrc_tp (m : ℕ) (δ : ℝ × ℝ × ℝ) (r l : ℕ) : ℕ :=
  if h : l < m ^ 3 then rotTauP m δ r ⟨l, h⟩ else 0

private noncomputable def ywrc_tk (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r l : ℕ) : ℕ :=
  if h : l < m ^ 3 then rotTauK m δ ρ₀ r ⟨l, h⟩ else 0

private noncomputable def ywrc_fc (m : ℕ) (δ : ℝ × ℝ × ℝ) (l : ℕ) : Bool :=
  if h : l < m ^ 3 then negB (Real.cos (cphaseR m δ ⟨l, h⟩)) else false

private noncomputable def ywrc_fs (m : ℕ) (δ : ℝ × ℝ × ℝ) (l : ℕ) : Bool :=
  if h : l < m ^ 3 then negB (Real.sin (cphaseR m δ ⟨l, h⟩)) else false

private theorem ywrc_succ (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r l : ℕ) :
    rotAll m δ ρ₀ r (l + 1) =
      ((rotAll m δ ρ₀ r l).1 ++
          (rotPair (ywrc_tp m δ r l) (ywrc_tk m δ ρ₀ r l) r (ywrc_fc m δ l) (ywrc_fs m δ l) l
            (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length).1,
        (rotAll m δ ρ₀ r l).2 ++
          [(rotPair (ywrc_tp m δ r l) (ywrc_tk m δ ρ₀ r l) r (ywrc_fc m δ l) (ywrc_fs m δ l) l
              (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length).2.1,
            (rotPair (ywrc_tp m δ r l) (ywrc_tk m δ ρ₀ r l) r (ywrc_fc m δ l) (ywrc_fs m δ l) l
              (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length).2.2]) := rfl

private theorem ywrc_prefix (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r E : ℕ) :
    ∀ e, e ≤ E → ∃ g w, (rotAll m δ ρ₀ r E).1 = (rotAll m δ ρ₀ r e).1 ++ g ∧
      (rotAll m δ ρ₀ r E).2 = (rotAll m δ ρ₀ r e).2 ++ w := by
  induction E with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    exact ⟨[], [], by simp, by simp⟩
  | succ E ih =>
    intro e he
    rcases Nat.lt_or_ge e (E + 1) with h | h
    · obtain ⟨g, w, h1, h2⟩ := ih e (by omega)
      rw [ywrc_succ]
      generalize rotPair (ywrc_tp m δ r E) (ywrc_tk m δ ρ₀ r E) r (ywrc_fc m δ E) (ywrc_fs m δ E) E
        (2 * m ^ 3 + E * (3 * r + 2)) (rotAll m δ ρ₀ r E).1.length = s
      refine ⟨g ++ s.1, w ++ [s.2.1, s.2.2], ?_, ?_⟩
      · simp only []
        rw [h1]
        simp [List.append_assoc]
      · simp only []
        rw [h2]
        simp [List.append_assoc]
    · have : e = E + 1 := by omega
      subst this
      exact ⟨[], [], by simp, by simp⟩

private theorem ywrc_size (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r E : ℕ) :
    (rotAll m δ ρ₀ r E).1.length ≤ E * rotCost r := by
  induction E with
  | zero => simp [rotAll]
  | succ E ih =>
    rw [ywrc_succ]
    simp only [List.length_append]
    have := yw_rotPair_size (ywrc_tp m δ r E) (ywrc_tk m δ ρ₀ r E) r (ywrc_fc m δ E) (ywrc_fs m δ E) E
      (2 * m ^ 3 + E * (3 * r + 2)) (rotAll m δ ρ₀ r E).1.length
    have e : (E + 1) * rotCost r = E * rotCost r + rotCost r := Nat.succ_mul _ _
    omega

private theorem ywrc_outs_len (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r E : ℕ) :
    (rotAll m δ ρ₀ r E).2.length = 2 * E := by
  induction E with
  | zero => simp [rotAll]
  | succ E ih =>
    rw [ywrc_succ]
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    ring

private theorem ywrc_wf (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (hm : 1 ≤ m) (N : ℕ)
    (hN : N = 2 * m ^ 3 + m ^ 3 * (3 * r + 2)) (E : ℕ) (hE : E ≤ m ^ 3) :
    ywrc_wfl N 0 (rotAll m δ ρ₀ r E).1 ∧ ∀ w ∈ (rotAll m δ ρ₀ r E).2, w.Below N (rotAll m δ ρ₀ r E).1.length := by
  have hpos : 0 < m ^ 3 := pow_pos hm 3
  induction E with
  | zero => simp [rotAll, ywrc_wfl]
  | succ E ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hlt : (E + 1) * (3 * r + 2) ≤ m ^ 3 * (3 * r + 2) := Nat.mul_le_mul_right _ hE
    have hrp := ywrc_rotPair_wf (ywrc_tp m δ r E) (ywrc_tk m δ ρ₀ r E) r (ywrc_fc m δ E) (ywrc_fs m δ E) E
      (2 * m ^ 3 + E * (3 * r + 2)) (rotAll m δ ρ₀ r E).1.length N (by omega) (by omega)
      (by nlinarith)
    obtain ⟨g1, g2, hg1, hg2, hl1, hl2⟩ := ywrc_rotPair_outs (ywrc_tp m δ r E) (ywrc_tk m δ ρ₀ r E) r
      (ywrc_fc m δ E) (ywrc_fs m δ E) E (2 * m ^ 3 + E * (3 * r + 2)) (rotAll m δ ρ₀ r E).1.length
    rw [ywrc_succ]
    refine ⟨?_, ?_⟩
    · rw [ywrc_wfl_append]
      exact ⟨ih1, by simpa using hrp.1⟩
    · intro w hw
      simp only [List.length_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with hw | hw | hw
      · exact ywrc_below_mono _ _ _ (by omega) _ (ih2 w hw)
      · rw [hw, hg1]; show _ < _; omega
      · rw [hw, hg2]; show _ < _; omega

theorem yw_rotCirc_size (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) :
    (rotCirc m δ ρ₀ r).size ≤ m ^ 3 * rotCost r := by
  exact ywrc_size m δ ρ₀ r (m ^ 3)

theorem yw_rotCirc_outs_length (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) :
    (rotCirc m δ ρ₀ r).outs.length = 2 * m ^ 3 := by
  exact ywrc_outs_len m δ ρ₀ r (m ^ 3)

theorem yw_rotCirc_wf (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (hm : 1 ≤ m) :
    (rotCirc m δ ρ₀ r).WF (2 * m ^ 3 + m ^ 3 * (3 * r + 2)) := by
  obtain ⟨h1, h2⟩ := ywrc_wf m δ ρ₀ r hm _ rfl (m ^ 3) le_rfl
  refine ⟨?_, h2⟩
  intro p hp
  have := ywrc_wfl_get _ _ 0 h1 p hp
  simp only [Nat.zero_add] at this
  exact this

theorem yw_rotCirc_out (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (x : ℕ → Bool) (l : Fin (m ^ 3)) (c : Fin 2) :
    (rotCirc m δ ρ₀ r).out x (2 * (l : ℕ) + c) =
      (let rb := 2 * m ^ 3 + (l : ℕ) * (3 * r + 2)
       let o := rotOne (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) (negB (Real.cos (cphaseR m δ l)))
          (negB (Real.sin (cphaseR m δ l))) (x (2 * l), x (2 * l + 1)) (r := r)
          (⟨bitsVal x rb r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩,
            ⟨bitsVal x (rb + r) r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩,
            ⟨bitsVal x (rb + 2 * r) r % 2 ^ r, Nat.mod_lt _ (by positivity)⟩, x (rb + 3 * r), x (rb + 3 * r + 1))
       if c = 0 then o.1 else o.2) := by
  obtain ⟨g, w, hg, hw⟩ := ywrc_prefix m δ ρ₀ r (m ^ 3) (l + 1) (by have := l.2; omega)
  have hlen : (rotAll m δ ρ₀ r (l : ℕ)).2.length = 2 * (l : ℕ) := ywrc_outs_len m δ ρ₀ r l
  have hcorr := yw_rotPair_correct (ywrc_tp m δ r l) (ywrc_tk m δ ρ₀ r l) r (ywrc_fc m δ l) (ywrc_fs m δ l) l
    (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1 x
  obtain ⟨g1, g2, hg1, hg2, hl1, hl2⟩ := ywrc_rotPair_outs (ywrc_tp m δ r l) (ywrc_tk m δ ρ₀ r l) r
    (ywrc_fc m δ l) (ywrc_fs m δ l) l (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length
  have htp : ywrc_tp m δ r l = rotTauP m δ r l := by simp [ywrc_tp, l.2]
  have htk : ywrc_tk m δ ρ₀ r l = rotTauK m δ ρ₀ r l := by simp [ywrc_tk, l.2]
  have hfc : ywrc_fc m δ l = negB (Real.cos (cphaseR m δ l)) := by simp [ywrc_fc, l.2]
  have hfs : ywrc_fs m δ l = negB (Real.sin (cphaseR m δ l)) := by simp [ywrc_fs, l.2]
  have hsucc := ywrc_succ m δ ρ₀ r l
  simp only [htp, htk, hfc, hfs] at hcorr hg1 hg2 hl1 hl2 hsucc
  have hc1 := congrArg Prod.fst hcorr
  have hc2 := congrArg Prod.snd hcorr
  dsimp only at hc1 hc2
  have hc : (c : ℕ) = 0 ∨ (c : ℕ) = 1 := by have := c.2; omega
  unfold Circ.out rotCirc
  show (match (rotAll m δ ρ₀ r (m ^ 3)).2[2 * (l : ℕ) + c]? with
    | some w' => wval x (gvals x (rotAll m δ ρ₀ r (m ^ 3)).1) w'
    | none => false) = _
  have hs1 := congrArg Prod.fst hsucc
  have hs2 := congrArg Prod.snd hsucc
  try dsimp only at hs1 hs2
  have hv : ∀ w' : Wire, (∀ g', w' = .gt g' → g' < (rotAll m δ ρ₀ r l).1.length +
      (rotPair (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
        (negB (Real.sin (cphaseR m δ l))) l (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length).1.length) →
      wval x (gvals x (rotAll m δ ρ₀ r (m ^ 3)).1) w' =
      wval x (gvals x ((rotAll m δ ρ₀ r l).1 ++
        (rotPair (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
        (negB (Real.sin (cphaseR m δ l))) l (2 * m ^ 3 + l * (3 * r + 2)) (rotAll m δ ρ₀ r l).1.length).1)) w' := by
    intro w' hw'
    rw [hg, hs1]
    exact yw_wval_append x _ _ w' (by
      intro g' hg'
      have := hw' g' hg'
      simp only [List.length_append]
      omega)
  rw [hw, hs2]
  rcases hc with hc | hc
  · have hc' : c = 0 := Fin.ext hc
    subst hc'
    rw [List.getElem?_append_left (by simp [hlen])]
    simp only [Fin.val_zero, Nat.add_zero, ite_true]
    rw [List.getElem?_append_right (by omega)]
    simp only [hlen, Nat.sub_self, List.getElem?_cons_zero]
    rw [hv _ (by intro g' hg'; rw [hg1] at hg'; cases hg'; omega), hc1]
  · have hc' : c = 1 := Fin.ext hc
    subst hc'
    rw [List.getElem?_append_left (by simp [hlen])]
    simp only [Fin.val_one]
    rw [List.getElem?_append_right (by omega)]
    simp only [hlen, show 2 * (l : ℕ) + 1 - 2 * (l : ℕ) = 1 by omega, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    rw [hv _ (by intro g' hg'; rw [hg2] at hg'; cases hg'; omega), hc2]
    simp

end GwPaper.Yw

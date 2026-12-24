-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDftSplit
import GwPaper.QgWFBlocks
import GwPaper.QgRegister

/-!
# The FFT program computes the DFT exactly in real arithmetic (package `QgFftExact`)

Statement. Interpret the instructions over `ℝ` (`realInterp κ inp`: exact ring operations, `sar` = identity) with the
exact twiddles `κ (tw M k false) = cos(-2πk/2^M)`, `κ (tw M k true) = sin(-2πk/2^M)`.  If `P0` is any program and
`xs` a list of `2^m` register pairs below `|P0|`, then the result pairs of `fftGen f m xs |P0|` evaluated after `P0`
hold the DFT of the complex values at `xs`: for every `ℓ < 2^m`,
`cval (result ℓ) = dft m (i ↦ cval (xs i)) ℓ`.
So the counted fixed-point program (`bvInterp`, rounded twiddles, rescaling shifts) is the ordinary radix-2 FFT up to
the fixed-point rounding (whose size is not analysed in Lean; see the report).

Source: the quantum-search notes, sect. 2 ("an ordinary radix FFT implemented reversibly on fixed-point registers"); Cooley-Tukey (1965).

Proof plan.
1. Induction on `m` generalising `P0` and `xs`.  `m = 0`: no instructions, result `xs`, `dft 0 z 0 = z 0`
   (`twid 0 0 = 1`).
2. Step: with `e = fftGen f m (evens xs) |P0|`, `o = fftGen f m (odds xs) (|P0| + |e|)`, butterflies at
   `|P0| + |e| + |o|`.  Apply the induction hypothesis to `(P0, evens xs)` and to `(P0 ++ e.1, odds xs)` (registers of
   `xs` are `< |P0|`, `PairsLt` and `List.mem_of_mem_evens`-type lemmas proved inline by induction); values of earlier
   registers are unchanged by appending (`evalProg_append_getD`, results `< …` from `fftGen_wf`).
   `(evens xs).getD i = xs.getD (2i)`, `(odds xs).getD i = xs.getD (2i+1)` (induction on `xs`).
3. Butterflies: by induction along `bflyGen` (generalising `k`, the start and the prefix) the `k`-th block computes
   `t = ω_{m+1}(k) · O_k` (the `cmulC` block: `re = c·or - s·oi`, `im = c·oi + s·or`; `twid_eq`; `Complex.ext_iff`,
   `Complex.mul_re`, `Complex.mul_im`), `lo_k = E_k + t`, `hi_k = E_k - t`; the result list is `lo ++ hi`
   (`List.getD_append`, `List.getD_append_right` for `ℓ ≥ 2^m`).
4. Conclude with `dft_split_lo` (for `ℓ < 2^m`) and `dft_split_hi` (for `ℓ = ℓ' + 2^m`).
-/

namespace GwPaper.Qg

private lemma qgfe_step_congr {K V : Type*} (I : Interp K V) (vs ws : List V) (k nIn : ℕ) (ins : Instr K)
    (hok : ins.ok nIn k) (h : ∀ j < k, vs.getD j I.dflt = ws.getD j I.dflt) :
    I.step vs ins = I.step ws ins := by
  cases ins with
  | inp s w => rfl
  | cnst c => rfl
  | add a b => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok.1, h b hok.2]
  | sub a b => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok.1, h b hok.2]
  | mul a b => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok.1, h b hok.2]
  | sar a c => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok]
  | ge0 a => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok]
  | bnot a => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok]
  | band a b => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok.1, h b hok.2]
  | bor a b => simp only [Instr.ok] at hok; simp only [Interp.step, h a hok.1, h b hok.2]

private lemma qgfe_getD_at {K V : Type*} (I : Interp K V) (P Q : List (Instr K)) (k nIn : ℕ) (hk : k < Q.length)
    (hok : (Q[k]'hk).ok nIn (P.length + k)) (d : V) :
    (evalProg I (P ++ Q)).getD (P.length + k) d = I.step (evalProg I (P ++ Q)) (Q[k]'hk) := by
  have hA : (P ++ Q.take k).length = P.length + k := by simp; omega
  have hsplit : P ++ Q = (P ++ Q.take k) ++ ([Q[k]'hk] ++ Q.drop (k+1)) := by
    rw [List.singleton_append, List.getElem_cons_drop, List.append_assoc, List.take_append_drop]
  rw [hsplit]
  have hl1 : P.length + k < (P ++ Q.take k ++ [Q[k]'hk]).length := by
    rw [List.length_append, hA]; simp
  have hl2 : (evalProg I (P ++ Q.take k)).length ≤ P.length + k := by rw [evalProg_length, hA]
  rw [← List.append_assoc (P ++ Q.take k), evalProg_append_getD _ _ _ _ hl1, evalProg_snoc,
    List.getD_append_right _ _ _ _ hl2, evalProg_length, hA, Nat.sub_self, List.getD_cons_zero]
  refine qgfe_step_congr I _ _ (P.length + k) nIn _ hok fun j hj => ?_
  rw [List.append_assoc (P ++ List.take k Q) [Q[k]'hk],
    evalProg_append_getD I (P ++ Q.take k) _ j (by rw [hA]; exact hj)]

private lemma qgfe_cval_prefix {K : Type*} (I : Interp K ℝ) (P Q : List (Instr K)) (x : ℕ × ℕ)
    (h1 : x.1 < P.length) (h2 : x.2 < P.length) :
    cval (evalProg I (P ++ Q)) x = cval (evalProg I P) x := by
  unfold cval
  rw [evalProg_append_getD _ _ _ _ h1, evalProg_append_getD _ _ _ _ h2]

private lemma qgfe_cmulC (κ : CK → ℝ) (inp : ℕ → ℕ → ℝ) (f : ℕ) (cr ci : CK) (P : List (Instr CK)) (xr xi : ℕ)
    (hr : xr < P.length) (hi : xi < P.length) :
    cval (evalProg (realInterp κ inp) (P ++ (cmulC f cr ci xr xi P.length).1)) (cmulC f cr ci xr xi P.length).2 =
      ((κ cr : ℂ) + (κ ci : ℂ) * Complex.I) * cval (evalProg (realInterp κ inp) P) (xr, xi) := by
  set I := realInterp κ inp
  set s := P.length
  set V := evalProg I (P ++ (cmulC f cr ci xr xi s).1)
  have pre : ∀ j < s, V.getD j 0 = (evalProg I P).getD j 0 := fun j hj => evalProg_append_getD _ _ _ _ hj 0
  have v0 : V.getD s 0 = κ cr :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 0 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  have v1 : V.getD (s + 1) 0 = κ ci :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 1 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  have v2 : V.getD (s + 2) 0 = V.getD s 0 * V.getD xr 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 2 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]; omega) 0
  have v3 : V.getD (s + 3) 0 = V.getD (s + 1) 0 * V.getD xi 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 3 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]; omega) 0
  have v4 : V.getD (s + 4) 0 = V.getD (s + 2) 0 - V.getD (s + 3) 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 4 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  have v5 : V.getD (s + 5) 0 = V.getD (s + 4) 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 5 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  have v6 : V.getD (s + 6) 0 = V.getD s 0 * V.getD xi 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 6 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]; omega) 0
  have v7 : V.getD (s + 7) 0 = V.getD (s + 1) 0 * V.getD xr 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 7 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]; omega) 0
  have v8 : V.getD (s + 8) 0 = V.getD (s + 6) 0 + V.getD (s + 7) 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 8 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  have v9 : V.getD (s + 9) 0 = V.getD (s + 8) 0 :=
    qgfe_getD_at I P (cmulC f cr ci xr xi s).1 9 0 (by simp [cmulC]) (by simp [cmulC, Instr.ok, s]) 0
  apply Complex.ext
  · simp only [cval, cmulC, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im]
    rw [v5, v4, v2, v3, v0, v1, pre xr hr, pre xi hi]
    ring
  · simp only [cval, cmulC, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im]
    rw [v9, v8, v6, v7, v0, v1, pre xr hr, pre xi hi]
    ring


private lemma qgfe_bfly (κ : CK → ℝ) (inp : ℕ → ℕ → ℝ)
    (hκ : ∀ M k : ℕ, κ (.tw M k false) = Real.cos (-2 * Real.pi * k / 2 ^ M) ∧
      κ (.tw M k true) = Real.sin (-2 * Real.pi * k / 2 ^ M)) (f M : ℕ) :
    ∀ (E O : List (ℕ × ℕ)) (k : ℕ) (P : List (Instr CK)), PairsLt E P.length → PairsLt O P.length →
      E.length = O.length → ∀ ℓ < E.length,
      cval (evalProg (realInterp κ inp) (P ++ (bflyGen f M k E O P.length).1))
          ((bflyGen f M k E O P.length).2.1.getD ℓ (0, 0)) =
        cval (evalProg (realInterp κ inp) P) (E.getD ℓ (0, 0)) +
          twid M (k + ℓ) * cval (evalProg (realInterp κ inp) P) (O.getD ℓ (0, 0)) ∧
      cval (evalProg (realInterp κ inp) (P ++ (bflyGen f M k E O P.length).1))
          ((bflyGen f M k E O P.length).2.2.getD ℓ (0, 0)) =
        cval (evalProg (realInterp κ inp) P) (E.getD ℓ (0, 0)) -
          twid M (k + ℓ) * cval (evalProg (realInterp κ inp) P) (O.getD ℓ (0, 0))
  | [], O, k, P, _, _, _, ℓ, hℓ => by simp at hℓ
  | _ :: _, [], k, P, _, _, h, _, _ => by simp at h
  | e :: es, o :: os, k, P, hE, hO, hlen, ℓ, hℓ => by
    have he := hE e (List.mem_cons_self ..)
    have ho := hO o (List.mem_cons_self ..)
    have hdef : bflyGen f M k (e :: es) (o :: os) P.length =
        ((cmulC f (CK.tw M k false) (CK.tw M k true) o.1 o.2 P.length).1 ++
          [.add e.1 (P.length + 5), .add e.2 (P.length + 9), .sub e.1 (P.length + 5), .sub e.2 (P.length + 9)] ++
          (bflyGen f M (k + 1) es os (P.length + 14)).1,
         ((P.length + 10, P.length + 11) :: (bflyGen f M (k + 1) es os (P.length + 14)).2.1,
          (P.length + 12, P.length + 13) :: (bflyGen f M (k + 1) es os (P.length + 14)).2.2)) := rfl
    rw [hdef]
    set I := realInterp κ inp with hI
    set s := P.length with hs
    set c := cmulC f (CK.tw M k false) (CK.tw M k true) o.1 o.2 s with hc
    set B : List (Instr CK) := [.add e.1 (s + 5), .add e.2 (s + 9), .sub e.1 (s + 5), .sub e.2 (s + 9)] with hB
    set r := bflyGen f M (k + 1) es os (s + 14) with hr
    have hPc : (P ++ c.1).length = s + 10 := by simp [c, cmulC_length, s]
    have hP'len : (P ++ c.1 ++ B).length = s + 14 := by rw [List.length_append, hPc]; simp [B]
    have hfull : P ++ (c.1 ++ B ++ r.1) = (P ++ c.1 ++ B) ++ r.1 := by simp [List.append_assoc]
    rw [hfull]
    have pre : ∀ x : ℕ × ℕ, x.1 < s → x.2 < s → cval (evalProg I (P ++ c.1 ++ B)) x = cval (evalProg I P) x := by
      intro x h1 h2
      rw [qgfe_cval_prefix I (P ++ c.1) B x (by omega) (by omega), qgfe_cval_prefix I P c.1 x h1 h2]
    have htw : ((κ (CK.tw M k false) : ℂ) + (κ (CK.tw M k true) : ℂ) * Complex.I) = twid M k := by
      rw [twid_eq, (hκ M k).1, (hκ M k).2]
    have hT : cval (evalProg I (P ++ c.1)) (s + 5, s + 9) = twid M k * cval (evalProg I P) o := by
      have := qgfe_cmulC κ inp f (CK.tw M k false) (CK.tw M k true) P o.1 o.2 ho.1 ho.2
      rw [htw] at this
      exact this
    have L3 : cval (evalProg I (P ++ c.1 ++ B)) (s + 5, s + 9) = cval (evalProg I (P ++ c.1)) (s + 5, s + 9) :=
      qgfe_cval_prefix I (P ++ c.1) B _ (by rw [hPc]; omega) (by rw [hPc]; omega)
    cases ℓ with
    | zero =>
      simp only [List.getD_cons_zero, add_zero]
      have w : ∀ j (hj : j < 4), (evalProg I (P ++ c.1 ++ B)).getD (s + 10 + j) 0 =
          I.step (evalProg I (P ++ c.1 ++ B)) (B[j]'(by simp [B]; omega)) := by
        intro j hj
        have := qgfe_getD_at I (P ++ c.1) B j 0 (by simp [B]; omega) (by
          rw [hPc]; interval_cases j <;> simp [B, Instr.ok] <;> omega) 0
        rw [hPc] at this
        exact this
      have w0 := w 0 (by omega)
      have w1 := w 1 (by omega)
      have w2 := w 2 (by omega)
      have w3 := w 3 (by omega)
      simp only [B, I, realInterp, Interp.step, List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at w0 w1 w2 w3
      have L0 : ∀ j, j < 3 → cval (evalProg I (P ++ c.1 ++ B ++ r.1)) (s + 10 + j, s + 11 + j) =
          cval (evalProg I (P ++ c.1 ++ B)) (s + 10 + j, s + 11 + j) := fun j hj =>
        qgfe_cval_prefix I (P ++ c.1 ++ B) r.1 _ (by rw [hP'len]; omega) (by rw [hP'len]; omega)
      have L1 : cval (evalProg I (P ++ c.1 ++ B)) (s + 10, s + 11) =
          cval (evalProg I (P ++ c.1 ++ B)) e + cval (evalProg I (P ++ c.1 ++ B)) (s + 5, s + 9) := by
        apply Complex.ext
        · simp only [cval, Complex.add_re]; exact w0
        · simp only [cval, Complex.add_im]; exact w1
      have L2 : cval (evalProg I (P ++ c.1 ++ B)) (s + 12, s + 13) =
          cval (evalProg I (P ++ c.1 ++ B)) e - cval (evalProg I (P ++ c.1 ++ B)) (s + 5, s + 9) := by
        apply Complex.ext
        · simp only [cval, Complex.sub_re]; exact w2
        · simp only [cval, Complex.sub_im]; exact w3
      have L0a := L0 0 (by omega)
      have L0b := L0 2 (by omega)
      simp only [add_zero] at L0a L0b
      rw [show s + 10 + 2 = s + 12 by omega, show s + 11 + 2 = s + 13 by omega] at L0b
      rw [L0a, L0b, L1, L2, L3, hT, pre e he.1 he.2]
      exact ⟨rfl, rfl⟩
    | succ ℓ =>
      simp only [List.getD_cons_succ]
      have hlen' : es.length = os.length := by simpa using hlen
      have hℓ' : ℓ < es.length := by simpa using hℓ
      have hes : PairsLt es (P ++ c.1 ++ B).length := fun x hx => by
        have := hE x (List.mem_cons_of_mem _ hx); rw [hP'len]; omega
      have hos : PairsLt os (P ++ c.1 ++ B).length := fun x hx => by
        have := hO x (List.mem_cons_of_mem _ hx); rw [hP'len]; omega
      obtain ⟨i1, i2⟩ := qgfe_bfly κ inp hκ f M es os (k + 1) (P ++ c.1 ++ B) hes hos hlen' ℓ hℓ'
      rw [hP'len] at i1 i2
      have mE : es.getD ℓ (0, 0) ∈ es := by rw [List.getD_eq_getElem _ _ hℓ']; exact List.getElem_mem _
      have mO : os.getD ℓ (0, 0) ∈ os := by
        rw [List.getD_eq_getElem _ _ (hlen' ▸ hℓ')]; exact List.getElem_mem _
      have bE := hE _ (List.mem_cons_of_mem _ mE)
      have bO := hO _ (List.mem_cons_of_mem _ mO)
      rw [i1, i2, pre _ bE.1 bE.2, pre _ bO.1 bO.2, show k + 1 + ℓ = k + (ℓ + 1) by ring]
      constructor <;> trivial

private lemma qgfe_evens_odds_getD {β : Type*} (d : β) : ∀ (xs : List β) (i : ℕ),
    (evens xs).getD i d = xs.getD (2 * i) d ∧ (odds xs).getD i d = xs.getD (2 * i + 1) d
  | [], i => by simp [evens, odds]
  | [a], i => by cases i <;> simp [evens, odds]
  | a :: b :: t, 0 => by simp [evens, odds]
  | a :: b :: t, i + 1 => by
    obtain ⟨h1, h2⟩ := qgfe_evens_odds_getD d t i
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show 2 * i + 1 + 1 + 1 = (2 * i + 1) + 1 + 1 by ring]
    simp only [evens, odds, List.getD_cons_succ, h1, h2]
    constructor <;> trivial

private theorem qgfe_evens_odds_mem {β : Type*} : ∀ (xs : List β), (∀ x ∈ evens xs, x ∈ xs) ∧ (∀ x ∈ odds xs, x ∈ xs)
  | [] => by simp [evens, odds]
  | [a] => by simp [evens, odds]
  | a :: b :: t => by
    obtain ⟨h1, h2⟩ := qgfe_evens_odds_mem t
    constructor
    · intro x hx
      simp only [evens, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h1 x hx))
    · intro x hx
      simp only [odds, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h2 x hx))

private lemma qgfe_dft_congr (M : ℕ) (z w : ℕ → ℂ) (ℓ : ℕ) (h : ∀ i < 2 ^ M, z i = w i) : dft M z ℓ = dft M w ℓ := by
  unfold dft
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem fftGen_exact (f m : ℕ) (κ : CK → ℝ)
    (hκ : ∀ M k : ℕ, κ (.tw M k false) = Real.cos (-2 * Real.pi * k / 2 ^ M) ∧
      κ (.tw M k true) = Real.sin (-2 * Real.pi * k / 2 ^ M))
    (inp : ℕ → ℕ → ℝ) (P0 : List (Instr CK)) (xs : List (ℕ × ℕ)) (hxs : xs.length = 2 ^ m)
    (hlt : PairsLt xs P0.length) (ℓ : ℕ) (hℓ : ℓ < 2 ^ m) :
    cval (evalProg (realInterp κ inp) (P0 ++ (fftGen f m xs P0.length).1))
        ((fftGen f m xs P0.length).2.getD ℓ (0, 0)) =
      dft m (fun i => cval (evalProg (realInterp κ inp) P0) (xs.getD i (0, 0))) ℓ := by
  induction m generalizing P0 xs ℓ with
  | zero =>
    have : ℓ = 0 := by simpa using hℓ
    subst this
    simp [fftGen, dft, twid]
  | succ m ih =>
    have hxs2 : xs.length = 2 * 2 ^ m := by rw [hxs]; ring
    obtain ⟨hEl, hOl⟩ := evens_odds_length xs (2 ^ m) hxs2
    obtain ⟨hmE, hmO⟩ := qgfe_evens_odds_mem xs
    have hltE : PairsLt (evens xs) P0.length := fun x hx => hlt x (hmE x hx)
    have hdef : fftGen f (m + 1) xs P0.length =
        ((fftGen f m (evens xs) P0.length).1 ++
          (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).1 ++
          (bflyGen f (m + 1) 0 (fftGen f m (evens xs) P0.length).2
            (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).2
            (P0.length + (fftGen f m (evens xs) P0.length).1.length +
              (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).1.length)).1,
         (bflyGen f (m + 1) 0 (fftGen f m (evens xs) P0.length).2
            (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).2
            (P0.length + (fftGen f m (evens xs) P0.length).1.length +
              (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).1.length)).2.1 ++
         (bflyGen f (m + 1) 0 (fftGen f m (evens xs) P0.length).2
            (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).2
            (P0.length + (fftGen f m (evens xs) P0.length).1.length +
              (fftGen f m (odds xs) (P0.length + (fftGen f m (evens xs) P0.length).1.length)).1.length)).2.2) := rfl
    rw [hdef]
    set I := realInterp κ inp with hI
    set e := fftGen f m (evens xs) P0.length with he
    have hP1 : (P0 ++ e.1).length = P0.length + e.1.length := List.length_append ..
    set o := fftGen f m (odds xs) (P0.length + e.1.length) with ho
    have hP2 : (P0 ++ e.1 ++ o.1).length = P0.length + e.1.length + o.1.length := by
      rw [List.length_append, hP1]
    set b := bflyGen f (m + 1) 0 e.2 o.2 (P0.length + e.1.length + o.1.length) with hb
    have hfull : P0 ++ (e.1 ++ o.1 ++ b.1) = (P0 ++ e.1 ++ o.1) ++ b.1 := by simp [List.append_assoc]
    rw [hfull]
    have eW : PairsLt e.2 (P0.length + e.1.length) := (fftGen_wf 0 f m (evens xs) P0.length hltE).2
    have hltO : PairsLt (odds xs) (P0 ++ e.1).length := fun x hx => by
      have := hlt x (hmO x hx); rw [hP1]; omega
    have oW : PairsLt o.2 (P0.length + e.1.length + o.1.length) :=
      (fftGen_wf 0 f m (odds xs) (P0.length + e.1.length) (by rw [← hP1]; exact hltO)).2
    have e2l : e.2.length = 2 ^ m := (fftGen_length f m (evens xs) hEl _).2
    have o2l : o.2.length = 2 ^ m := (fftGen_length f m (odds xs) hOl _).2
    obtain ⟨-, bl1, -⟩ := bflyGen_length f (m + 1) 0 e.2 o.2 (by rw [e2l, o2l])
      (P0.length + e.1.length + o.1.length)
    have hB := qgfe_bfly κ inp hκ f (m + 1) e.2 o.2 0 (P0 ++ e.1 ++ o.1)
      (fun x hx => by have := eW x hx; rw [hP2]; omega) (by rw [hP2]; exact oW) (by rw [e2l, o2l])
    rw [hP2] at hB
    have ihE : ∀ j < 2 ^ m, cval (evalProg I (P0 ++ e.1 ++ o.1)) (e.2.getD j (0, 0)) =
        dft m (fun i => cval (evalProg I P0) (xs.getD (2 * i) (0, 0))) j := by
      intro j hj
      have mem : e.2.getD j (0, 0) ∈ e.2 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have bd := eW _ mem
      rw [qgfe_cval_prefix I (P0 ++ e.1) o.1 _ (by rw [hP1]; exact bd.1) (by rw [hP1]; exact bd.2)]
      rw [ih P0 (evens xs) hEl hltE j hj]
      congr 1
      funext i
      rw [(qgfe_evens_odds_getD (0, 0) xs i).1]
    have ihO : ∀ j < 2 ^ m, cval (evalProg I (P0 ++ e.1 ++ o.1)) (o.2.getD j (0, 0)) =
        dft m (fun i => cval (evalProg I P0) (xs.getD (2 * i + 1) (0, 0))) j := by
      intro j hj
      have := ih (P0 ++ e.1) (odds xs) hOl hltO j hj
      rw [hP1] at this
      rw [this]
      apply qgfe_dft_congr
      intro i hi
      have mem : (odds xs).getD i (0, 0) ∈ odds xs := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have bd := hlt _ (hmO _ mem)
      rw [qgfe_cval_prefix I P0 e.1 _ bd.1 bd.2, (qgfe_evens_odds_getD (0, 0) xs i).2]
    rcases lt_or_ge ℓ (2 ^ m) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [bl1, e2l]; exact h), (hB ℓ (by rw [e2l]; exact h)).1, ihE ℓ h, ihO ℓ h,
        zero_add, dft_split_lo]
    · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 ^ m := ⟨ℓ - 2 ^ m, by omega⟩
      have hℓ' : ℓ' < 2 ^ m := by rw [pow_succ] at hℓ; omega
      rw [List.getD_append_right _ _ _ _ (by rw [bl1, e2l]; omega), bl1, e2l, Nat.add_sub_cancel,
        (hB ℓ' (by rw [e2l]; exact hℓ')).2, ihE ℓ' hℓ', ihO ℓ' hℓ', zero_add, dft_split_hi]

end GwPaper.Qg

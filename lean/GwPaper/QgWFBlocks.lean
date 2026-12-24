-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgLenBlocks
import GwPaper.QgFftCount

/-!
# Well-formedness of the building blocks (package `QgWFBlocks`)

Statements. `WFfrom nIn s P` says that instruction `k` of `P`, numbered `s + k`, refers only to earlier registers.
* `WF nIn P ↔ WFfrom nIn 0 P`; `WFfrom` of a concatenation splits;
* every block (`cmulC`, `phaseGen`, `polyGen`, `sampleGen`, `padGen`, `bflyGen`, `fftGen`, `powGen`, `validGen`, `rotGen`)
  started at `s` with all its register arguments `< s` is `WFfrom nIn s` and returns result registers
  `< s + (its length)`.

Source: definitions in `QgProgDefs`.

Proof plan.
1. `WF_iff`: unfold, `zero_add`.  `WFfrom_append`: `List.getElem_append_left/right`, `List.length_append`,
   reindex `k = P.length + k'` (`Nat.add_assoc`).
2. Fixed-size blocks: unfold, `decide`-free `simp [WFfrom, Instr.ok]` with `Fin`-cases on `k` (`interval_cases k` after
   `List.length` is known), `omega`.
3. Recursive blocks: induction (as in `QgLenBlocks`), `WFfrom_append`, the induction hypothesis at the shifted start,
   monotonicity of the bounds (`omega`).  For `fftGen`: results of the even half are `< s + |e|`, used as arguments of
   the butterflies started at `s + |e| + |o|`.
-/

namespace GwPaper.Qg

variable {K : Type*}

theorem WF_iff_WFfrom (nIn : ℕ) (P : List (Instr K)) : WF nIn P ↔ WFfrom nIn 0 P := by
  simp [WF, WFfrom]

theorem WFfrom_append (nIn s : ℕ) (P R : List (Instr K)) :
    WFfrom nIn s (P ++ R) ↔ WFfrom nIn s P ∧ WFfrom nIn (s + P.length) R := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      simpa [List.getElem_append_left hk] using this
    · have := h (P.length + k) (by simp; omega)
      have e : (P ++ R)[P.length + k]'(by simp; omega) = R[k]'hk := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [e] at this
      have e2 : s + (P.length + k) = s + P.length + k := by omega
      rwa [e2] at this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkP : k < P.length
    · rw [List.getElem_append_left hkP]
      exact h1 k hkP
    · have hk' : k - P.length < R.length := by simp at hk; omega
      have := h2 (k - P.length) hk'
      have e : (P ++ R)[k]'hk = R[k - P.length]'hk' := by
        rw [List.getElem_append_right (by omega)]
      rw [e]
      have e2 : s + P.length + (k - P.length) = s + k := by omega
      rwa [e2] at this

theorem qg_WFfrom_nil (nIn s : ℕ) : WFfrom nIn s ([] : List (Instr K)) := by
  intro k hk; simp at hk

theorem qg_WFfrom_cons (nIn s : ℕ) (i : Instr K) (P : List (Instr K)) :
    WFfrom nIn s (i :: P) ↔ i.ok nIn s ∧ WFfrom nIn (s + 1) P := by
  have := WFfrom_append nIn s [i] P
  simp only [List.singleton_append, List.length_singleton] at this
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, h2⟩
    have : k = 0 := by simpa using hk
    subst this; simpa using h1

theorem cmulC_wf (nIn f : ℕ) (cr ci : K) (xr xi s : ℕ) (hx : xr < s ∧ xi < s) :
    WFfrom nIn s (cmulC f cr ci xr xi s).1 ∧
    (cmulC f cr ci xr xi s).2.1 < s + 10 ∧ (cmulC f cr ci xr xi s).2.2 < s + 10 := by
  obtain ⟨h1, h2⟩ := hx
  simp only [cmulC, qg_WFfrom_cons, qg_WFfrom_nil, Instr.ok, and_true, true_and]
  omega

private theorem qg_phaseGen_wf (nIn j b k s : ℕ) (hb : b < s) (hk : k < s) :
    WFfrom nIn s (phaseGen j b k s).1 ∧ (phaseGen j b k s).2 < s + 5 := by
  simp only [phaseGen, qg_WFfrom_cons, qg_WFfrom_nil, Instr.ok, and_true, true_and]
  omega

private theorem qg_hornerGen_wf (nIn : ℕ) (coef : ℕ → CK) (φ f : ℕ) : ∀ (i acc s : ℕ), acc < s → φ < s →
    WFfrom nIn s (hornerGen coef φ f i acc s).1 ∧ (hornerGen coef φ f i acc s).2 < s + 4 * i
  | 0, acc, s, ha, hφ => by
    exact ⟨qg_WFfrom_nil _ _, by simp only [hornerGen]; omega⟩
  | i + 1, acc, s, ha, hφ => by
    obtain ⟨h1, h2⟩ := qg_hornerGen_wf nIn coef φ f i (s + 3) (s + 4) (by omega) (by omega)
    simp only [hornerGen, List.cons_append, qg_WFfrom_cons, Instr.ok, List.nil_append, true_and]
    have e1 : s + 1 + 1 + 1 + 1 = s + 4 := by omega
    rw [e1]
    exact ⟨⟨⟨ha, hφ⟩, by omega, ⟨by omega, by omega⟩, h1⟩, by omega⟩

private theorem qg_polyGen_wf (nIn : ℕ) (coef : ℕ → CK) (d φ f s : ℕ) (hφ : φ < s) :
    WFfrom nIn s (polyGen coef d φ f s).1 ∧ (polyGen coef d φ f s).2 < s + (1 + 4 * d) := by
  obtain ⟨h1, h2⟩ := qg_hornerGen_wf nIn coef φ f d s (s + 1) (by omega) (by omega)
  simp only [polyGen, List.singleton_append, qg_WFfrom_cons, Instr.ok]
  exact ⟨⟨trivial, h1⟩, by omega⟩

theorem sampleGen_wf (nIn d f j b k s : ℕ) (hb : b < s) (hk : k < s) :
    WFfrom nIn s (sampleGen d f j b k s).1 ∧
    PairsLt [(sampleGen d f j b k s).2.1, (sampleGen d f j b k s).2.2] (s + (27 + 8 * d)) := by
  obtain ⟨hph, hph2⟩ := qg_phaseGen_wf nIn j b k s hb hk
  have hlph := phaseGen_length j b k s
  obtain ⟨hc, hc2⟩ := qg_polyGen_wf nIn CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)
    (by omega)
  have hlc := polyGen_length CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)
  obtain ⟨hn, hn2⟩ := qg_polyGen_wf nIn CK.sinC d (phaseGen j b k s).2 f
    (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)
    (by omega)
  have hln := polyGen_length CK.sinC d (phaseGen j b k s).2 f
    (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)
  obtain ⟨hm0, hm01, hm02⟩ := cmulC_wf nIn f (CK.dat j 0 false) (CK.dat j 0 true)
    (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).2
    (polyGen CK.sinC d (phaseGen j b k s).2 f
      (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)).2
    (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length
      + (polyGen CK.sinC d (phaseGen j b k s).2 f
      (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)).1.length)
    ⟨by omega, by omega⟩
  obtain ⟨hm1, hm11, hm12⟩ := cmulC_wf nIn f (CK.dat j 1 false) (CK.dat j 1 true)
    (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).2
    (polyGen CK.sinC d (phaseGen j b k s).2 f
      (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)).2
    (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length
      + (polyGen CK.sinC d (phaseGen j b k s).2 f
      (s + (phaseGen j b k s).1.length + (polyGen CK.cosC d (phaseGen j b k s).2 f (s + (phaseGen j b k s).1.length)).1.length)).1.length + 10)
    ⟨by omega, by omega⟩
  simp only [sampleGen, WFfrom_append, List.length_append, PairsLt, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, cmulC_length]
  simp only [Nat.add_assoc] at hph hc hn hm0 hm1 hm01 hm02 hm11 hm12 hc2 hn2 hlc hln ⊢
  exact ⟨⟨⟨⟨⟨hph, hc⟩, hn⟩, hm0⟩, hm1⟩, by omega⟩

private theorem qg_PairsLt_mono {xs : List (ℕ × ℕ)} {s t : ℕ} (h : PairsLt xs s) (hst : s ≤ t) : PairsLt xs t :=
  fun x hx => ⟨lt_of_lt_of_le (h x hx).1 hst, lt_of_lt_of_le (h x hx).2 hst⟩

private theorem qg_PairsLt_append {xs ys : List (ℕ × ℕ)} {s : ℕ} (hx : PairsLt xs s) (hy : PairsLt ys s) :
    PairsLt (xs ++ ys) s := by
  intro x hx'
  rcases List.mem_append.1 hx' with h | h
  · exact hx x h
  · exact hy x h

private theorem qg_evens_odds_mem {β : Type*} : ∀ (xs : List β), (∀ x ∈ evens xs, x ∈ xs) ∧ (∀ x ∈ odds xs, x ∈ xs)
  | [] => by simp [evens, odds]
  | [a] => by simp [evens, odds]
  | a :: b :: t => by
    obtain ⟨h1, h2⟩ := qg_evens_odds_mem t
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

theorem padGen_wf (nIn cnt s : ℕ) :
    WFfrom nIn s (padGen cnt s).1 ∧ PairsLt (padGen cnt s).2.1 (s + 4 * cnt) ∧
    PairsLt (padGen cnt s).2.2 (s + 4 * cnt) := by
  induction cnt generalizing s with
  | zero => simp [padGen, qg_WFfrom_nil, PairsLt]
  | succ cnt ih =>
    obtain ⟨h1, h2, h3⟩ := ih (s + 4)
    simp only [padGen, List.cons_append, qg_WFfrom_cons, Instr.ok, List.nil_append, true_and]
    have e1 : s + 1 + 1 + 1 + 1 = s + 4 := by omega
    rw [e1]
    refine ⟨h1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := h2 x hx; omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := h3 x hx; omega

private theorem qg_bflyGen_wf (nIn f M : ℕ) : ∀ (E O : List (ℕ × ℕ)) (k s : ℕ), PairsLt E s → PairsLt O s →
    WFfrom nIn s (bflyGen f M k E O s).1 ∧ PairsLt (bflyGen f M k E O s).2.1 (s + (bflyGen f M k E O s).1.length) ∧
    PairsLt (bflyGen f M k E O s).2.2 (s + (bflyGen f M k E O s).1.length)
  | [], O, k, s, hE, hO => by
    simp [bflyGen, qg_WFfrom_nil, PairsLt]
  | e :: es, [], k, s, hE, hO => by
    simp [bflyGen, qg_WFfrom_nil, PairsLt]
  | e :: es, o :: os, k, s, hE, hO => by
    have he := hE e (List.mem_cons_self ..)
    have ho := hO o (List.mem_cons_self ..)
    have hes : PairsLt es (s + 14) := qg_PairsLt_mono (fun x hx => hE x (List.mem_cons_of_mem _ hx)) (by omega)
    have hos : PairsLt os (s + 14) := qg_PairsLt_mono (fun x hx => hO x (List.mem_cons_of_mem _ hx)) (by omega)
    obtain ⟨c1, c2, c3⟩ := cmulC_wf nIn f (CK.tw M k false) (CK.tw M k true) o.1 o.2 s ho
    obtain ⟨r1, r2, r3⟩ := qg_bflyGen_wf nIn f M es os (k + 1) (s + 14) hes hos
    simp only [bflyGen, List.cons_append, List.nil_append, WFfrom_append, qg_WFfrom_cons, Instr.ok,
      cmulC_length, List.length_append, List.length_cons, List.length_nil, true_and]
    have e1 : s + (10 + (0 + 1 + 1 + 1 + 1)) = s + 14 := by omega
    rw [e1]
    refine ⟨⟨⟨c1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      qg_WFfrom_nil _ _⟩, r1⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := r2 x hx; omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := r3 x hx; omega

theorem fftGen_wf (nIn f m : ℕ) (xs : List (ℕ × ℕ)) (s : ℕ) (hxs : PairsLt xs s) :
    WFfrom nIn s (fftGen f m xs s).1 ∧ PairsLt (fftGen f m xs s).2 (s + (fftGen f m xs s).1.length) := by
  induction m generalizing xs s with
  | zero => simpa [fftGen, qg_WFfrom_nil] using hxs
  | succ m ih =>
    obtain ⟨hE1, hE2⟩ := qg_evens_odds_mem xs
    obtain ⟨e1, e2⟩ := ih (evens xs) s (fun x hx => hxs x (hE1 x hx))
    obtain ⟨o1, o2⟩ := ih (odds xs) (s + (fftGen f m (evens xs) s).1.length)
      (qg_PairsLt_mono (fun x hx => hxs x (hE2 x hx)) (by omega))
    obtain ⟨b1, b2, b3⟩ := qg_bflyGen_wf nIn f (m + 1) (fftGen f m (evens xs) s).2
      (fftGen f m (odds xs) (s + (fftGen f m (evens xs) s).1.length)).2 0
      (s + (fftGen f m (evens xs) s).1.length + (fftGen f m (odds xs) (s + (fftGen f m (evens xs) s).1.length)).1.length)
      (qg_PairsLt_mono e2 (by omega))
      (qg_PairsLt_mono o2 (by omega))
    simp only [fftGen, WFfrom_append, List.length_append]
    simp only [Nat.add_assoc] at b1 b2 b3 ⊢
    refine ⟨⟨⟨e1, o1⟩, b1⟩, ?_⟩
    have := qg_PairsLt_append b2 b3
    simpa [Nat.add_assoc] using this

theorem powGen_wf (nIn : ℕ) (ys0 ys1 : List (ℕ × ℕ)) (acc s : ℕ) (h0 : PairsLt ys0 s) (h1 : PairsLt ys1 s)
    (hacc : acc < s) :
    WFfrom nIn s (powGen ys0 ys1 acc s).1 ∧ (powGen ys0 ys1 acc s).2 < s + (powGen ys0 ys1 acc s).1.length + 1 := by
  induction ys0 generalizing ys1 acc s with
  | nil => simp [powGen, qg_WFfrom_nil]; omega
  | cons y0 ys0 ih =>
    cases ys1 with
    | nil => simp [powGen, qg_WFfrom_nil]; omega
    | cons y1 ys1 =>
      have hy0 := h0 y0 (List.mem_cons_self ..)
      have hy1 := h1 y1 (List.mem_cons_self ..)
      obtain ⟨r1, r2⟩ := ih ys1 (s + 10) (s + 11)
        (qg_PairsLt_mono (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) (by omega))
        (qg_PairsLt_mono (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (by omega)) (by omega)
      simp only [powGen, List.cons_append, List.nil_append, qg_WFfrom_cons, Instr.ok, true_and,
        List.length_append, List.length_cons, List.length_nil]
      have e1 : s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = s + 11 := by omega
      rw [e1]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega, r1⟩, ?_⟩
      omega

theorem validGen_wf (nIn b k acc s : ℕ) (hb : b < s) (hk : k < s) (hacc : acc < s) :
    WFfrom nIn s (validGen b k acc s) := by
  simp only [validGen, qg_WFfrom_cons, qg_WFfrom_nil, Instr.ok, and_true, true_and]
  omega

theorem rotGen_wf (nIn f r h : ℕ) (U0 U1 : List (ℕ × ℕ)) (s : ℕ) (h0 : PairsLt U0 s) (h1 : PairsLt U1 s) :
    WFfrom nIn s (rotGen f r h U0 U1 s).1 ∧
    PairsLt (rotGen f r h U0 U1 s).2.1 (s + (rotGen f r h U0 U1 s).1.length) ∧
    PairsLt (rotGen f r h U0 U1 s).2.2 (s + (rotGen f r h U0 U1 s).1.length) := by
  induction U0 generalizing U1 h s with
  | nil => simp [rotGen, qg_WFfrom_nil, PairsLt]
  | cons u0 us0 ih =>
    cases U1 with
    | nil => simp [rotGen, qg_WFfrom_nil, PairsLt]
    | cons u1 us1 =>
      have hu0 := h0 u0 (List.mem_cons_self ..)
      have hu1 := h1 u1 (List.mem_cons_self ..)
      obtain ⟨c1, c2, c3⟩ := cmulC_wf nIn f (CK.rot r h false) (CK.rot r h true) u0.1 u0.2 s hu0
      obtain ⟨d1, d2, d3⟩ := cmulC_wf nIn f (CK.rot r h false) (CK.rot r h true) u1.1 u1.2 (s + 10)
        ⟨by omega, by omega⟩
      obtain ⟨r1, r2, r3⟩ := ih (h + 1) us1 (s + 20)
        (qg_PairsLt_mono (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) (by omega))
        (qg_PairsLt_mono (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (by omega))
      simp only [rotGen, WFfrom_append, cmulC_length, List.length_append]
      have e1 : s + (10 + 10) = s + 20 := by omega
      rw [e1]
      refine ⟨⟨⟨c1, d1⟩, r1⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := r2 x hx; omega
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := r3 x hx; omega

end GwPaper.Qg

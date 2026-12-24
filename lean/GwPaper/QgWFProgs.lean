-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgWFBlocks

/-!
# Well-formedness of the column programs (package `QgWFProgs`)

Statements.
* `samplesGen`, `blockGen` (with its inner accumulation), `passGen` started at `s` with label registers `< s` (and, for
  `passGen`, block sums and global accumulator `< s`) are `WFfrom` and return results below their end;
* `colProg n1 n2 N m d f` and `growProg n1 n2 H Bs Rr m d f` are well formed on `n1 + n2` input bits and nonempty.

Source: definitions in `QgProgDefs`.

Proof plan.
1. Inductions as in `QgColCount`, using the block lemmas of `QgWFBlocks` and `WFfrom_append`.
2. `colProg`: `WF_iff_WFfrom`; the two `inp` instructions are ok (`0 + n1 ≤ n1 + n2`, `n1 + n2 ≤ n1 + n2`); the label
   registers are `0, 1 < 2`; chain the blocks with `WFfrom_append` (starts `2`, `s1`, `s2`, …, exactly the start
   indices used in the definition); the `cnst zero` accumulator is register `s4 < s4 + 1`.
3. `growProg`: same with `blockGen`, `passGen`, `validGen`.  Nonempty: the first instruction is `inp 0 n1`.
-/

namespace GwPaper.Qg

private theorem qgwp_mono {xs : List (ℕ × ℕ)} {s t : ℕ} (h : PairsLt xs s) (hst : s ≤ t) : PairsLt xs t :=
  fun x hx => ⟨lt_of_lt_of_le (h x hx).1 hst, lt_of_lt_of_le (h x hx).2 hst⟩

private theorem qgwp_cons {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} {s : ℕ} :
    PairsLt (x :: xs) s ↔ (x.1 < s ∧ x.2 < s) ∧ PairsLt xs s := by
  simp [PairsLt]

private theorem qgwp_append {xs ys : List (ℕ × ℕ)} {s : ℕ} :
    PairsLt (xs ++ ys) s ↔ PairsLt xs s ∧ PairsLt ys s := by
  simp only [PairsLt, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x hx; rcases hx with hx | hx; exacts [h1 x hx, h2 x hx]

private theorem qgwp_wfc {K : Type*} {nIn s t : ℕ} {P : List (Instr K)} (h : WFfrom nIn s P) (e : s = t) :
    WFfrom nIn t P := e ▸ h

private theorem qgwp_single {K : Type*} (nIn s : ℕ) (i : Instr K) : WFfrom nIn s [i] ↔ i.ok nIn s := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h k hk
    have : k = 0 := by simpa using hk
    subst this; simpa using h

private theorem qgwp_nil {K : Type*} (nIn s : ℕ) : WFfrom nIn s ([] : List (Instr K)) := by
  intro k hk; simp at hk

theorem samplesGen_wf (nIn d f b k cnt j0 s : ℕ) (hb : b < s) (hk : k < s) :
    WFfrom nIn s (samplesGen d f b k cnt j0 s).1 ∧
    PairsLt (samplesGen d f b k cnt j0 s).2.1 (s + (samplesGen d f b k cnt j0 s).1.length) ∧
    PairsLt (samplesGen d f b k cnt j0 s).2.2 (s + (samplesGen d f b k cnt j0 s).1.length) := by
  induction cnt generalizing j0 s with
  | zero => simp [samplesGen, PairsLt, qgwp_nil]
  | succ cnt ih =>
    obtain ⟨hw, hp⟩ := sampleGen_wf nIn d f j0 b k s hb hk
    have hl := sampleGen_length d f j0 b k s
    obtain ⟨i1, i2, i3⟩ := ih (j0 + 1) (s + (sampleGen d f j0 b k s).1.length) (by omega) (by omega)
    simp only [samplesGen, WFfrom_append, List.length_append, qgwp_cons]
    simp only [PairsLt, List.mem_cons, forall_eq_or_imp] at hp
    refine ⟨⟨hw, i1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · omega
    · exact qgwp_mono i2 (by omega)
    · omega
    · exact qgwp_mono i3 (by omega)

private theorem qgwp_accum (nIn d f b k : ℕ) : ∀ (c j : ℕ) (u0 u1 : ℕ × ℕ) (t : ℕ), b < t → k < t →
    u0.1 < t → u0.2 < t → u1.1 < t → u1.2 < t →
    WFfrom nIn t (blockGen.accum d f b k c j u0 u1 t).1 ∧
    (blockGen.accum d f b k c j u0 u1 t).2.1.1 < t + (blockGen.accum d f b k c j u0 u1 t).1.length ∧
    (blockGen.accum d f b k c j u0 u1 t).2.1.2 < t + (blockGen.accum d f b k c j u0 u1 t).1.length ∧
    (blockGen.accum d f b k c j u0 u1 t).2.2.1 < t + (blockGen.accum d f b k c j u0 u1 t).1.length ∧
    (blockGen.accum d f b k c j u0 u1 t).2.2.2 < t + (blockGen.accum d f b k c j u0 u1 t).1.length := by
  intro c
  induction c with
  | zero =>
    intro j u0 u1 t hb hk a1 a2 a3 a4
    simp only [blockGen.accum, List.length_nil]
    exact ⟨qgwp_nil _ _, by omega, by omega, by omega, by omega⟩
  | succ c ih =>
    intro j u0 u1 t hb hk a1 a2 a3 a4
    obtain ⟨hw, hp⟩ := sampleGen_wf nIn d f j b k t hb hk
    have hl := sampleGen_length d f j b k t
    simp only [PairsLt, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq] at hp
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := hp
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (j + 1) (t + (sampleGen d f j b k t).1.length,
      t + (sampleGen d f j b k t).1.length + 1)
      (t + (sampleGen d f j b k t).1.length + 2, t + (sampleGen d f j b k t).1.length + 3)
      (t + (sampleGen d f j b k t).1.length + 4) (by omega) (by omega) (by simp only; omega)
      (by simp only; omega) (by simp only; omega) (by simp only; omega)
    simp only [blockGen.accum, WFfrom_append, List.length_append, List.length_cons, List.length_nil]
    refine ⟨⟨⟨hw, ?_⟩, qgwp_wfc i1 (by simp only [hl, List.length_cons, List.length_nil]; omega)⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have : i < 4 := by simpa using hi
      interval_cases i <;> simp [Instr.ok] <;> omega
    all_goals (simp only [hl, List.length_cons, List.length_nil] at i2 i3 i4 i5 ⊢; omega)

theorem blockGen_wf (nIn d f b k Bs H j0 s : ℕ) (hb : b < s) (hk : k < s) :
    WFfrom nIn s (blockGen d f b k Bs H j0 s).1 ∧
    PairsLt (blockGen d f b k Bs H j0 s).2.1 (s + (blockGen d f b k Bs H j0 s).1.length) ∧
    PairsLt (blockGen d f b k Bs H j0 s).2.2 (s + (blockGen d f b k Bs H j0 s).1.length) := by
  induction H generalizing j0 s with
  | zero => simp [blockGen, PairsLt, qgwp_nil]
  | succ H ih =>
    obtain ⟨hw, hp⟩ := sampleGen_wf nIn d f j0 b k s hb hk
    have hl := sampleGen_length d f j0 b k s
    simp only [PairsLt, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq] at hp
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := hp
    obtain ⟨c1, c2, c3, c4, c5⟩ := qgwp_accum nIn d f b k (Bs - 1) (j0 + 1)
      (sampleGen d f j0 b k s).2.1 (sampleGen d f j0 b k s).2.2 (s + (sampleGen d f j0 b k s).1.length)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨i1, i2, i3⟩ := ih (j0 + Bs) (s + (sampleGen d f j0 b k s).1.length +
      (blockGen.accum d f b k (Bs - 1) (j0 + 1) (sampleGen d f j0 b k s).2.1 (sampleGen d f j0 b k s).2.2
        (s + (sampleGen d f j0 b k s).1.length)).1.length) (by omega) (by omega)
    rw [blockGen.eq_2]
    simp only [WFfrom_append, List.length_append, List.length_cons, qgwp_cons]
    refine ⟨⟨⟨hw, c1⟩, qgwp_wfc i1 (by omega)⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · omega
    · omega
    · exact qgwp_mono i2 (by omega)
    · omega
    · omega
    · exact qgwp_mono i3 (by omega)

private theorem qgwp_pow_lt (ys0 ys1 : List (ℕ × ℕ)) : ∀ (acc s : ℕ), acc < s →
    (powGen ys0 ys1 acc s).2 < s + (powGen ys0 ys1 acc s).1.length := by
  induction ys0 generalizing ys1 with
  | nil => intro acc s h; simp [powGen]; omega
  | cons y0 ys0 ih =>
    intro acc s h
    cases ys1 with
    | nil => simp [powGen]; omega
    | cons y1 ys1 =>
      have := ih ys1 (s + 10) (s + 11) (by omega)
      simp only [powGen, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem qgwp_pass (nIn f m H : ℕ) (U0 U1 : List (ℕ × ℕ)) : ∀ (cnt r0 g s : ℕ), PairsLt U0 s →
    PairsLt U1 s → g < s →
    WFfrom nIn s (passGen f m H U0 U1 cnt r0 g s).1 ∧
    (passGen f m H U0 U1 cnt r0 g s).2 < s + (passGen f m H U0 U1 cnt r0 g s).1.length := by
  intro cnt
  induction cnt with
  | zero => intro r0 g s h0 h1 hg; simp [passGen, qgwp_nil]; omega
  | succ cnt ih =>
    intro r0 g s h0 h1 hg
    simp only [passGen, WFfrom_append, List.length_append, List.length_cons, List.length_nil]
    obtain ⟨hr, hr1, hr2⟩ := rotGen_wf nIn f r0 0 U0 U1 s h0 h1
    generalize rotGen f r0 0 U0 U1 s = rt at *
    obtain ⟨hpw, hpq1, hpq2⟩ := padGen_wf nIn (2 ^ m - H) (s + rt.1.length)
    have hpl : (padGen (2 ^ m - H) (s + rt.1.length)).1.length = 4 * (2 ^ m - H) :=
      (padGen_length _ _).1
    generalize padGen (2 ^ m - H) (s + rt.1.length) = pd at *
    obtain ⟨hf0, hf0'⟩ := fftGen_wf nIn f m (rt.2.1 ++ pd.2.1) (s + rt.1.length + pd.1.length)
      (qgwp_append.2 ⟨qgwp_mono hr1 (by omega), qgwp_mono hpq1 (by omega)⟩)
    generalize fftGen f m (rt.2.1 ++ pd.2.1) (s + rt.1.length + pd.1.length) = F0 at *
    obtain ⟨hf1, hf1'⟩ := fftGen_wf nIn f m (rt.2.2 ++ pd.2.2) (s + rt.1.length + pd.1.length + F0.1.length)
      (qgwp_append.2 ⟨qgwp_mono hr2 (by omega), qgwp_mono hpq2 (by omega)⟩)
    generalize fftGen f m (rt.2.2 ++ pd.2.2) (s + rt.1.length + pd.1.length + F0.1.length) = F1 at *
    have hpl2 : pd.1.length = 4 * (2 ^ m - H) := hpl
    obtain ⟨hw, hw'⟩ := powGen_wf nIn F0.2 F1.2
      (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length)
      (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length + 1)
      (qgwp_mono hf0' (by omega)) (qgwp_mono hf1' (by omega)) (by omega)
    have hlt := qgwp_pow_lt F0.2 F1.2 (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length)
      (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length + 1) (by omega)
    generalize powGen F0.2 F1.2 (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length)
      (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length + 1) = pw at *
    obtain ⟨ihw, ihb⟩ := ih (r0 + 1) (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length + 1 + pw.1.length)
      (s + rt.1.length + pd.1.length + F0.1.length + F1.1.length + 1 + pw.1.length + 1)
      (qgwp_mono h0 (by omega)) (qgwp_mono h1 (by omega)) (by omega)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact qgwp_wfc hpw (by omega)
    · exact qgwp_wfc hf0 (by omega)
    · exact qgwp_wfc hf1 (by omega)
    · rw [qgwp_single]; simp [Instr.ok]
    · exact qgwp_wfc hw (by omega)
    · rw [qgwp_single]; simp only [Instr.ok]; omega
    · exact qgwp_wfc ihw (by omega)
    · omega

theorem passGen_wf (nIn f m H : ℕ) (U0 U1 : List (ℕ × ℕ)) (cnt r0 g s : ℕ) (h0 : PairsLt U0 s)
    (h1 : PairsLt U1 s) (hg : g < s) :
    WFfrom nIn s (passGen f m H U0 U1 cnt r0 g s).1 ∧
    (passGen f m H U0 U1 cnt r0 g s).2 < s + (passGen f m H U0 U1 cnt r0 g s).1.length + 1 := by
  obtain ⟨a, b⟩ := qgwp_pass nIn f m H U0 U1 cnt r0 g s h0 h1 hg
  exact ⟨a, by omega⟩

private theorem qgwp_P0 (n1 n2 : ℕ) : WFfrom (n1 + n2) 0 ([.inp 0 n1, .inp n1 n2] : List (Instr CK)) := by
  intro k hk
  have : k < 2 := by simpa using hk
  interval_cases k <;> simp [Instr.ok]

theorem colProg_wf (n1 n2 N m d f : ℕ) : WF (n1 + n2) (colProg n1 n2 N m d f) ∧ colProg n1 n2 N m d f ≠ [] := by
  constructor
  · rw [WF_iff_WFfrom]
    simp only [colProg, WFfrom_append, List.length_append, List.length_cons, List.length_nil]
    obtain ⟨hs, hs1, hs2⟩ := samplesGen_wf (n1 + n2) d f 0 1 N 0 2 (by omega) (by omega)
    generalize samplesGen d f 0 1 N 0 2 = sm at *
    obtain ⟨hpw, hpq1, hpq2⟩ := padGen_wf (n1 + n2) (2 ^ m - N) (2 + sm.1.length)
    have hpl : (padGen (2 ^ m - N) (2 + sm.1.length)).1.length = 4 * (2 ^ m - N) := (padGen_length _ _).1
    generalize padGen (2 ^ m - N) (2 + sm.1.length) = pd at *
    obtain ⟨hf0, hf0'⟩ := fftGen_wf (n1 + n2) f m (sm.2.1 ++ pd.2.1) (2 + sm.1.length + pd.1.length)
      (qgwp_append.2 ⟨qgwp_mono hs1 (by omega), qgwp_mono hpq1 (by omega)⟩)
    generalize fftGen f m (sm.2.1 ++ pd.2.1) (2 + sm.1.length + pd.1.length) = F0 at *
    obtain ⟨hf1, hf1'⟩ := fftGen_wf (n1 + n2) f m (sm.2.2 ++ pd.2.2) (2 + sm.1.length + pd.1.length + F0.1.length)
      (qgwp_append.2 ⟨qgwp_mono hs2 (by omega), qgwp_mono hpq2 (by omega)⟩)
    generalize fftGen f m (sm.2.2 ++ pd.2.2) (2 + sm.1.length + pd.1.length + F0.1.length) = F1 at *
    obtain ⟨hw, hw'⟩ := powGen_wf (n1 + n2) F0.2 F1.2
      (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length)
      (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length + 1)
      (qgwp_mono hf0' (by omega)) (qgwp_mono hf1' (by omega)) (by omega)
    have hlt := qgwp_pow_lt F0.2 F1.2 (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length)
      (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length + 1) (by omega)
    generalize powGen F0.2 F1.2 (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length)
      (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length + 1) = pw at *
    have hv := validGen_wf (n1 + n2) 0 1 pw.2
      (2 + sm.1.length + pd.1.length + F0.1.length + F1.1.length + 1 + pw.1.length) (by omega) (by omega)
      (by omega)
    refine ⟨⟨⟨⟨⟨⟨⟨qgwp_P0 n1 n2, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact qgwp_wfc hs (by omega)
    · exact qgwp_wfc hpw (by omega)
    · exact qgwp_wfc hf0 (by omega)
    · exact qgwp_wfc hf1 (by omega)
    · rw [qgwp_single]; simp [Instr.ok]
    · exact qgwp_wfc hw (by omega)
    · exact qgwp_wfc hv (by omega)
  · simp [colProg]

theorem growProg_wf (n1 n2 H Bs Rr m d f : ℕ) :
    WF (n1 + n2) (growProg n1 n2 H Bs Rr m d f) ∧ growProg n1 n2 H Bs Rr m d f ≠ [] := by
  constructor
  · rw [WF_iff_WFfrom]
    simp only [growProg, WFfrom_append, List.length_append, List.length_cons, List.length_nil]
    obtain ⟨hb, hb1, hb2⟩ := blockGen_wf (n1 + n2) d f 0 1 Bs H 0 2 (by omega) (by omega)
    generalize blockGen d f 0 1 Bs H 0 2 = bl at *
    obtain ⟨hp, hp'⟩ := qgwp_pass (n1 + n2) f m H bl.2.1 bl.2.2 Rr 0 (2 + bl.1.length)
      (2 + bl.1.length + 1) (qgwp_mono hb1 (by omega)) (qgwp_mono hb2 (by omega)) (by omega)
    generalize passGen f m H bl.2.1 bl.2.2 Rr 0 (2 + bl.1.length) (2 + bl.1.length + 1) = ps at *
    have hv := validGen_wf (n1 + n2) 0 1 ps.2 (2 + bl.1.length + 1 + ps.1.length) (by omega) (by omega)
      (by omega)
    refine ⟨⟨⟨⟨qgwp_P0 n1 n2, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact qgwp_wfc hb (by omega)
    · rw [qgwp_single]; simp [Instr.ok]
    · exact qgwp_wfc hp (by omega)
    · exact qgwp_wfc hv (by omega)
  · simp [growProg]

end GwPaper.Qg

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjPiece
import GwPaper.CjSymm

/-!
# CjCubicPieces: window-free Lemma S for the cubic phase, `c > 0` (package)

Complete the cube: with `s₀ = b/(3c)`, `w = a - b²/(3c)`, `φ_y(s) = c (s + s₀)³ + w (s + s₀) + const`, so
`cdG y = ½ e^{i·const} ∫_{s₀-1}^{s₀+1} e^{i(c v³ + w v)} dv` (`intervalIntegral.integral_comp_add_right`).
Put `ψ(v) = c v³ + w v`, `ψ' = 3c v² + w`, `ψ'' = 6 c v`.
* `w = -3cσ² ≤ 0` (`σ ≥ 0`): stationary points `±σ`. The real line splits into `(-∞,-σ]`, `[-σ,0]`, `[0,σ]`, `[σ,∞)`;
  on each, `ψ'` and `ψ''` have constant sign. Intersect with the window `[s₀-1, s₀+1]` (a sub-interval of a piece
  has a 2-sublevel set no longer than the one measured from the piece's stationary end: `ψ` is monotone there and
  `|ψ'|` grows away from `±σ`). Outer pieces: `ψ(σ+d) - ψ(σ) = c d²(d + 3σ)` ⇒ bound `d₁` if `c d₁²(d₁+3σ) ≥ 2`
  (`cj_vdc_inc`; mirror on `(-∞,-σ]` by `cj_vdc_neg_right`/symmetry `v ↦ -v`). Inner pieces: `ψ(σ) - ψ(σ-d) =
  -c d²(3σ - d)`, so `cj_vdc_neg_right` measured from `σ` gives `d₂` if `d₂ ≤ σ` and `c d₂²(3σ - d₂) ≥ 2`; otherwise
  the trivial bound `σ`. Sum of four pieces `≤ 2(d₁ + min(σ, d₂))`, times `½`.
* `w ≥ 0`: `ψ' ≥ 0`, pieces `(-∞,0]`, `[0,∞)` measured from `0`: `ψ(d) - ψ(0) = c d³ + w d ≥ c d³`; bound `d₀` if
  `c d₀³ ≥ 2`; total `≤ ½·2·2 d₀`... i.e. `‖G‖ ≤ d₀`.
`cj_vdc_inc` needs `ψ' > 0` strictly: at the stationary ends `±σ` (and at `0` when `w = 0`) cut an `ε`-gap
(trivial bound `ε`) and let `ε → 0`, as in CjVdcRoot.
Implementation: use `cj_vdc_*` from CjVdc/CjVdcRefl directly on `ψ` (not `CjPieceOK`, whose phase is `cdPhi`), with
the window cut points `max(s₀-1, ·)`, `min(s₀+1, ·)` (`intervalIntegral.integral_add_adjacent_intervals`, up to five
pieces, empty pieces have integral `0`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The completed cube `ψ(v) = c v³ + w v`. -/
private def cjcpPsi (c w v : ℝ) : ℝ := c * v ^ 3 + w * v

private lemma cjcp_hd (c w v : ℝ) : HasDerivAt (cjcpPsi c w) (3 * c * v ^ 2 + w) v := by
  have h := (((hasDerivAt_id v).pow 3).const_mul c).add ((hasDerivAt_id v).const_mul w)
  unfold cjcpPsi
  convert h using 1
  · ext s; simp
  · simp; ring

private lemma cjcp_hdd (c w v : ℝ) : HasDerivAt (fun x => 3 * c * x ^ 2 + w) (6 * c * v) v := by
  have h := (((hasDerivAt_id v).pow 2).const_mul (3 * c)).add_const w
  convert h using 1
  · ext s; simp
  · simp; ring

private lemma cjcp_cont (c w : ℝ) : Continuous (cjcpPsi c w) := by
  unfold cjcpPsi; fun_prop

private lemma cjcp_ii (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) :
    IntervalIntegrable (fun v => Complex.exp (Complex.I * (f v : ℂ))) volume p q :=
  (by fun_prop : Continuous fun v => Complex.exp (Complex.I * (f v : ℂ))).intervalIntegrable p q

private lemma cjcp_gap_left (f : ℝ → ℝ) (hf : Continuous f) (p q L : ℝ) (hpq : p ≤ q) (hL : 0 ≤ L)
    (h : ∀ p', p < p' → p' ≤ q → ‖∫ v in p'..q, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hq : p + ε ≤ q
  · rw [← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf p (p + ε))
      (cjcp_ii f hf (p + ε) q)]
    have h3 := cj_vdc_trivial f hf p (p + ε) (by linarith)
    have h4 := h (p + ε) (by linarith) hq
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ L + ε := by linarith
  · have h3 := cj_vdc_trivial f hf p q hpq
    linarith

private lemma cjcp_gap_right (f : ℝ → ℝ) (hf : Continuous f) (p q L : ℝ) (hpq : p ≤ q) (hL : 0 ≤ L)
    (h : ∀ q', p ≤ q' → q' < q → ‖∫ v in p..q', Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hq : p ≤ q - ε
  · rw [← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf p (q - ε))
      (cjcp_ii f hf (q - ε) q)]
    have h3 := cj_vdc_trivial f hf (q - ε) q (by linarith)
    have h4 := h (q - ε) hq (by linarith)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ L + ε := by linarith
  · have h3 := cj_vdc_trivial f hf p q hpq
    linarith

/-- Reflection `v ↦ -v` (the cube `ψ` is odd). -/
private lemma cjcp_refl (c w p q : ℝ) (hpq : p ≤ q) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (cjcpPsi c w v : ℂ))‖ =
    ‖∫ v in (-q)..(-p), Complex.exp (Complex.I * (cjcpPsi c w v : ℂ))‖ := by
  rw [← intervalIntegral.integral_comp_neg
    (fun v => Complex.exp (Complex.I * (cjcpPsi c w v : ℂ)))]
  have h : ∀ v, Complex.exp (Complex.I * (cjcpPsi c w (-v) : ℂ))
      = (starRingEnd ℂ) (Complex.exp (Complex.I * (cjcpPsi c w v : ℂ))) := by
    intro v
    rw [← Complex.exp_conj]
    congr 1
    simp only [cjcpPsi, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq, integral_conj,
    Complex.norm_conj]

/-- A degenerate piece has integral `0`. -/
private lemma cjcp_deg (f : ℝ → ℝ) (p q L : ℝ) (hL : 0 ≤ L) (P : Prop) (h : p = q ∨ P)
    (hP : P → ‖∫ v in p..q, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ L := by
  rcases h with h | h
  · subst h; simpa using hL
  · exact hP h

/-- Clamping of cut points to the window `[A, B]`. -/
private lemma cjcp_clamp (A B x y : ℝ) (hAB : A ≤ B) (hxy : x ≤ y) :
    A ≤ max A (min B x) ∧ max A (min B x) ≤ B ∧ max A (min B x) ≤ max A (min B y) ∧
    (A = max A (min B x) ∨ max A (min B x) ≤ x) ∧ (max A (min B x) = B ∨ x ≤ max A (min B x)) ∧
    (max A (min B x) = max A (min B y) ∨ (x ≤ max A (min B x) ∧ max A (min B y) ≤ y)) := by
  refine ⟨le_max_left _ _, max_le hAB (min_le_left _ _),
    max_le_max le_rfl (min_le_min le_rfl hxy), ?_, ?_, ?_⟩
  · rcases le_total A (min B x) with h | h
    · right; rw [max_eq_right h]; exact min_le_right _ _
    · left; rw [max_eq_left h]
  · rcases le_total B x with h | h
    · left; rw [min_eq_left h, max_eq_right hAB]
    · right; rw [min_eq_right h]; exact le_max_right _ _
  · rcases le_total B x with h | h
    · left; rw [min_eq_left h, min_eq_left (h.trans hxy)]
    · rcases le_total y A with h' | h'
      · left
        rw [max_eq_left ((min_le_right _ _).trans (hxy.trans h')),
          max_eq_left ((min_le_right _ _).trans h')]
      · right
        refine ⟨by rw [min_eq_right h]; exact le_max_right _ _, max_le h' (min_le_right _ _)⟩

/-- Completing the cube. -/
private lemma cjcp_reduce (a b c : ℝ) (hc : c ≠ 0) :
    ‖cdG ![a, b, c]‖ = (1 / 2) * ‖∫ v in (b / (3 * c) - 1)..(b / (3 * c) + 1),
      Complex.exp (Complex.I * (cjcpPsi c (a - b ^ 2 / (3 * c)) v : ℂ))‖ := by
  set s₀ := b / (3 * c) with hs₀
  set K : ℝ := -c * s₀ ^ 3 + b * s₀ ^ 2 - a * s₀ with hK
  have hphi : ∀ s : ℝ, cdPhi ![a, b, c] s = cjcpPsi c (a - b ^ 2 / (3 * c)) (s + s₀) + K := by
    intro s
    simp only [cdPhi, cjcpPsi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hK, hs₀]
    field_simp
    ring
  have hpt : ∀ s : ℝ, Complex.exp (Complex.I * (cdPhi ![a, b, c] s : ℂ)) =
      Complex.exp (Complex.I * (K : ℂ)) *
        Complex.exp (Complex.I * (cjcpPsi c (a - b ^ 2 / (3 * c)) (s + s₀) : ℂ)) := by
    intro s
    rw [hphi, ← Complex.exp_add]
    congr 1
    push_cast; ring
  unfold cdG
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right
      (fun v => Complex.exp (Complex.I * (cjcpPsi c (a - b ^ 2 / (3 * c)) v : ℂ))) s₀]
  rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num
  ring_nf

/-- Outer piece `[σ, ∞)` of the cube with `w = -3cσ²`. -/
private lemma cjcp_outer (c σ d1 : ℝ) (hc : 0 < c) (hσ : 0 ≤ σ) (hd1 : 0 ≤ d1)
    (h1 : 2 ≤ c * d1 ^ 2 * (d1 + 3 * σ)) (p q : ℝ) (hpq : p ≤ q) (hp : σ ≤ p) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (cjcpPsi c (-(3 * c * σ ^ 2)) v : ℂ))‖ ≤ d1 := by
  apply cjcp_gap_left _ (cjcp_cont _ _) p q d1 hpq hd1
  intro p' hp' hp'q
  apply cj_vdc_inc (cjcpPsi c (-(3 * c * σ ^ 2))) (fun x => 3 * c * x ^ 2 + -(3 * c * σ ^ 2))
    (fun x => 6 * c * x) p' q d1 hp'q hd1 (cjcp_hd _ _) (cjcp_hdd _ _) (by fun_prop)
  · intro v hv
    have hv1 : σ < v := by linarith [hv.1]
    have h2 : σ ^ 2 < v ^ 2 := by nlinarith
    have := mul_pos hc (sub_pos.2 h2)
    linarith
  · intro v hv
    have : 0 ≤ v := by linarith [hv.1]
    positivity
  · by_cases hle : p' + d1 ≤ q
    · refine Or.inr ⟨hle, ?_⟩
      have hint : 0 ≤ 3 * c * d1 * ((p' - σ) * (p' + σ + d1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      simp only [cjcpPsi]
      nlinarith [hint, h1]
    · exact Or.inl (by linarith)

/-- Inner piece `[0, σ]` of the cube with `w = -3cσ²`. -/
private lemma cjcp_inner (c σ d2 : ℝ) (hc : 0 < c)
    (h2 : σ ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ σ ∧ 2 ≤ c * d2 ^ 2 * (3 * σ - d2)))
    (p q : ℝ) (hpq : p ≤ q) (hp : 0 ≤ p) (hq : q ≤ σ) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (cjcpPsi c (-(3 * c * σ ^ 2)) v : ℂ))‖ ≤ min σ d2 := by
  rcases h2 with h | ⟨hd2, hd2σ, h2⟩
  · rw [min_eq_left h]
    exact (cj_vdc_trivial _ (cjcp_cont _ _) p q hpq).trans (by linarith)
  rw [min_eq_right hd2σ]
  apply cjcp_gap_right _ (cjcp_cont _ _) p q d2 hpq hd2
  intro q' hpq' hq'
  apply cj_vdc_neg_right (cjcpPsi c (-(3 * c * σ ^ 2))) (fun x => 3 * c * x ^ 2 + -(3 * c * σ ^ 2))
    (fun x => 6 * c * x) p q' d2 hpq' hd2 (cjcp_hd _ _) (cjcp_hdd _ _) (by fun_prop)
  · intro v hv
    have hv0 : 0 ≤ v := by linarith [hv.1]
    have hv1 : v < σ := by linarith [hv.2]
    have h2 : v ^ 2 < σ ^ 2 := by nlinarith
    have := mul_pos hc (sub_pos.2 h2)
    linarith
  · intro v hv
    have : 0 ≤ v := by linarith [hv.1]
    positivity
  · by_cases hle : p ≤ q' - d2
    · refine Or.inr ⟨hle, ?_⟩
      have hint : 0 ≤ 3 * c * d2 * ((σ - q') * (σ + q' - d2)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      simp only [cjcpPsi]
      nlinarith [hint, h2]
    · exact Or.inl (by linarith)

/-- Half line `[0, ∞)` of the cube with `w ≥ 0`. -/
private lemma cjcp_half (c w d0 : ℝ) (hc : 0 < c) (hw : 0 ≤ w) (hd0 : 0 ≤ d0)
    (h0 : 2 ≤ c * d0 ^ 3) (p q : ℝ) (hpq : p ≤ q) (hp : 0 ≤ p) :
    ‖∫ v in p..q, Complex.exp (Complex.I * (cjcpPsi c w v : ℂ))‖ ≤ d0 := by
  apply cjcp_gap_left _ (cjcp_cont _ _) p q d0 hpq hd0
  intro p' hp' hp'q
  apply cj_vdc_inc (cjcpPsi c w) (fun x => 3 * c * x ^ 2 + w)
    (fun x => 6 * c * x) p' q d0 hp'q hd0 (cjcp_hd _ _) (cjcp_hdd _ _) (by fun_prop)
  · intro v hv
    have hv1 : 0 < v := by linarith [hv.1]
    positivity
  · intro v hv
    have : 0 ≤ v := by linarith [hv.1]
    positivity
  · by_cases hle : p' + d0 ≤ q
    · refine Or.inr ⟨hle, ?_⟩
      have hp'0 : 0 ≤ p' := by linarith
      have hint : 0 ≤ c * (3 * p' ^ 2 * d0 + 3 * p' * d0 ^ 2) + w * d0 := by positivity
      simp only [cjcpPsi]
      nlinarith [hint, h0]
    · exact Or.inl (by linarith)


theorem cj_cubic_neg (a b c σ d1 d2 : ℝ) (hc : 0 < c) (hσ : 0 ≤ σ) (hw : a - b ^ 2 / (3 * c) = -(3 * c * σ ^ 2))
    (hd1 : 0 ≤ d1) (h1 : 2 ≤ c * d1 ^ 2 * (d1 + 3 * σ))
    (h2 : σ ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ σ ∧ 2 ≤ c * d2 ^ 2 * (3 * σ - d2))) :
    ‖cdG ![a, b, c]‖ ≤ d1 + min σ d2 := by
  rw [cjcp_reduce a b c hc.ne', hw]
  have hAB : b / (3 * c) - 1 ≤ b / (3 * c) + 1 := by linarith
  set A := b / (3 * c) - 1
  set B := b / (3 * c) + 1
  set f := cjcpPsi c (-(3 * c * σ ^ 2)) with hf_def
  have hf : Continuous f := cjcp_cont _ _
  have hd2 : 0 ≤ min σ d2 := by
    rcases h2 with h | ⟨h, -⟩
    · exact le_min hσ (hσ.trans h)
    · exact le_min hσ h
  obtain ⟨hA1, -, h12, hl1, -, hm12⟩ := cjcp_clamp A B (-σ) 0 hAB (by linarith)
  obtain ⟨-, -, h23, -, -, hm23⟩ := cjcp_clamp A B 0 σ hAB hσ
  obtain ⟨-, hB3, -, -, hr3, -⟩ := cjcp_clamp A B σ σ hAB le_rfl
  set m1 := max A (min B (-σ))
  set m2 := max A (min B 0)
  set m3 := max A (min B σ)
  have I1 : ‖∫ v in A..m1, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ d1 :=
    cjcp_deg f A m1 d1 hd1 _ hl1 (fun h => by
      rw [hf_def, cjcp_refl c _ A m1 hA1]
      exact cjcp_outer c σ d1 hc hσ hd1 h1 (-m1) (-A) (by linarith) (by linarith))
  have I2 : ‖∫ v in m1..m2, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ min σ d2 :=
    cjcp_deg f m1 m2 _ hd2 _ hm12 (fun h => by
      rw [hf_def, cjcp_refl c _ m1 m2 h12]
      exact cjcp_inner c σ d2 hc h2 (-m2) (-m1) (by linarith) (by linarith) (by linarith))
  have I3 : ‖∫ v in m2..m3, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ min σ d2 :=
    cjcp_deg f m2 m3 _ hd2 _ hm23 (fun h =>
      cjcp_inner c σ d2 hc h2 m2 m3 h23 h.1 h.2)
  have I4 : ‖∫ v in m3..B, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ d1 :=
    cjcp_deg f m3 B d1 hd1 _ hr3 (fun h =>
      cjcp_outer c σ d1 hc hσ hd1 h1 m3 B hB3 h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf A m1) (cjcp_ii f hf m1 B),
    ← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf m1 m2) (cjcp_ii f hf m2 B),
    ← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf m2 m3) (cjcp_ii f hf m3 B)]
  have := norm_add_le (∫ v in A..m1, Complex.exp (Complex.I * (f v : ℂ)))
    ((∫ v in m1..m2, Complex.exp (Complex.I * (f v : ℂ))) +
      ((∫ v in m2..m3, Complex.exp (Complex.I * (f v : ℂ))) +
        ∫ v in m3..B, Complex.exp (Complex.I * (f v : ℂ))))
  have := norm_add_le (∫ v in m1..m2, Complex.exp (Complex.I * (f v : ℂ)))
      ((∫ v in m2..m3, Complex.exp (Complex.I * (f v : ℂ))) +
        ∫ v in m3..B, Complex.exp (Complex.I * (f v : ℂ)))
  have := norm_add_le (∫ v in m2..m3, Complex.exp (Complex.I * (f v : ℂ)))
        (∫ v in m3..B, Complex.exp (Complex.I * (f v : ℂ)))
  linarith

theorem cj_cubic_pos (a b c d0 : ℝ) (hc : 0 < c) (hw : 0 ≤ a - b ^ 2 / (3 * c)) (hd0 : 0 ≤ d0)
    (h0 : 2 ≤ c * d0 ^ 3) : ‖cdG ![a, b, c]‖ ≤ d0 := by
  rw [cjcp_reduce a b c hc.ne']
  have hAB : b / (3 * c) - 1 ≤ b / (3 * c) + 1 := by linarith
  set w := a - b ^ 2 / (3 * c)
  set A := b / (3 * c) - 1
  set B := b / (3 * c) + 1
  set f := cjcpPsi c w with hf_def
  have hf : Continuous f := cjcp_cont _ _
  obtain ⟨hA1, hB1, -, hl1, hr1, -⟩ := cjcp_clamp A B 0 0 hAB le_rfl
  set m := max A (min B 0)
  have I1 : ‖∫ v in A..m, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ d0 :=
    cjcp_deg f A m d0 hd0 _ hl1 (fun h => by
      rw [hf_def, cjcp_refl c _ A m hA1]
      exact cjcp_half c w d0 hc hw hd0 h0 (-m) (-A) (by linarith) (by linarith))
  have I2 : ‖∫ v in m..B, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ d0 :=
    cjcp_deg f m B d0 hd0 _ hr1 (fun h =>
      cjcp_half c w d0 hc hw hd0 h0 m B hB1 h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (cjcp_ii f hf A m) (cjcp_ii f hf m B)]
  have := norm_add_le (∫ v in A..m, Complex.exp (Complex.I * (f v : ℂ)))
    (∫ v in m..B, Complex.exp (Complex.I * (f v : ℂ)))
  linarith

end GwPaper.Cr

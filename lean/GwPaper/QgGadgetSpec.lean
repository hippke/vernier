-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgSub
import GwPaper.QgMul

/-!
# Uniform gadget specification (package `QgGadgetSpec`)

Statements. For instruction number `k` of a program with `nIn` input wires (`ins.ok nIn k`), output block at
`regBase p nIn k`, operand registers at `regBase p nIn a` (`a < k`), on a state whose block `k` is zero and whose
registers `a < k` hold `vs.getD a 0`:
* the gadget writes `(bvInterp p x κ).step vs ins` into register `k` and changes no wire outside block `k`;
* every gadget has at most `16 p²` gates (`p ≥ 1`).

Source: assembles `QgGadgets`, `QgSub`, `QgMul`.

Proof plan.
1. `cases ins`; `Instr.ok` gives `a < k` etc., hence `Sep p (regBase p nIn k) (regBase p nIn a)` (`regBase`:
   `nIn + a Q + p ≤ nIn + k Q` since `p ≤ Q p`, `Nat.mul_le_mul_right`, `nlinarith`), and for `inp s w`:
   `s + w ≤ nIn ≤ regBase p nIn k`.
2. Apply the matching `gadget_*_spec`; rewrite the operand values with the hypothesis `hvs` (`Interp.step`,
   `bvInterp`, `dflt = 0`).  For gadgets whose frame is `[o, o+p)` it implies the frame `[o, o + Q p)`.
3. Lengths: `gadget_simple_length` (`3p ≤ 16p²`), `gadget_add_length`, `gadget_sub_length` (`8p+1 ≤ 16 p²` for
   `p ≥ 1`), `gadget_mul_length` (`7p² + p ≤ 16p²`); `nlinarith`.
-/

namespace GwPaper.Qg

variable {K : Type*}

private lemma qgg_Q_ge (p : ℕ) : p ≤ Q p := by
  unfold Q; nlinarith

private lemma qgg_frame_conv (p o v : ℕ) (h : v < o ∨ o + Q p ≤ v) : v < o ∨ o + p ≤ v := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by have := qgg_Q_ge p; omega)

private lemma qgg_regBase_succ (p nIn k : ℕ) : regBase p nIn (k + 1) = regBase p nIn k + Q p := by
  unfold regBase; ring

private lemma qgg_sep (p nIn k a : ℕ) (ha : a < k) : Sep p (regBase p nIn k) (regBase p nIn a) := by
  unfold Sep
  left
  unfold regBase
  have h1 : (a + 1) * Q p ≤ k * Q p := Nat.mul_le_mul_right _ ha
  have h2 : p ≤ Q p := qgg_Q_ge p
  nlinarith

theorem gadget_spec (p : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (nIn k : ℕ) (ins : Instr K) (hok : ins.ok nIn k)
    (x : ℕ → Bool) (vs : List (BitVec p))
    (hvs : ∀ a < k, readReg p x (regBase p nIn a) = vs.getD a 0)
    (hblk : ∀ j < Q p, x (regBase p nIn k + j) = false) :
    readReg p ((gadget p κ (regBase p nIn k) (regBase p nIn) ins).act x) (regBase p nIn k) =
      (bvInterp p x κ).step vs ins ∧
    ∀ v, (v < regBase p nIn k ∨ regBase p nIn (k + 1) ≤ v) →
      (gadget p κ (regBase p nIn k) (regBase p nIn) ins).act x v = x v := by
  have hQ := qgg_Q_ge p
  cases ins with
  | inp s w =>
    have hs : s + w ≤ regBase p nIn k := le_trans hok (Nat.le_add_right _ _)
    obtain ⟨h1, h2⟩ := gadget_inp_spec p κ (regBase p nIn k) (regBase p nIn) s w x hs hblk
    refine ⟨h1, fun v hv => h2 v ?_⟩
    rw [qgg_regBase_succ] at hv
    exact qgg_frame_conv p _ v hv
  | cnst c =>
    obtain ⟨h1, h2⟩ := gadget_cnst_spec p κ (regBase p nIn k) (regBase p nIn) c x hblk
    refine ⟨h1, fun v hv => h2 v ?_⟩
    rw [qgg_regBase_succ] at hv
    exact qgg_frame_conv p _ v hv
  | add a b =>
    have ha : a < k := hok.1
    have hb : b < k := hok.2
    obtain ⟨h1, h2⟩ := gadget_add_spec p κ (regBase p nIn k) (regBase p nIn) a b x
      (qgg_sep p nIn k a ha) (qgg_sep p nIn k b hb) hblk
    have e : (bvInterp p x κ).step vs (.add a b) = vs.getD a 0 + vs.getD b 0 := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha, hvs b hb]
    · rw [qgg_regBase_succ] at hv; exact hv
  | sub a b =>
    have ha : a < k := hok.1
    have hb : b < k := hok.2
    obtain ⟨h1, h2⟩ := gadget_sub_spec p κ (regBase p nIn k) (regBase p nIn) a b x
      (qgg_sep p nIn k a ha) (qgg_sep p nIn k b hb) hblk
    have e : (bvInterp p x κ).step vs (.sub a b) = vs.getD a 0 - vs.getD b 0 := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha, hvs b hb]
    · rw [qgg_regBase_succ] at hv; exact hv
  | mul a b =>
    have ha : a < k := hok.1
    have hb : b < k := hok.2
    obtain ⟨h1, h2⟩ := gadget_mul_spec p κ (regBase p nIn k) (regBase p nIn) a b x
      (qgg_sep p nIn k a ha) (qgg_sep p nIn k b hb) hblk
    have e : (bvInterp p x κ).step vs (.mul a b) = vs.getD a 0 * vs.getD b 0 := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha, hvs b hb]
    · rw [qgg_regBase_succ] at hv; exact hv
  | sar a k' =>
    have ha : a < k := hok
    obtain ⟨h1, h2⟩ := gadget_sar_spec p hp κ (regBase p nIn k) (regBase p nIn) a k' x
      (qgg_sep p nIn k a ha) hblk
    have e : (bvInterp p x κ).step vs (.sar a k') = (vs.getD a 0).sshiftRight k' := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha]
    · rw [qgg_regBase_succ] at hv; exact qgg_frame_conv p _ v hv
  | ge0 a =>
    have ha : a < k := hok
    obtain ⟨h1, h2⟩ := gadget_ge0_spec p hp κ (regBase p nIn k) (regBase p nIn) a x
      (qgg_sep p nIn k a ha) hblk
    have e : (bvInterp p x κ).step vs (.ge0 a) = (if (vs.getD a 0).msb then 0 else 1) := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha]
    · rw [qgg_regBase_succ] at hv; exact qgg_frame_conv p _ v hv
  | bnot a =>
    have ha : a < k := hok
    obtain ⟨h1, h2⟩ := gadget_bnot_spec p κ (regBase p nIn k) (regBase p nIn) a x
      (qgg_sep p nIn k a ha) hblk
    have e : (bvInterp p x κ).step vs (.bnot a) = ~~~(vs.getD a 0) := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha]
    · rw [qgg_regBase_succ] at hv; exact qgg_frame_conv p _ v hv
  | band a b =>
    have ha : a < k := hok.1
    have hb : b < k := hok.2
    obtain ⟨h1, h2⟩ := gadget_band_spec p κ (regBase p nIn k) (regBase p nIn) a b x
      (qgg_sep p nIn k a ha) (qgg_sep p nIn k b hb) hblk
    have e : (bvInterp p x κ).step vs (.band a b) = vs.getD a 0 &&& vs.getD b 0 := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha, hvs b hb]
    · rw [qgg_regBase_succ] at hv; exact qgg_frame_conv p _ v hv
  | bor a b =>
    have ha : a < k := hok.1
    have hb : b < k := hok.2
    obtain ⟨h1, h2⟩ := gadget_bor_spec p κ (regBase p nIn k) (regBase p nIn) a b x
      (qgg_sep p nIn k a ha) (qgg_sep p nIn k b hb) hblk
    have e : (bvInterp p x κ).step vs (.bor a b) = vs.getD a 0 ||| vs.getD b 0 := rfl
    refine ⟨?_, fun v hv => h2 v ?_⟩
    · rw [e, h1, hvs a ha, hvs b hb]
    · rw [qgg_regBase_succ] at hv; exact qgg_frame_conv p _ v hv

theorem gadget_length_le (p : ℕ) (hp : 1 ≤ p) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) (ins : Instr K) :
    (gadget p κ o rb ins).length ≤ 16 * p ^ 2 := by
  have hp2 : p ≤ p ^ 2 := by nlinarith
  cases ins with
  | add a b =>
    rw [gadget_add_length]; nlinarith
  | sub a b =>
    rw [gadget_sub_length]; nlinarith
  | mul a b =>
    exact le_trans (gadget_mul_length p κ o rb a b) (by nlinarith)
  | inp s w =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | cnst c =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | sar a k =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | ge0 a =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | bnot a =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | band a b =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)
  | bor a b =>
    exact le_trans (gadget_simple_length p hp κ o rb _ (by intro a b; simp)) (by nlinarith)

end GwPaper.Qg

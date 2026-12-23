-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdWinBox
import GwExponent.Algebra.ProdZeroOut
import GwExponent.Algebra.ChirpFrame

/-!
# FACTORS Lemma 1.1 (b): frame estimate for the centred chirp window (package `ProdWinFrame`)

For `1 ≤ mA ≤ m`, `m³ - mA³` even, `ρ = mA³/m³`, and every `k ≥ 8`:
  `FrameBound (zeroOut (winSet m mA) (chirpMean m h)) k (C_W (ρ h²)^k / (ρ⁶ m⁶))`,  `C_W = 729 · 64 · Cbox8`,
written as `C_W · (mA³ h²/m³)^k / (mA¹⁸/m¹²)` (window energy `h_A² = ρ h²`, `N_A = ρ⁶ n²` resolvable cells).
Source: FACTORS.md Lemma 1.1 (b) ("run the proof of LOWER Lemma 1.4 unchanged"): here literally
`frame_of_boxCount` (FrameJ) on the letter type `WinL m mA × Fin 2`.

Proof plan.
1. `frame_of_boxCount (chirpM m) _ (fun l : WinL m mA => chirpVec m l.1) (h/√(m³)) (win_boxCount …) k hk`:
   constant `729 · 64 Cbox8 m¹² mA⁶ · (card WinL)^{k-8} · (h/√(m³))^{2k}`; `card_winL`.
2. Relabel as in `chirp_frame` (ChirpFrame): `chirp_label_equiv`, `frameBound_equiv`; this gives the frame bound
   for `θ ↦ (fun (i : WinL m mA × Fin 2) => chirpMean m h θ (i.1.1, i.2))`.
3. `frameBound_zeroOut_of_emb` with `e i = (i.1.1, i.2)` (injective: `Subtype.ext`, `Prod.ext`), image `winSet m mA`
   (unfold `winSet`, `Finset.mem_filter`), `K ≥ 0` (`positivity`).
4. Constant: `64·729 Cbox8 m¹² mA⁶ (mA³)^{k-8} h^{2k}/m^{3k} = 729·64 Cbox8 (mA³h²/m³)^k m¹²/mA¹⁸`
   (`obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk`, `pow_add`, `Real.sq_sqrt`, `field_simp`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The constant of the window frame bound: the box-count constant of `win_boxCount` times
`(card WinL)^{k-8} (h/√(m³))^{2k}`, rewritten as `729·64·Cbox8 (mA³h²/m³)^k / (mA¹⁸/m¹²)`. -/
private theorem win_const_eq {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (h : ℝ) (k : ℕ) (hk : 8 ≤ k) :
    729 * (64 * (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (mA : ℝ) ^ 6) * ((Fintype.card (WinL m mA) : ℕ) : ℝ) ^ (k - 8)
      * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k)
    = 729 * 64 * (Cbox8 : ℝ) * ((mA : ℝ) ^ 3 * h ^ 2 / (m : ℝ) ^ 3) ^ k / ((mA : ℝ) ^ 18 / (m : ℝ) ^ 12) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmA0 : (mA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [card_winL hmA]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hx]
  push_cast
  rw [show h ^ (2 * (8 + k')) = (h ^ 2) ^ (8 + k') from by rw [← pow_mul, mul_comm]]
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ hm0
  have hm12 : (m : ℝ) ^ 12 ≠ 0 := pow_ne_zero _ hm0
  rw [div_pow, div_div_eq_mul_div]
  field_simp
  ring

/-- The box count of the window letters, transported to the labels `Label m`:
the frame bound of `frame_of_boxCount` for the window letters, in the chirp labelling. -/
private theorem win_frame_label {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (hpar : 2 ∣ m ^ 3 - mA ^ 3)
    (h : ℝ) (k : ℕ) (hk : 8 ≤ k) :
    FrameBound (fun (θ : Label m) (a : WinL m mA × Fin 2) => chirpMean m h θ (a.1.1, a.2)) k
      (729 * (64 * (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (mA : ℝ) ^ 6) * ((Fintype.card (WinL m mA) : ℕ) : ℝ) ^ (k - 8)
        * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k)) := by
  have hm1 : 1 ≤ m := le_trans hmA1 hmA
  have hbox := win_boxCount hmA1 hmA hpar
  have hF := frame_of_boxCount (chirpM m) (fun d => Nat.one_le_pow _ _ hm1)
    (fun l : WinL m mA => chirpVec m l.1) (h / Real.sqrt ((m : ℝ) ^ 3)) hbox k hk
  obtain ⟨e, he⟩ := chirp_label_equiv m
  have hF' := frameBound_equiv e _ hF
  have hfun : (fun (θ : Label m) (a : WinL m mA × Fin 2) => chirpMean m h θ (a.1.1, a.2))
      = (fun θ => phaseMean (h / Real.sqrt ((m : ℝ) ^ 3)) (fun l : WinL m mA => chirpVec m l.1) (e θ)) :=
    funext fun θ => funext fun a => he h θ (a.1.1, a.2)
  rw [hfun]
  exact hF'

/-- The letters of the centred window are the images of the window samples and both quadratures. -/
private theorem winSet_mem_iff (m mA : ℕ) (i : CIdx m) :
    i ∈ winSet m mA ↔ ∃ a : WinL m mA × Fin 2, (a.1.1, a.2) = i := by
  obtain ⟨l, q⟩ := i
  constructor
  · intro hi
    simp only [winSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨⟨l, hi⟩, q⟩, rfl⟩
  · rintro ⟨⟨⟨l', hl'⟩, q'⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [winSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hl'

theorem win_frame {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (hpar : 2 ∣ m ^ 3 - mA ^ 3) (h : ℝ) (k : ℕ)
    (hk : 8 ≤ k) :
    FrameBound (zeroOut (winSet m mA) (chirpMean m h)) k
      (729 * 64 * (Cbox8 : ℝ) * ((mA : ℝ) ^ 3 * h ^ 2 / (m : ℝ) ^ 3) ^ k / ((mA : ℝ) ^ 18 / (m : ℝ) ^ 12)) := by
  have hinj : Function.Injective (fun a : WinL m mA × Fin 2 => ((a.1.1, a.2) : CIdx m)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Subtype.ext hab.1) hab.2
  have hK : (0 : ℝ) ≤ 729 * (64 * (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (mA : ℝ) ^ 6) * ((Fintype.card (WinL m mA) : ℕ) : ℝ) ^ (k - 8)
        * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k) := by
    rw [pow_mul]
    positivity
  rw [← win_const_eq hmA1 hmA h k hk]
  exact frameBound_zeroOut_of_emb (chirpMean m h) (fun a : WinL m mA × Fin 2 => ((a.1.1, a.2) : CIdx m))
    hinj (winSet m mA) (winSet_mem_iff m mA) hK (win_frame_label hmA1 hmA hpar h k hk)

end GwExponent.Algebra

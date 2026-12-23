-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinBox
import GwExponent.Algebra.WinCard
import GwExponent.Algebra.ProdZeroOut
import GwExponent.Algebra.ChirpFrame

/-!
# FACTORS Lemma 1.1 (c): frame estimate for an interval window at any position (package `WinFrame`)

Difficulty: medium (follows the plan of `win_frame`, ProdWinFrame).

Statement. For `m ≥ 1`, a window of `nA ≥ 1` consecutive samples `[a, a + nA)` (`a + nA ≤ m³`, any position),
`ρ = nA/m³`, and every `k ≥ 8`:
  `FrameBound (zeroOut (intSet m a nA) (chirpMean m h)) k (C_W (ρ h²)^k / (ρ⁶ m⁶))`,  `C_W = 729 · Cbox8`,
written as `729 Cbox8 · (nA h²/m³)^k / (nA⁶/m¹²)` (window energy `h_A² = ρ h²`, `N_A = ρ⁶ n²` resolvable cells).
This is exactly the hypothesis `hfr` of `prod_window_size_gen` (ProdMain) for the block `intSet m a nA` with
`C0 = 729 Cbox8`, `H = nA h²/m³`, `Dn = nA⁶/m¹²` (`Dn > 0`). It contains `win_frame` (centred windows) with a
better constant (`729` instead of `729 · 64`), and at `a = 0`, `nA = m³` it is the full frame
`chirp_frame_uncond` (`729 Cbox8 h^{2k}/m⁶`).
Source: FACTORS.md Lemma 1.1 (c) ("run the proof of LOWER Lemma 1.4 unchanged"): literally `frame_of_boxCount`
(FrameJ) on the letter type `IntL m a nA × Fin 2` with the box count `int_boxCount`.

Proof plan.
1. `hM : ∀ d, 1 ≤ chirpM m d` (`Nat.one_le_pow`). `frame_of_boxCount (chirpM m) hM
   (fun l : IntL m a nA => chirpVec m l.1) (h / √(m³)) (int_boxCount m hm hnA hwin) k hk`: constant
   `729 · Cbox8 m¹² nA² · (card IntL)^{k-8} · (h/√(m³))^{2k}`; `card_intL m a nA hwin`.
2. Relabel as in `chirp_frame` (ChirpFrame): `obtain ⟨e, he⟩ := chirp_label_equiv m`; `frameBound_equiv e` gives the
   bound for `θ ↦ phaseMean β (fun l => chirpVec m l.1) (e θ)`, and
   `phaseMean β (fun l => chirpVec m l.1) (e θ) l = chirpMean m h θ (intEmb m a nA l)` (unfold `phaseMean`,
   `intEmb`; `he h θ (l.1.1, l.2)` read backwards); `funext` to rewrite the mean family.
3. `frameBound_zeroOut_of_emb (chirpMean m h) (intEmb m a nA) (intEmb_injective m a nA) (intSet m a nA)
   (mem_intSet_iff_emb m a nA) hK hfr`, `hK : 0 ≤ K` by `positivity`.
4. Constant: `729 Cbox8 m¹² nA² nA^{k-8} (h²/m³)^k = 729 Cbox8 (nA h²/m³)^k / (nA⁶/m¹²)`
   (`obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk`, `Nat.add_sub_cancel_left`, `pow_add`, `div_pow`, `mul_pow`,
   `Real.sq_sqrt` (`(h/√x)^{2k} = (h²/x)^k` via `pow_mul`, `div_pow`), `field_simp`, `ring`);
   `FrameBound` is monotone in the constant only through this equality, so rewrite with `convert … using 1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The constant of the interval window frame bound: the box-count constant of `int_boxCount` times
`(card IntL)^{k-8} (h/√(m³))^{2k}`, rewritten as `729 Cbox8 (nA h²/m³)^k / (nA⁶/m¹²)`. -/
private theorem int_const_eq {m a nA : ℕ} (hm : 1 ≤ m) (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3) (h : ℝ)
    (k : ℕ) (hk : 8 ≤ k) :
    729 * ((Cbox8 : ℝ) * (m : ℝ) ^ 12 * (nA : ℝ) ^ 2) * ((Fintype.card (IntL m a nA) : ℕ) : ℝ) ^ (k - 8)
      * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k)
    = 729 * (Cbox8 : ℝ) * ((nA : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ^ k / ((nA : ℝ) ^ 6 / (m : ℝ) ^ 12) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (nA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [card_intL m a nA hwin]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hx]
  rw [show h ^ (2 * (8 + k')) = (h ^ 2) ^ (8 + k') from by rw [← pow_mul, mul_comm]]
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ hm0
  have hm12 : (m : ℝ) ^ 12 ≠ 0 := pow_ne_zero _ hm0
  rw [div_pow, div_div_eq_mul_div]
  field_simp
  ring

/-- The box count of the interval letters, transported to the labels `Label m`:
the frame bound of `frame_of_boxCount` for the interval letters, in the chirp labelling. -/
private theorem int_frame_label {m a nA : ℕ} (hm : 1 ≤ m) (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3)
    (h : ℝ) (k : ℕ) (hk : 8 ≤ k) :
    FrameBound (fun (θ : Label m) (l : IntL m a nA × Fin 2) => chirpMean m h θ (intEmb m a nA l)) k
      (729 * ((Cbox8 : ℝ) * (m : ℝ) ^ 12 * (nA : ℝ) ^ 2) * ((Fintype.card (IntL m a nA) : ℕ) : ℝ) ^ (k - 8)
        * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k)) := by
  have hbox := int_boxCount m hm hnA hwin
  have hF := frame_of_boxCount (chirpM m) (fun d => Nat.one_le_pow _ _ hm)
    (fun l : IntL m a nA => chirpVec m l.1) (h / Real.sqrt ((m : ℝ) ^ 3)) hbox k hk
  obtain ⟨e, he⟩ := chirp_label_equiv m
  have hF' := frameBound_equiv e _ hF
  have hfun : (fun (θ : Label m) (l : IntL m a nA × Fin 2) => chirpMean m h θ (intEmb m a nA l))
      = (fun θ => phaseMean (h / Real.sqrt ((m : ℝ) ^ 3)) (fun l : IntL m a nA => chirpVec m l.1) (e θ)) :=
    funext fun θ => funext fun l => he h θ (intEmb m a nA l)
  rw [hfun]
  exact hF'

theorem window_frame_interval {m : ℕ} (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3) (h : ℝ)
    (k : ℕ) (hk : 8 ≤ k) :
    FrameBound (zeroOut (intSet m a nA) (chirpMean m h)) k
      (729 * (Cbox8 : ℝ) * ((nA : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ^ k / ((nA : ℝ) ^ 6 / (m : ℝ) ^ 12)) := by
  have hK : (0 : ℝ) ≤ 729 * ((Cbox8 : ℝ) * (m : ℝ) ^ 12 * (nA : ℝ) ^ 2)
      * ((Fintype.card (IntL m a nA) : ℕ) : ℝ) ^ (k - 8) * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * k) := by
    rw [pow_mul]
    positivity
  rw [← int_const_eq hm hnA hwin h k hk]
  exact frameBound_zeroOut_of_emb (chirpMean m h) (intEmb m a nA) (intEmb_injective m a nA) (intSet m a nA)
    (mem_intSet_iff_emb m a nA) hK (int_frame_label hm hnA hwin h k hk)

end GwExponent.Algebra

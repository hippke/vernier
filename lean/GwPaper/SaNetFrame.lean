-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaReindex
import GwPaper.SaRot
import GwPaper.SaSignal

/-!
# SaNetFrame: hM1 for every network-sample design

Statements:
* `sa_net_pos`: in an `IsNetDesign` design, read `4 b + a` (for `4 b + a < N`) is the coordinate
  `(j_b, a)` with `j_b = (pos (4 b) z).1`, the instant of the block's first read.
* `sa_netDesign_frame` (= SaMain `netDesign_frame`, the Q11 hypothesis `hM1` at checkpoint `mb`):
  `∑_{k < 4 mb} Wck(pos k z)_i Wck(pos k z)_{i'} = δ_{ii'}`.
Source: the design notes of part Sg sect. 3 item 1 (why M1 needs whole network samples); `SgDefs.IsNetDesign`.

## Proof plan
* `sa_net_pos`: `Prod.ext`.
  - first components: `(hnet z ⟨4b+a, h⟩).2 ⟨4b, _⟩ (by simp; omega)`; the side condition is
    `4 b = 4 ((4 b + a) / 4)` (`omega`, using `a < 4`).
  - second components: `Fin.ext`; `(hnet z ⟨4b+a, h⟩).1` gives `.val = (4 b + a) % 4 = a` (`omega`).
* `sa_netDesign_frame`:
  1. `rw [sa_sum_blocks hN]`.
  2. For each `b`, rewrite each read with `sa_net_pos` (`Finset.sum_congr rfl`), then
     `sa_Wck_eq mb hmb` on both factors: summand `= R_{a i} R_{a i'} / (√mb)²` with `R = rotMat (phase θ j_b)`;
     `Real.sq_sqrt (Nat.cast_nonneg mb)` (write `x/√mb * (y/√mb) = x*y/mb` with `div_mul_div_comm`,
     `Real.mul_self_sqrt`).
  3. `← Finset.sum_div`, `sa_rotMat_orth`: block sum `= δ / mb`.
  4. `Finset.sum_const`, `card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`: `mb * (δ / mb) = δ`
     (`split_ifs`; `field_simp` with `(mb : ℝ) ≠ 0`).
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_net_pos {N : ℕ} (dd : GwQ7.Design Coord N) (hnet : IsNetDesign dd) (z : Fin N → ℝ)
    (b : ℕ) (a : Fin 4) (h : 4 * b + (a : ℕ) < N) :
    dd.pos ⟨4 * b + (a : ℕ), h⟩ z = ((dd.pos ⟨4 * b, by omega⟩ z).1, a) := by
  have ha := a.2
  apply Prod.ext
  · exact (hnet z ⟨4 * b + (a : ℕ), h⟩).2 ⟨4 * b, by omega⟩ (by simp; omega)
  · apply Fin.ext
    have := (hnet z ⟨4 * b + (a : ℕ), h⟩).1
    simp only at this ⊢
    omega

theorem sa_netDesign_frame {N : ℕ} (dd : GwQ7.Design Coord N) (hnet : IsNetDesign dd)
    (mb : ℕ) (hmb : 0 < mb) (hN : 4 * mb ≤ N) {S : ℕ} (θ : Tmpl S) (z : Fin N → ℝ) (i i' : Fin 4) :
    ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < 4 * mb),
      Wck mb θ (dd.pos k z) i * Wck mb θ (dd.pos k z) i' = if i = i' then 1 else 0 := by
  rw [sa_sum_blocks hN]
  have hmbR : (mb : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmb.ne'
  have hblk : ∀ b : Fin mb, ∑ a : Fin 4,
      Wck mb θ (dd.pos ⟨4 * (b : ℕ) + (a : ℕ), by have := b.2; have := a.2; omega⟩ z) i *
      Wck mb θ (dd.pos ⟨4 * (b : ℕ) + (a : ℕ), by have := b.2; have := a.2; omega⟩ z) i' =
      (if i = i' then 1 else 0) / (mb : ℝ) := by
    intro b
    have hb4 : 4 * (b : ℕ) < N := by have := b.2; omega
    have h1 : ∀ a : Fin 4, ∀ h : 4 * (b : ℕ) + (a : ℕ) < N,
        Wck mb θ (dd.pos ⟨4 * (b : ℕ) + (a : ℕ), h⟩ z) i *
          Wck mb θ (dd.pos ⟨4 * (b : ℕ) + (a : ℕ), h⟩ z) i' =
        rotMat (phase θ (dd.pos ⟨4 * (b : ℕ), hb4⟩ z).1) a i *
          rotMat (phase θ (dd.pos ⟨4 * (b : ℕ), hb4⟩ z).1) a i' / (mb : ℝ) := by
      intro a h
      rw [sa_net_pos dd hnet z (b : ℕ) a h, sa_Wck_eq mb hmb, sa_Wck_eq mb hmb]
      simp only
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg mb)]
    rw [Finset.sum_congr rfl (fun a _ => h1 a _), ← Finset.sum_div, sa_rotMat_orth]
  rw [Finset.sum_congr rfl (fun b _ => hblk b), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

end GwPaper.Sg

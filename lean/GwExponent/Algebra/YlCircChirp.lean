-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlCircRect
import GwExponent.Algebra.YlCircCut
import GwExponent.Algebra.YlCubeBlk
import GwExponent.Algebra.YlImage
import GwExponent.Algebra.NuSketchChirpCore

/-!
# Fixed circuit layouts on the Boolean chirp: wire length `≥ c n^{1+1/d}/h^{6+4/d}` (package `YlCircChirp`)

Source: LOCALITY.md sect. 1: "in fixed dimension `d`, bounded initial input density, and a fixed data-independent
wire layout, total Manhattan wire length is `Ω(n^{1+1/d}/h^{6+4/d})`."

Statements (`n = m³`).
* `yl_circ_chirp` (side form): `0 < Δ ≤ 1`, `h ≥ 1`, `h²/n ≤ Δ²/128`, a side `s ≥ 1` with `D s^d h⁴ ≤ Δ² n/1600`,
  gap `≥ Δ`: `s (rereadC Δ · n/h⁶ - 1) ≤ wireLen`.
* `yl_circ_chirp_rpow` (closed form): `d ≥ 1`, `D ≥ 1`, `1600 D h⁴ ≤ Δ² n`, `2 h⁶ ≤ rereadC Δ · n`, gap `≥ Δ`:
  `(rereadC Δ/4) (Δ² n/(1600 D h⁴))^{1/d} (n/h⁶) ≤ wireLen`, i.e.
  `wireLen ≥ (rereadC Δ/4)(Δ²/(1600 D))^{1/d} n^{1+1/d}/h^{6+4/d}`.

Proof plan.
* `yl_circ_chirp`: `yl_good_offset_circ` gives `o` with `|cutW| s ≤ wireLen`; `nus_chirp_rect Δ` with
  `blk = ylImg (fun j => ylCube s o (C.ipos j))`, `ℓ = D s^d` (`yl_img_card_le`, `yl_cube_blk`), `H = cutTrans s o`
  (`yl_rect_image`, `yl_circ_rect`), `g t = if t.2 then 1 else 0` (`yl_circ_acc`): `rereadC Δ n/h⁶ ≤ log₂|T| =
  |cutW| + 1` (`yl_circ_card`, `Real.logb_pow`, `Real.logb_self_eq_one`). Multiply by `s ≥ 0`.
* `yl_circ_chirp_rpow`: `X = Δ² n/(1600 D h⁴) ≥ 1`, `s = ⌊X^{1/d}⌋₊`: `X^{1/d} ≥ 1` (`Real.one_le_rpow`), so `s ≥ 1`
  and `s ≥ X^{1/d}/2` (`Nat.lt_floor_add_one`); `s^d ≤ (X^{1/d})^d = X` (`Nat.floor_le`, `pow_le_pow_left₀`,
  `← Real.rpow_natCast`, `← Real.rpow_mul`, `1/d · d = 1`), hence `D s^d h⁴ ≤ Δ² n/1600`; `hβ` from
  `h² ≤ h⁴ ≤ D h⁴ ≤ Δ² n/1600`. Then `yl_circ_chirp`: with `R = rereadC Δ n/h⁶ ≥ 2`, `R - 1 ≥ R/2`, so
  `wireLen ≥ s R/2 ≥ X^{1/d} R/4`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem yl_circ_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {d : ℕ} (C : YlLayout (CIdx m) d) (D : ℕ)
    (hD : C.DensityLe D) (s : ℕ) (hs : 1 ≤ s)
    (hDs : ((D * s ^ d : ℕ) : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3)
    (hgap : Δ ≤ mixExpect (chirpMean m h) C.acc - expect nullLaw C.acc) :
    (s : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 - 1) ≤ C.wireLen := by
  classical
  obtain ⟨o, ho⟩ := yl_good_offset_circ C s hs
  have hrect := yl_rect_image (fun j => ylCube s o (C.ipos j)) (C.cutTrans s o) (yl_circ_rect C s o)
  have hacc : (fun x => (fun t : (C.cutW s o → Bool) × Bool => if t.2 then (1 : ℝ) else 0)
      (C.cutTrans s o x)) = C.acc := by
    funext x
    exact (yl_circ_acc C s o x).symm
  have hgap' : Δ ≤ mixExpect (chirpMean m h) (fun x => (fun t : (C.cutW s o → Bool) × Bool =>
      if t.2 then (1 : ℝ) else 0) (C.cutTrans s o x)) -
      expect nullLaw (fun x => (fun t : (C.cutW s o → Bool) × Bool => if t.2 then (1 : ℝ) else 0)
        (C.cutTrans s o x)) := by
    rw [hacc]; exact hgap
  have hblk : ∀ b, (univ.filter (fun j => ylImg (fun j => ylCube s o (C.ipos j)) j = b)).card ≤ D * s ^ d :=
    fun b => yl_img_card_le _ _ (fun c => yl_cube_blk C D hD s hs o c) b
  have key := nus_chirp_rect hΔ hΔ1 m hm h hh hβ
    (ylImg (fun j => ylCube s o (C.ipos j))) (D * s ^ d) hblk
    hDs (C.cutTrans s o) hrect (fun t => if t.2 then (1 : ℝ) else 0) (fun t => by
      by_cases ht : t.2 <;> simp [ht]) hgap'
  have hcard := yl_circ_card C s o
  have hlogb : Real.logb 2 (Fintype.card ((C.cutW s o → Bool) × Bool) : ℝ) =
      ((C.cutW s o).card : ℝ) + 1 := by
    rw [hcard]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp
  rw [hlogb] at key
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 : (s : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 - 1) ≤ (s : ℝ) * ((C.cutW s o).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have h3 : (((C.cutW s o).card * s : ℕ) : ℝ) ≤ (C.wireLen : ℝ) := by exact_mod_cast ho
  push_cast at h3
  linarith

theorem yl_circ_chirp_rpow {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    {d : ℕ} (hd : 1 ≤ d) (C : YlLayout (CIdx m) d) (D : ℕ) (hD1 : 1 ≤ D) (hD : C.DensityLe D)
    (hX : 1600 * (D : ℝ) * h ^ 4 ≤ Δ ^ 2 * (m : ℝ) ^ 3) (hh6 : 2 * h ^ 6 ≤ rereadC Δ * (m : ℝ) ^ 3)
    (hgap : Δ ≤ mixExpect (chirpMean m h) C.acc - expect nullLaw C.acc) :
    rereadC Δ / 4 * (Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d) *
        ((m : ℝ) ^ 3 / h ^ 6) ≤ C.wireLen := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hh0 : (0 : ℝ) < h := by linarith
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hden : (0 : ℝ) < 1600 * (D : ℝ) * h ^ 4 := by positivity
  set X : ℝ := Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * (D : ℝ) * h ^ 4) with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef, le_div_iff₀ hden]; linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (d : ℝ) ≠ 0 := hd0.ne'
  have hY : 1 ≤ X ^ ((1 : ℝ) / d) := Real.one_le_rpow hX1 (by positivity)
  set Y : ℝ := X ^ ((1 : ℝ) / d) with hYdef
  set s : ℕ := ⌊Y⌋₊ with hsdef
  have hsY : (s : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hs1 : 1 ≤ s := Nat.le_floor (by simpa using hY)
  have hsY2 : Y / 2 ≤ s := by
    have := Nat.lt_floor_add_one Y
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  have hsd : (s : ℝ) ^ d ≤ X := by
    calc (s : ℝ) ^ d ≤ Y ^ d := pow_le_pow_left₀ (Nat.cast_nonneg s) hsY d
      _ = X := by
        rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        rw [one_div, inv_mul_cancel₀ hd', Real.rpow_one]
  have hDs : ((D * s ^ d : ℕ) : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    push_cast
    have hXe : (D : ℝ) * X * h ^ 4 = Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
      rw [hXdef]; field_simp
    rw [← hXe]
    have : (D : ℝ) * (s : ℝ) ^ d ≤ D * X := mul_le_mul_of_nonneg_left hsd (by positivity)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hh2 : h ^ 2 ≤ h ^ 4 := pow_le_pow_right₀ hh (by norm_num)
  have hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128 := by
    rw [div_le_iff₀ hn]
    have h4 : h ^ 4 ≤ (D : ℝ) * h ^ 4 := by nlinarith [pow_pos hh0 4]
    have : 0 ≤ Δ ^ 2 * (m : ℝ) ^ 3 := by positivity
    nlinarith
  have key := yl_circ_chirp hΔ hΔ1 m hm h hh hβ C D hD s hs1 hDs hgap
  have hR : 2 ≤ rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hstep : Y / 2 * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 / 2) ≤
      (s : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 - 1) := by
    apply mul_le_mul hsY2 (by linarith) (by linarith) hs0
  calc rereadC Δ / 4 * Y * ((m : ℝ) ^ 3 / h ^ 6)
      = Y / 2 * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 / 2) := by ring
    _ ≤ _ := hstep
    _ ≤ _ := key

end GwExponent.Algebra

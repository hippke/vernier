-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScFixTaylor

/-!
# Sc package `ScFixExp`: soundness of `scExp` (squaring + argument reduction)

`scExp q N n d = some (L, U)` implies `L ≤ q e^{n/d} ≤ U`.

Source: `GwPaper/NvDefs.lean` design (`sqLo`, `sqHi`, `expCore`), `ScDefs.lean`.

## Proof plan
* `sc_sqLo_le` (induction on `k`, generalizing `L` and `y`): `scSqLo q (k+1) L = scSqLo q k (L*L/q)` (`rfl`);
  from `L ≤ q e^y`: `((L*L/q : ℕ) : ℝ) ≤ L²/q ≤ (q e^y)²/q = q e^{2y}` (`Nat.cast_div_le`,
  `pow_le_pow_left`, `Real.exp_add`/`← Real.exp_nat_mul`); then IH at `2y`, `2^{k+1} y = 2^k (2y)`.
* `sc_le_sqHi`: the same with `U*U/q + 1 ≥ U²/q` (`Nat.lt_div_mul_add`-type: `(a/q + 1 : ℕ) * q ≥ a`).
* `sc_exp_sound`: unfold `scExp`; `split_ifs` gives `0 < d`, `0 < N`, `n ≤ D` with `D = d 2^k`;
  `Option.some.inj` gives `L`, `U`; apply `sc_tayLo_le_exp`/`sc_exp_le_tayHi` at `n/D`, then
  `sc_sqLo_le`/`sc_le_sqHi` with `k` squarings and `2^k · (n/(d 2^k)) = n/d` (`Nat.cast_pow`, `field_simp`).
-/

open Real

namespace GwPaper.Sg

theorem sc_sqLo_le (q k L : ℕ) (hq : 0 < q) {y : ℝ} (h : (L : ℝ) ≤ q * Real.exp y) :
    (scSqLo q k L : ℝ) ≤ q * Real.exp (2 ^ k * y) := by
  induction k generalizing L y with
  | zero => simpa [scSqLo] using h
  | succ k ih =>
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (((L * L / q : ℕ)) : ℝ) ≤ q * Real.exp (2 * y) := by
      calc (((L * L / q : ℕ)) : ℝ) ≤ ((L * L : ℕ) : ℝ) / q := Nat.cast_div_le
        _ ≤ ((q : ℝ) * Real.exp y) ^ 2 / q := by
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          have : ((L * L : ℕ) : ℝ) ≤ ((q : ℝ) * Real.exp y) ^ 2 := by
            rw [Nat.cast_mul]; nlinarith
          exact div_le_div_of_nonneg_right this hq'.le
        _ = q * Real.exp (2 * y) := by
          rw [show 2 * y = y + y by ring, Real.exp_add]
          field_simp
    have := ih (L * L / q) h1
    have e : (2 : ℝ) ^ k * (2 * y) = 2 ^ (k + 1) * y := by ring
    rw [e] at this
    exact this

theorem sc_le_sqHi (q k U : ℕ) (hq : 0 < q) {y : ℝ} (h : (q : ℝ) * Real.exp y ≤ U) :
    (q : ℝ) * Real.exp (2 ^ k * y) ≤ scSqHi q k U := by
  induction k generalizing U y with
  | zero => simpa [scSqHi] using h
  | succ k ih =>
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (q : ℝ) * Real.exp (2 * y) ≤ ((U * U / q + 1 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod (U * U) q
      have hlt := Nat.mod_lt (U * U) hq
      have hle : U * U ≤ q * (U * U / q + 1) := by nlinarith
      have hleR : ((U : ℝ)) * U ≤ q * ((U * U / q + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      have hpos : 0 ≤ (q : ℝ) * Real.exp y := by positivity
      calc (q : ℝ) * Real.exp (2 * y) = ((q : ℝ) * Real.exp y) ^ 2 / q := by
            rw [show 2 * y = y + y by ring, Real.exp_add]
            field_simp
        _ ≤ ((U : ℝ)) ^ 2 / q := by gcongr
        _ ≤ _ := by
          rw [div_le_iff₀ hq']
          nlinarith
    have := ih (U * U / q + 1) h1
    have e : (2 : ℝ) ^ k * (2 * y) = 2 ^ (k + 1) * y := by ring
    rw [e] at this
    exact this

theorem sc_exp_sound {q N n d L U : ℕ} (hq : 0 < q) (h : scExp q N n d = some (L, U)) :
    (L : ℝ) ≤ q * Real.exp ((n : ℝ) / d) ∧ (q : ℝ) * Real.exp ((n : ℝ) / d) ≤ U := by
  unfold scExp at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨hd, hN, hnD⟩ := hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  set k := Nat.log2 (n / d) + 1 with hk
  have hpow : (Nat.pow 2 k : ℕ) = 2 ^ k := rfl
  have hD : 0 < d * 2 ^ k := by positivity
  have hDR : (0 : ℝ) < ((d * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hD
  have hnD' : n ≤ d * 2 ^ k := by simpa [hpow] using hnD
  have hy : (2 : ℝ) ^ k * ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) = (n : ℝ) / d := by
    push_cast
    field_simp
  simp only [hpow]
  constructor
  · have := sc_sqLo_le q k _ hq (sc_tayLo_le_exp q n (d * 2 ^ k) N hD)
    rwa [hy] at this
  · have := sc_le_sqHi q k _ hq (sc_exp_le_tayHi q n (d * 2 ^ k) N hD hN hnD')
    rwa [hy] at this

end GwPaper.Sg

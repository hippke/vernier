-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScFixSer`: soundness of `scSer`, `scPowFacHi`, `scTailOk`

* `scSer q zn zd a K ≤ q scSerPart a K (zn/zd)` (terms `z^k/(k!(k+a)!)` rounded down; ratio of
  consecutive terms `z/((k+1)(k+1+a))`; start `⌊q/a!⌋`);
* `q x^m/m! ≤ scPowFacHi q xn xd m` (`x = xn/xd`, terms rounded up);
* `scTailOk an ad xn xd K = true → scEnRatio K (an/ad) (xn/xd) ≤ 1/2`.

Source: `ScDefs.lean`.

## Proof plan
* `scSerLoop zn zd a (K+1) k u acc = scSerLoop zn zd a K (k+1) (u*zn/(zd*((k+1)*(k+1+a)))) (acc+u)` (`rfl`);
  invariant (induction on `K`, generalizing `k u acc`): `u ≤ q z^k/(k!(k+a)!)`, `acc ≤ q Σ_{j<k}` ⇒
  result `≤ q Σ_{j<k+K}`. Step: `Nat.cast_div_le`, `pow_succ`, `Nat.factorial_succ` (twice:
  `(k+1)! = (k+1) k!`, `(k+1+a)! = (k+1+a)(k+a)!`), `field_simp`. Start: `Nat.cast_div_le` for `q/a!`.
* `scPowFacLoop xn xd (m+1) i u = scPowFacLoop xn xd m (i+1) (u*xn/(xd*(i+1)) + 1)` (`rfl`); invariant
  `u ≥ q x^i/i!` (`Nat.lt_div_mul_add`-type: `((a/b + 1 : ℕ) : ℝ) ≥ a/b`).
* `sc_tailOk_sound`: `Nat.ble_eq` gives the integer inequality; cast to `ℝ` (`exact_mod_cast`) and
  `div_le_iff` (unfold `scEnRatio`).
-/

open Real Finset

namespace GwPaper.Sg

/-- Invariant of `scSerLoop`: `u ≤ q z^k/(k!(k+a)!)` gives the next term bound. -/
private lemma sc_fs_step (zn zd a k q u : ℕ) (hzd : 0 < zd)
    (hu : (u : ℝ) ≤ (q : ℝ) * ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)))) :
    ((u * zn / (zd * ((k + 1) * (k + 1 + a))) : ℕ) : ℝ) ≤
      (q : ℝ) * ((((zn : ℝ) / zd) ^ (k + 1)) / (((k + 1).factorial : ℝ) * ((k + 1 + a).factorial : ℝ))) := by
  have hzdR : (0 : ℝ) < zd := by exact_mod_cast hzd
  have hD : (0 : ℝ) < (zd : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a)) := by positivity
  have n1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have n2 : ((k + a).factorial : ℝ) ≠ 0 := by positivity
  have n3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have n4 : ((k : ℝ) + 1 + a) ≠ 0 := by positivity
  have f1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((k + 1 + a).factorial : ℝ) = ((k : ℝ) + 1 + a) * ((k + a).factorial : ℝ) := by
    rw [show k + 1 + a = (k + a) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hT : ((((zn : ℝ) / zd) ^ (k + 1)) / (((k + 1).factorial : ℝ) * ((k + 1 + a).factorial : ℝ))) =
      ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) * ((zn : ℝ) / zd) /
        (((k : ℝ) + 1) * ((k : ℝ) + 1 + a)) := by
    rw [f1, f2]
    generalize (zn : ℝ) / zd = z
    field_simp
    ring
  have h1 : ((u * zn / (zd * ((k + 1) * (k + 1 + a))) : ℕ) : ℝ) ≤
      ((u : ℝ) * zn) / ((zd : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) := by
    have h := (Nat.cast_div_le (α := ℝ) (m := u * zn) (n := zd * ((k + 1) * (k + 1 + a))))
    push_cast at h
    exact h
  have h2 : (u : ℝ) * zn ≤ (q : ℝ) * ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) * zn :=
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg zn)
  have h3 : ((u : ℝ) * zn) / ((zd : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) ≤
      ((q : ℝ) * ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) * zn) /
        ((zd : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) :=
    div_le_div_of_nonneg_right h2 hD.le
  rw [hT]
  have h4 : ((q : ℝ) * ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) * zn) /
        ((zd : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) =
      (q : ℝ) * (((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) * ((zn : ℝ) / zd) /
        (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) := by
    field_simp
  exact h1.trans (h3.trans h4.le)

/-- Loop invariant of `scSerLoop`. -/
private lemma sc_fs_loop (q zn zd a : ℕ) (hzd : 0 < zd) (K : ℕ) :
    ∀ k u acc : ℕ,
      (u : ℝ) ≤ (q : ℝ) * ((((zn : ℝ) / zd) ^ k) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) →
      (acc : ℝ) ≤ (q : ℝ) * (∑ j ∈ range k, ((((zn : ℝ) / zd) ^ j) / ((j.factorial : ℝ) * ((j + a).factorial : ℝ)))) →
      (scSerLoop zn zd a K k u acc : ℝ) ≤
        (q : ℝ) * (∑ j ∈ range (k + K), ((((zn : ℝ) / zd) ^ j) / ((j.factorial : ℝ) * ((j + a).factorial : ℝ)))) := by
  induction K with
  | zero =>
    intro k u acc hu hacc
    have e : scSerLoop zn zd a 0 k u acc = acc := rfl
    rw [e, add_zero]
    exact hacc
  | succ K ih =>
    intro k u acc hu hacc
    have hrec : scSerLoop zn zd a (K + 1) k u acc =
        scSerLoop zn zd a K (k + 1) (u * zn / (zd * ((k + 1) * (k + 1 + a)))) (acc + u) := rfl
    rw [hrec]
    have hacc' : ((acc + u : ℕ) : ℝ) ≤
        (q : ℝ) * (∑ j ∈ range (k + 1), ((((zn : ℝ) / zd) ^ j) / ((j.factorial : ℝ) * ((j + a).factorial : ℝ)))) := by
      push_cast
      rw [Finset.sum_range_succ, mul_add]
      linarith [hacc, hu]
    have h' := ih (k + 1) (u * zn / (zd * ((k + 1) * (k + 1 + a)))) (acc + u)
      (sc_fs_step zn zd a k q u hzd hu) hacc'
    rw [show k + 1 + K = k + (K + 1) by omega] at h'
    exact h'

theorem sc_ser_le (q zn zd a K : ℕ) (hzd : 0 < zd) :
    (scSer q zn zd a K : ℝ) ≤ q * scSerPart a K ((zn : ℝ) / zd) := by
  have hstart : ((q / Nat.factorial a : ℕ) : ℝ) ≤
      (q : ℝ) * ((((zn : ℝ) / zd) ^ 0) / ((Nat.factorial 0 : ℝ) * ((0 + a).factorial : ℝ))) := by
    have h1 : ((q / Nat.factorial a : ℕ) : ℝ) ≤ (q : ℝ) / (a.factorial : ℝ) := Nat.cast_div_le
    simp only [pow_zero, Nat.factorial_zero, zero_add, Nat.cast_one, one_mul]
    rw [mul_one_div]
    exact h1
  have h0 := sc_fs_loop q zn zd a hzd K 0 (q / Nat.factorial a) 0 hstart (by simp)
  unfold scSer scSerPart
  rw [zero_add] at h0
  exact h0

/-- Loop invariant of `scPowFacLoop`: `u ≥ q x^i/i!` gives `u ≥ q x^(i+m)/(i+m)!` at the end. -/
private lemma sc_pf_loop (q xn xd : ℕ) (hxd : 0 < xd) (m : ℕ) :
    ∀ i u : ℕ, (q : ℝ) * (((xn : ℝ) / xd) ^ i / (i.factorial : ℝ)) ≤ (u : ℝ) →
      (q : ℝ) * (((xn : ℝ) / xd) ^ (i + m) / ((i + m).factorial : ℝ)) ≤ (scPowFacLoop xn xd m i u : ℝ) := by
  induction m with
  | zero =>
    intro i u hu
    have e : scPowFacLoop xn xd 0 i u = u := rfl
    rw [e, add_zero]
    exact hu
  | succ m ih =>
    intro i u hu
    have hrec : scPowFacLoop xn xd (m + 1) i u =
        scPowFacLoop xn xd m (i + 1) (u * xn / (xd * (i + 1)) + 1) := rfl
    rw [hrec, show i + (m + 1) = i + 1 + m by omega]
    refine ih (i + 1) _ ?_
    have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hx : (0 : ℝ) ≤ (xn : ℝ) / xd := by positivity
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hf : ((i + 1).factorial : ℝ) = ((i : ℝ) + 1) * (i.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : ((xn : ℝ) / xd) ^ (i + 1) / ((i + 1).factorial : ℝ) =
        (((xn : ℝ) / xd) ^ i / (i.factorial : ℝ)) * ((xn : ℝ) / xd) / ((i : ℝ) + 1) := by
      rw [hf, pow_succ]
      have n1 : (i.factorial : ℝ) ≠ 0 := by positivity
      have n2 : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hnat : u * xn < (u * xn / (xd * (i + 1)) + 1) * (xd * (i + 1)) := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add (Nat.mul_pos hxd (Nat.succ_pos i))
    have hnatR : (u : ℝ) * xn < (((u * xn / (xd * (i + 1)) : ℕ) : ℝ) + 1) * (xd * ((i : ℝ) + 1)) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hnat
      push_cast at h
      linarith [h]
    have h5 : (u : ℝ) * ((xn : ℝ) / xd) ≤ (((u * xn / (xd * (i + 1)) : ℕ) : ℝ) + 1) * ((i : ℝ) + 1) := by
      have e : (u : ℝ) * ((xn : ℝ) / xd) = ((u : ℝ) * xn) / xd := by ring
      rw [e, div_le_iff₀ hxdR]
      nlinarith [hnatR]
    rw [hpow]
    push_cast
    calc (q : ℝ) * ((((xn : ℝ) / xd) ^ i / (i.factorial : ℝ)) * ((xn : ℝ) / xd) / ((i : ℝ) + 1))
        = ((q : ℝ) * (((xn : ℝ) / xd) ^ i / (i.factorial : ℝ))) * ((xn : ℝ) / xd) / ((i : ℝ) + 1) := by ring
      _ ≤ (u : ℝ) * ((xn : ℝ) / xd) / ((i : ℝ) + 1) := by gcongr
      _ ≤ (((u * xn / (xd * (i + 1)) : ℕ) : ℝ) + 1) := by
        rw [div_le_iff₀ hi]
        exact h5

theorem sc_le_powFacHi (q xn xd m : ℕ) (hxd : 0 < xd) :
    (q : ℝ) * (((xn : ℝ) / xd) ^ m / (m.factorial : ℝ)) ≤ scPowFacHi q xn xd m := by
  unfold scPowFacHi
  have h := sc_pf_loop q xn xd hxd m 0 q (by simp)
  rw [zero_add] at h
  exact h

theorem sc_tailOk_sound {an ad xn xd K : ℕ} (had : 0 < ad) (hxd : 0 < xd)
    (h : scTailOk an ad xn xd K = true) : scEnRatio K ((an : ℝ) / ad) ((xn : ℝ) / xd) ≤ 1 / 2 := by
  have h' : 2 * ((2 * K + 6) * (2 * K + 5) * an * xn) ≤ (K + 3) * (K + 1) * (K + 5) * (K + 4) * (ad * xd) := by
    unfold scTailOk at h
    simpa using h
  have h3 : (2 : ℝ) * ((2 * K + 6) * (2 * K + 5) * an * xn) ≤
      (K + 3) * (K + 1) * (K + 5) * (K + 4) * (ad * xd) := by
    exact_mod_cast h'
  have hadR : (0 : ℝ) < ad := by exact_mod_cast had
  have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hden : (0 : ℝ) < (K + 3) * (K + 1) * (K + 5) * (K + 4) := by positivity
  unfold scEnRatio
  rw [div_le_iff₀ hden]
  have e : (2 * (K : ℝ) + 6) * (2 * K + 5) * ((an : ℝ) / ad) * ((xn : ℝ) / xd) =
      (2 * K + 6) * (2 * K + 5) * an * xn / (ad * xd) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [h3]

end GwPaper.Sg

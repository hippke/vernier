-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvExpCore

/-!
# Nv: `exp` of a signed fixed-point number and of an interval

* `expPt_sound`: `expPt p m = some I` implies `I` encloses `exp(m/2^p)`.
* `mem_ivExp`: `ivExp p a = some b` and `x ∈ a` imply `exp x ∈ b`.

Proof plan.
* `expPt_sound`: unfold `expPt`; `split at h` on `expCore (p+gB) (m.natAbs * sc gB)`; in the `some (L,U)` case
  get `hc := expCore_sound` for `x = m.natAbs * g`, `g = sc gB`, `q = sc (p+gB)`. Key identity:
  `(m.natAbs * g : ℕ)/q = |m|/2^p` (`sc_eq`, `pow_add`, `Nat.cast_natAbs`, `field_simp`).
  - `0 ≤ m`: `|m| = m` (`abs_of_nonneg`). Lower `(L/g : ℕ)/2^p ≤ L/(g 2^p) = L/q ≤ exp` (`natDiv_le`);
    upper `exp ≤ U/q ≤ (U/g+1 : ℕ)/2^p` (`le_natDiv_succ`). Casts ℕ → ℤ → ℝ: `Int.cast_natCast`.
  - `m < 0`, `0 < L`: `exp(m/2^p) = (exp(|m|/2^p))⁻¹` (`abs_of_neg`, `Real.exp_neg`).
    From `L/q ≤ E ≤ U/q` (`E = exp(|m|/2^p) > 0`, so also `U > 0`): `q/U ≤ E⁻¹ ≤ q/L`
    (`inv_anti₀`); then `(S*q/U : ℕ)/S ≤ q/U` and `q/L ≤ (S*q/L + 1 : ℕ)/S` with `S = sc p`
    (`natDiv_le`, `le_natDiv_succ`, `field_simp`).
  - the remaining branches give `none = some I`: contradiction.
* `mem_ivExp`: unfold `ivExp`; `split at h`; `expPt_sound` at both endpoints; `Real.exp_le_exp.2` with
  `a.1/2^p ≤ x ≤ a.2/2^p`.
-/

open Real

namespace GwPaper.Nv

private lemma nvexpiv_cancel (a b c : ℝ) (hc : c ≠ 0) : a * c / b / c = a / b := by
  rw [div_div]
  exact mul_div_mul_right a b hc

private lemma nvexpiv_scadd (w : ℕ) : sc (w + gB) = sc w * sc gB := by
  unfold sc
  exact Nat.pow_add 2 w gB

private lemma nvexpiv_hw (p : ℕ) : ((sc (p + gB) : ℕ) : ℝ) = ((sc gB : ℕ) : ℝ) * 2 ^ p :=
  ((congrArg (fun n : ℕ => (n : ℝ)) (nvexpiv_scadd p)).trans (Nat.cast_mul (sc p) (sc gB))).trans
    ((congrArg (fun x : ℝ => x * ((sc gB : ℕ) : ℝ)) (sc_eq p)).trans (mul_comm _ _))

private lemma nvexpiv_xq (p k G Q : ℕ) (r : ℝ) (hG : (0 : ℝ) < G)
    (hQ : (Q : ℝ) = (G : ℝ) * 2 ^ p) (hk : (k : ℝ) = r) :
    ((k * G : ℕ) : ℝ) / (Q : ℝ) = r / 2 ^ p := by
  rw [Nat.cast_mul, hQ, ← hk, mul_comm (k : ℝ), mul_div_mul_left _ _ hG.ne']

private lemma nvexpiv_hk_nonneg {m : ℤ} (hm : 0 ≤ m) : ((m.natAbs : ℕ) : ℝ) = (m : ℝ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm]

private lemma nvexpiv_hk_neg {m : ℤ} (hm : ¬ 0 ≤ m) : ((m.natAbs : ℕ) : ℝ) = -(m : ℝ) := by
  have h1 : ((m.natAbs : ℕ) : ℤ) = -m := by
    rw [Int.natCast_natAbs, abs_of_neg (not_le.mp hm)]
  rw [← Int.cast_natCast, h1, Int.cast_neg]

/-- Core of the case `0 ≤ m`, all scale factors are opaque variables. -/
private lemma nvexpiv_core_nonneg {p : ℕ} {m : ℤ} {L U x Q G : ℕ} (hGn : 0 < G)
    (hQ : (Q : ℝ) = (G : ℝ) * 2 ^ p) (hxq : (x : ℝ) / Q = (m : ℝ) / 2 ^ p) (hm : 0 ≤ m)
    (hE : (L : ℝ) / Q ≤ Real.exp ((x : ℝ) / Q) ∧ Real.exp ((x : ℝ) / Q) ≤ (U : ℝ) / Q) :
    Mem p (((L / G : ℕ) : ℤ), ((U / G + 1 : ℕ) : ℤ)) (Real.exp ((m : ℝ) / 2 ^ p)) := by
  have hS : (0 : ℝ) < 2 ^ p := pow_pos zero_lt_two p
  rw [hxq] at hE
  unfold Mem
  rw [Int.cast_natCast, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · calc ((L / G : ℕ) : ℝ) / 2 ^ p ≤ ((L : ℝ) / (G : ℝ)) / 2 ^ p :=
          div_le_div_of_nonneg_right (natDiv_le L G) hS.le
      _ = (L : ℝ) / (Q : ℝ) := by rw [hQ, div_div]
      _ ≤ Real.exp ((m : ℝ) / 2 ^ p) := hE.1
  · calc Real.exp ((m : ℝ) / 2 ^ p) ≤ (U : ℝ) / (Q : ℝ) := hE.2
      _ = ((U : ℝ) / (G : ℝ)) / 2 ^ p := by rw [hQ, div_div]
      _ ≤ ((U / G + 1 : ℕ) : ℝ) / 2 ^ p :=
          div_le_div_of_nonneg_right (le_natDiv_succ U hGn) hS.le

/-- Core of the case `m < 0`, `0 < L`, all scale factors are opaque variables. -/
private lemma nvexpiv_core_neg {p : ℕ} {m : ℤ} {L U x Q S : ℕ} (hLn : 0 < L)
    (hS : (S : ℝ) = 2 ^ p) (hQpos : (0 : ℝ) < Q) (hxq : (x : ℝ) / Q = -(m : ℝ) / 2 ^ p)
    (hE : (L : ℝ) / Q ≤ Real.exp ((x : ℝ) / Q) ∧ Real.exp ((x : ℝ) / Q) ≤ (U : ℝ) / Q) :
    Mem p (((S * Q / U : ℕ) : ℤ), ((S * Q / L + 1 : ℕ) : ℤ)) (Real.exp ((m : ℝ) / 2 ^ p)) := by
  have hS0 : (0 : ℝ) < 2 ^ p := pow_pos zero_lt_two p
  rw [hxq] at hE
  have hEpos : 0 < Real.exp (-(m : ℝ) / 2 ^ p) := Real.exp_pos _
  have hLq : 0 < (L : ℝ) / (Q : ℝ) := div_pos (Nat.cast_pos.mpr hLn) hQpos
  have hmexp : Real.exp ((m : ℝ) / 2 ^ p) = (Real.exp (-(m : ℝ) / 2 ^ p))⁻¹ := by
    rw [← Real.exp_neg, neg_div, neg_neg]
  unfold Mem
  rw [Int.cast_natCast, Int.cast_natCast, hmexp]
  refine ⟨?_, ?_⟩
  · calc ((S * Q / U : ℕ) : ℝ) / 2 ^ p
        ≤ (((S * Q : ℕ) : ℝ) / (U : ℝ)) / 2 ^ p :=
          div_le_div_of_nonneg_right (natDiv_le _ _) hS0.le
      _ = (Q : ℝ) / (U : ℝ) := by
          rw [Nat.cast_mul, hS, mul_comm, nvexpiv_cancel _ _ _ hS0.ne']
      _ = ((U : ℝ) / (Q : ℝ))⁻¹ := (inv_div _ _).symm
      _ ≤ (Real.exp (-(m : ℝ) / 2 ^ p))⁻¹ := inv_anti₀ hEpos hE.2
  · calc (Real.exp (-(m : ℝ) / 2 ^ p))⁻¹ ≤ ((L : ℝ) / (Q : ℝ))⁻¹ := inv_anti₀ hLq hE.1
      _ = (Q : ℝ) / (L : ℝ) := inv_div _ _
      _ = (((S * Q : ℕ) : ℝ) / (L : ℝ)) / 2 ^ p := by
          rw [Nat.cast_mul, hS, mul_comm, nvexpiv_cancel _ _ _ hS0.ne']
      _ ≤ ((S * Q / L + 1 : ℕ) : ℝ) / 2 ^ p :=
          div_le_div_of_nonneg_right (le_natDiv_succ _ hLn) hS0.le

set_option linter.auxLemma false

attribute [local irreducible] expCore

/-- A copy of `expPt` with the call to `expCore` abstracted into a parameter `F` (the mention of
`expCore` in the body only keeps the kernel's unfolding heights of both definitions equal). -/
private def nvexpiv_pt (F : ℕ → ℕ → Option (ℕ × ℕ)) (p : ℕ) (m : ℤ) : Option Iv :=
  let _u := expCore
  let g := sc gB
  let S := sc p
  let q := sc (p + gB)
  expPt.match_1 (fun _ => Option Iv) (F (p + gB) (m.natAbs * g)) (fun _ => none)
    (fun L U =>
      if 0 ≤ m then some (((L / g : ℕ) : ℤ), ((U / g + 1 : ℕ) : ℤ))
      else if 0 < L then some (((S * q / U : ℕ) : ℤ), ((S * q / L + 1 : ℕ) : ℤ)) else none)

private lemma nvexpiv_pt_eq (p : ℕ) (m : ℤ) : expPt p m = nvexpiv_pt expCore p m := rfl

private lemma nvexpiv_pt_cases {F : ℕ → ℕ → Option (ℕ × ℕ)} {p : ℕ} {m : ℤ} {I : Iv}
    (h : nvexpiv_pt F p m = some I) :
    ∃ L U : ℕ, F (p + gB) (m.natAbs * sc gB) = some (L, U) ∧
      ((0 ≤ m ∧ I = (((L / sc gB : ℕ) : ℤ), ((U / sc gB + 1 : ℕ) : ℤ))) ∨
       (¬ 0 ≤ m ∧ 0 < L ∧
         I = (((sc p * sc (p + gB) / U : ℕ) : ℤ), ((sc p * sc (p + gB) / L + 1 : ℕ) : ℤ)))) := by
  unfold nvexpiv_pt at h
  dsimp only at h
  generalize F (p + gB) (m.natAbs * sc gB) = c0 at h ⊢
  rcases c0 with _ | ⟨L, U⟩
  · cases h
  · refine ⟨L, U, rfl, ?_⟩
    dsimp only at h
    by_cases hm : 0 ≤ m
    · rw [if_pos hm] at h
      exact Or.inl ⟨hm, (Option.some.inj h).symm⟩
    · by_cases hL : 0 < L
      · rw [if_neg hm, if_pos hL] at h
        exact Or.inr ⟨hm, hL, (Option.some.inj h).symm⟩
      · rw [if_neg hm, if_neg hL] at h
        cases h

theorem expPt_sound (p : ℕ) (m : ℤ) {I : Iv} (h : expPt p m = some I) :
    Mem p I (Real.exp ((m : ℝ) / 2 ^ p)) := by
  obtain ⟨L, U, hc, hI⟩ := @nvexpiv_pt_cases expCore p m I ((nvexpiv_pt_eq p m).symm.trans h)
  have hE := expCore_sound hc
  rcases hI with ⟨hm, rfl⟩ | ⟨hm, hL, rfl⟩
  · exact nvexpiv_core_nonneg (sc_pos gB) (nvexpiv_hw p)
      (nvexpiv_xq p m.natAbs (sc gB) (sc (p + gB)) (m : ℝ) (Nat.cast_pos.mpr (sc_pos gB))
        (nvexpiv_hw p) (nvexpiv_hk_nonneg hm)) hm hE
  · exact nvexpiv_core_neg hL (sc_eq p) (Nat.cast_pos.mpr (sc_pos (p + gB)))
      (nvexpiv_xq p m.natAbs (sc gB) (sc (p + gB)) (-(m : ℝ)) (Nat.cast_pos.mpr (sc_pos gB))
        (nvexpiv_hw p) (nvexpiv_hk_neg hm)) hE

private def nvexpiv_iv (E : ℕ → ℤ → Option Iv) (p : ℕ) (a : Iv) : Option Iv :=
  let _u := expPt
  ivExp.match_1 (fun _ _ => Option Iv) (E p a.1) (E p a.2) (fun l h => some (l.1, h.2))
    (fun _ _ => none)

private lemma nvexpiv_iv_eq (p : ℕ) (a : Iv) : ivExp p a = nvexpiv_iv expPt p a := rfl

private lemma nvexpiv_iv_cases {E : ℕ → ℤ → Option Iv} {p : ℕ} {a b : Iv}
    (h : nvexpiv_iv E p a = some b) :
    ∃ l u : Iv, E p a.1 = some l ∧ E p a.2 = some u ∧ b = (l.1, u.2) := by
  unfold nvexpiv_iv at h
  dsimp only at h
  generalize E p a.1 = o1 at h ⊢
  generalize E p a.2 = o2 at h ⊢
  rcases o1 with _ | l <;> rcases o2 with _ | u
  · cases h
  · cases h
  · cases h
  · exact ⟨l, u, rfl, rfl, (Option.some.inj h).symm⟩

theorem mem_ivExp {p : ℕ} {a b : Iv} {x : ℝ} (ha : Mem p a x) (h : ivExp p a = some b) :
    Mem p b (Real.exp x) := by
  obtain ⟨l, u, e1, e2, e3⟩ := @nvexpiv_iv_cases expPt p a b ((nvexpiv_iv_eq p a).symm.trans h)
  have hl' := expPt_sound p a.1 e1
  have hu' := expPt_sound p a.2 e2
  rw [e3]
  unfold Mem at ha hl' hu' ⊢
  exact ⟨hl'.1.trans (Real.exp_le_exp.2 ha.1), (Real.exp_le_exp.2 ha.2).trans hu'.2⟩

end GwPaper.Nv

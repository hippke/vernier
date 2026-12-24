-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxThinCount
import GwExponent.Algebra.YoFinChi

/-!
# Yx: the exact law of the thinned copies (package)

If the signs are independent with means `a`, the thinned copies have the law `thinLaw m q K a` (product over the
coordinates of the one-coordinate laws of `YxThinCount`); on the null (`a = 0`) this is EXACTLY the law of `K · 2n`
independent fair bits (`copyLaw` with zero means).

Proof plan. `yx_thinAvg_law`: unfold `expect`, `prodLaw`, `thinAvg`; write `f (thinVec x w) = ∑_v [thinVec x w = v] f v`
(`Finset.sum_ite_eq`), exchange sums (`Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_div`). For fixed `v`:
`[thinVec x w = v] = ∏_j [(k ↦ thinVec x w k j) = (k ↦ v k j)]` (`funext` both ways; `Finset.prod_boole`-type
`Finset.prod_ite_eq`/`Fintype.prod_boole`), and `∑_x ∑_w ∏_j g_j(x_j, w_j) = ∏_j ∑_{u} ∑_{w_j} g_j(u, w_j)`
(`Fintype.sum_prod_type'`, then `Fintype.prod_sum` backwards over `CIdx m` with fibre `Bool × (Fin (2^q) × (Fin K → Bool))`;
or `Finset.prod_univ_sum`). Each factor is `yx_thin_count` with `s = (k ↦ v k j)`, divided by `2^q 2^K`:
`(2^q + a_j ∑ sgn)/(2^q 2^K) = (1 + a_j/2^q ∑ sgn)/2^K` (`field_simp`); the normalisation
`((2^q 2^K))^(2n) = ∏_j (2^q 2^K)` (`Finset.prod_const`, `Finset.card_univ`, `Fintype.card_prod`, `Fintype.card_fin`).
`yx_thinLaw_zero`: both sides are `∏_j 2^{-K}` resp. `∏_k ∏_j 1/2` (`prodLaw`, `zero_mul`, `Finset.prod_const`,
`Finset.prod_comm`, `Fintype.card_fin`, `pow_mul`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_tl_ps {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P] (g : ι → Bool → P → ℝ) :
    ∑ x : ι → Bool, ∑ w : ι → P, ∏ j, g j (x j) (w j) = ∏ j, ∑ u : Bool, ∑ w : P, g j u w := by
  have h1 : ∀ x : ι → Bool, ∑ w : ι → P, ∏ j, g j (x j) (w j) = ∏ j, ∑ w : P, g j (x j) w := by
    intro x
    have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset P)) (fun j w => g j (x j) w)
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  simp_rw [h1]
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) (fun j u => ∑ w : P, g j u w)
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private lemma yx_tl_ind (m q K : ℕ) (x : CIdx m → Bool) (w : CIdx m → Fin (2 ^ q) × (Fin K → Bool))
    (v : Fin K → CIdx m → Bool) :
    (if thinVec x w = v then (1 : ℝ) else 0) =
      ∏ j : CIdx m, (if (fun k : Fin K => if ((w j).1 : ℕ) = (k : ℕ) then x j else (w j).2 k) = (fun k => v k j)
        then (1 : ℝ) else 0) := by
  have e : thinVec x w = v ↔ ∀ j : CIdx m, (fun k : Fin K => if ((w j).1 : ℕ) = (k : ℕ) then x j else (w j).2 k) = (fun k => v k j) := by
    constructor
    · intro h j; funext k; exact congrFun (congrFun h k) j
    · intro h; funext k j; exact congrFun (h j) k
  by_cases hh : thinVec x w = v
  · rw [if_pos hh, Finset.prod_eq_one]
    intro j _
    exact if_pos (e.1 hh j)
  · rw [if_neg hh]
    symm
    apply Finset.prod_eq_zero_iff.2
    by_contra hcon
    push_neg at hcon
    apply hh
    rw [e]
    intro j
    have := hcon j (Finset.mem_univ _)
    by_contra hne
    exact this (if_neg hne)

private lemma yx_tl_cnt (m q K : ℕ) (hK : K ≤ 2 ^ q) (a : CIdx m → ℝ) (v : Fin K → CIdx m → Bool) :
    ∑ x : CIdx m → Bool, ∑ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool),
      prodLaw a x * (if thinVec x w = v then (1 : ℝ) else 0) =
      ∏ j : CIdx m, ((2 : ℝ) ^ q + a j * ∑ k, sgn (v k j)) := by
  have h : ∀ (x : CIdx m → Bool) (w : CIdx m → Fin (2 ^ q) × (Fin K → Bool)), prodLaw a x * (if thinVec x w = v then (1 : ℝ) else 0) =
      ∏ j : CIdx m, ((1 + a j * sgn (x j)) / 2 *
        (if (fun k : Fin K => if ((w j).1 : ℕ) = (k : ℕ) then x j else (w j).2 k) = (fun k => v k j)
          then (1 : ℝ) else 0)) := by
    intro x w
    rw [yx_tl_ind, prodLaw, ← Finset.prod_mul_distrib]
  simp_rw [h]
  refine (yx_tl_ps (ι := CIdx m) (P := Fin (2 ^ q) × (Fin K → Bool))
    (fun j u w => (1 + a j * sgn u) / 2 *
        (if (fun k : Fin K => if ((w).1 : ℕ) = (k : ℕ) then u else (w).2 k) = (fun k => v k j)
          then (1 : ℝ) else 0))).trans ?_
  exact Finset.prod_congr rfl (fun j _ => yx_thin_count q K hK (a j) (fun k => v k j))

theorem yx_thinAvg_law (m q K : ℕ) (hK : K ≤ 2 ^ q) (a : CIdx m → ℝ) (f : (Fin K → CIdx m → Bool) → ℝ) :
    expect (prodLaw a) (thinAvg m q K f) = ∑ v, thinLaw m q K a v * f v := by
  have hN : ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3) = ∏ _j : CIdx m, ((2 : ℝ) ^ q * 2 ^ K) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 1
    ring
  have hf : ∀ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool), ∀ x : CIdx m → Bool,
      f (thinVec x w) = ∑ v, (if thinVec x w = v then (1 : ℝ) else 0) * f v := by
    intro w x
    simp [Finset.sum_ite_eq]
  have hlaw : ∀ v, thinLaw m q K a v = (∏ j : CIdx m, ((2 : ℝ) ^ q + a j * ∑ k, sgn (v k j))) /
      ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3) := by
    intro v
    rw [hN, thinLaw, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp
  unfold expect thinAvg
  calc ∑ x, prodLaw a x * ((∑ w, f (thinVec x w)) / ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3))
      = (∑ x, ∑ w, ∑ v, prodLaw a x * ((if thinVec x w = v then (1 : ℝ) else 0) * f v)) /
          ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro w _
        rw [hf w x, Finset.mul_sum]
    _ = (∑ v, (∑ x, ∑ w, prodLaw a x * (if thinVec x w = v then (1 : ℝ) else 0)) * f v) /
          ((2 : ℝ) ^ q * 2 ^ K) ^ (2 * m ^ 3) := by
        congr 1
        calc ∑ x : CIdx m → Bool, ∑ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool), ∑ v : Fin K → CIdx m → Bool,
              prodLaw a x * ((if thinVec x w = v then (1 : ℝ) else 0) * f v)
            = ∑ x : CIdx m → Bool, ∑ v : Fin K → CIdx m → Bool, ∑ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool),
              prodLaw a x * ((if thinVec x w = v then (1 : ℝ) else 0) * f v) :=
              Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
          _ = ∑ v : Fin K → CIdx m → Bool, ∑ x : CIdx m → Bool, ∑ w : CIdx m → Fin (2 ^ q) × (Fin K → Bool),
              prodLaw a x * ((if thinVec x w = v then (1 : ℝ) else 0) * f v) := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            ring
    _ = ∑ v, thinLaw m q K a v * f v := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v _
        rw [yx_tl_cnt m q K hK a v, hlaw v]
        ring

theorem yx_thinLaw_zero (m q K : ℕ) (v : Fin K → CIdx m → Bool) :
    thinLaw m q K (fun _ => 0) v = copyLaw (fun _ _ => 0) v := by
  unfold thinLaw copyLaw prodLaw
  simp only [zero_div, zero_mul, add_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_prod]
  rw [one_div, one_div, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end GwPaper.Yw

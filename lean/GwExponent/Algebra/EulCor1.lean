-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulThm1
import GwExponent.Algebra.StabSup
import GwExponent.Algebra.NuFeas

/-!
# Cor 1: Conjecture S modulo level conditioning, finite form (package `EulCor1`)

Source: CONJS.md Cor 1: if `ρ(S_1(π)) ≤ K` for all Euler gates then `ν_C(P_j) ≤ K 3^{j/2} |Bal| Stab`. Here with
`√binom(j,k) ≤ √(2^j)` (two-block form) instead of `√M_π ≤ 3^{j/2}`.

Statements.
* `eul_cor1`: `ν_C(P_j) ≤ K √(2^j) |Bal| · stabNum C j` (as `OwnDecomp`).
* `eul_cor1_stabC`: with `σ_0 > 0` and `Stab_j ≤ T`, `T ≥ 0`:
  `ν_C(P_j) ≤ (K √(2^j) (s + 1) T) · √(j!) σ_0` (the normalisation of NORMN's existence form).

Proof plan.
* `eul_cor1`: `eul_thm1` with `ρ ≡ K`, then `nu_ownDecomp_mono` and termwise
  `√binom ≤ √(2^j)` (`Real.sqrt_le_sqrt`, `Nat.choose_le_two_pow` cast), `‖E(π)‖ ≤ stabNum` (`stab_bound_num`, second
  component, with `eul_mem_eulSet`), `Finset.sum_le_card_nsmul`; all factors `≥ 0` (`mul_le_mul`, `stab_num_nonneg`).
* `eul_cor1_stabC`: `stabNum = stabC · √(j!) σ_0` (`stabC` unfolds; `div_mul_cancel₀`, `σ_0 > 0`, `j! > 0`; the same
  computation as the private `stabC_mul_eq_stabNum` in StabCor), `|Bal| ≤ s ≤ s + 1` (`Finset.card_filter_le`,
  `card_range`), then `nu_ownDecomp_mono`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single Euler term: `√binom(j, k) K ‖E(π)‖ ≤ K √(2^j) stabNum`. -/
private theorem eul_cor1_term (C : Circuit ι) {j : ℕ} (da db : ℕ → ℕ) (s : ℕ → Fin 3) {K : ℝ} (hK : 0 ≤ K)
    {t : ℕ} (ht : t ∈ eulSet C j da db) :
    Real.sqrt (j.choose (selK da db s t) : ℝ) * K * tNorm (Epi C j t (da t) (db t))
      ≤ K * Real.sqrt ((2 : ℝ) ^ j) * stabNum C j := by
  obtain ⟨htlt, hk⟩ := eul_mem_eulSet C da db ht
  have hch : Real.sqrt (j.choose (selK da db s t) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ j) := by
    apply Real.sqrt_le_sqrt
    have h1 : j.choose (selK da db s t) ≤ 2 ^ j := Nat.choose_le_two_pow j _
    exact_mod_cast h1
  have hE : tNorm (Epi C j t (da t) (db t)) ≤ stabNum C j :=
    (stab_bound_num C j).2 t htlt (da t) (db t) hk
  have hEn : 0 ≤ tNorm (Epi C j t (da t) (db t)) := by
    unfold tNorm
    exact Real.sqrt_nonneg _
  have hA : Real.sqrt (j.choose (selK da db s t) : ℝ) * K ≤ Real.sqrt ((2 : ℝ) ^ j) * K :=
    mul_le_mul_of_nonneg_right hch hK
  have hB : 0 ≤ Real.sqrt ((2 : ℝ) ^ j) * K := mul_nonneg (Real.sqrt_nonneg _) hK
  calc Real.sqrt (j.choose (selK da db s t) : ℝ) * K * tNorm (Epi C j t (da t) (db t))
      ≤ Real.sqrt ((2 : ℝ) ^ j) * K * stabNum C j := mul_le_mul hA hE hEn hB
    _ = K * Real.sqrt ((2 : ℝ) ^ j) * stabNum C j := by ring

theorem eul_cor1 (C : Circuit ι) {j d : ℕ} (hj : 2 ≤ j) (da db : ℕ → ℕ) (hH : EulHom C da db)
    (s : ℕ → Fin 3) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ t ∈ eulSet C j da db, ∀ hkl : selK da db s t + (j - selK da db s t) = j,
      LevelDecomp C hkl d (polK (selK da db s t) (selF C da db s t))
        (K * tNorm (polK (selK da db s t) (selF C da db s t)))) :
    OwnDecomp C j d (polTensor C j)
      (K * Real.sqrt ((2 : ℝ) ^ j) * (eulSet C j da db).card * stabNum C j) := by
  have hthm : OwnDecomp C j d (polTensor C j)
      (∑ t ∈ eulSet C j da db, Real.sqrt (j.choose (selK da db s t) : ℝ) * K *
        tNorm (Epi C j t (da t) (db t))) :=
    eul_thm1 C hj da db hH s (fun _ => K) (fun _ _ => hK) hL
  refine nu_ownDecomp_mono C ?_ hthm
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun t ht => eul_cor1_term C da db s hK ht) (le_of_eq ?_)
  rw [nsmul_eq_mul]
  ring

theorem eul_cor1_stabC (C : Circuit ι) {j d : ℕ} (hj : 2 ≤ j) (da db : ℕ → ℕ) (hH : EulHom C da db)
    (s : ℕ → Fin 3) {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hσ : 0 < nullVar (cubeFn C)) (hStab : stabC C j ≤ T)
    (hL : ∀ t ∈ eulSet C j da db, ∀ hkl : selK da db s t + (j - selK da db s t) = j,
      LevelDecomp C hkl d (polK (selK da db s t) (selF C da db s t))
        (K * tNorm (polK (selK da db s t) (selF C da db s t)))) :
    OwnDecomp C j d (polTensor C j)
      (K * Real.sqrt ((2 : ℝ) ^ j) * ((C.size : ℝ) + 1) * T * Real.sqrt (j.factorial : ℝ) *
        Real.sqrt (nullVar (cubeFn C))) := by
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hs : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  -- `stabNum = stabC · √(j!) σ_0` (same computation as `stabC_mul_eq_stabNum` in StabCor)
  have hsN : stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) = stabNum C j := by
    unfold stabC
    field_simp
  have hN : stabNum C j ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hStab hf.le) hs.le
  have hc : (eulSet C j da db).card ≤ C.size := by
    calc (eulSet C j da db).card
        ≤ (Finset.range C.size).card :=
          Finset.card_le_card fun t ht => Finset.mem_range.2 (eul_mem_eulSet C da db ht).1
      _ = C.size := Finset.card_range _
  have hc' : ((eulSet C j da db).card : ℝ) ≤ (C.size : ℝ) + 1 := by
    have : ((eulSet C j da db).card : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hc
    linarith
  have h1 : ((eulSet C j da db).card : ℝ) * stabNum C j
      ≤ ((C.size : ℝ) + 1) * (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
    mul_le_mul hc' hN (stab_num_nonneg C j) (by positivity)
  refine nu_ownDecomp_mono C ?_ (eul_cor1 C hj da db hH s hK hL)
  calc K * Real.sqrt ((2 : ℝ) ^ j) * (eulSet C j da db).card * stabNum C j
      = (K * Real.sqrt ((2 : ℝ) ^ j)) * (((eulSet C j da db).card : ℝ) * stabNum C j) := by ring
    _ ≤ (K * Real.sqrt ((2 : ℝ) ^ j)) *
          (((C.size : ℝ) + 1) * (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hK (Real.sqrt_nonneg _))
    _ = K * Real.sqrt ((2 : ℝ) ^ j) * ((C.size : ℝ) + 1) * T * Real.sqrt (j.factorial : ℝ) *
          Real.sqrt (nullVar (cubeFn C)) := by ring

end GwExponent.Algebra

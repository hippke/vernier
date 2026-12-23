-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgCplxExp

/-!
# Yg package: the GW signal in the complex expansion is a sum of sampled k-fold sums

Statements:
* `yg_pow_chirp`: `ygPow e (c · e^{2πiθ}) = c · e^{2πi yeSgn(e) θ}` for real `c`, `θ`.
* `yg_prod_chirp`: `∏ᵢ ygPow (ε i) (ygChirp t B D κ λ (J i)) = ygAmp^l · yePhase λ (yeF ε (t ∘ J))`.
* `yg_signal_expand`: `(Tm(s_λ, …, s_λ) : ℂ) = ygAmp^l · ∑_ε yeDisc ε t (ygCoef U Tm ε) λ` for `s = gwSignal U t B D κ`.
Source:, plan item 4 (`T(s,…,s) = c^l ∑_ε yeDisc ε t A^ε λ`). Difficulty: easy-medium.

Proof plan.
* `yg_pow_chirp`: `cases e`; `true`: `yeSgn`, `one_mul`. `false`: `map_mul`, `Complex.conj_ofReal`, `← Complex.exp_conj`,
  `map_mul`, `Complex.conj_I`, `Complex.conj_ofReal`, `yeSgn`; `congr 1; push_cast; ring`.
* `yg_dot3_sum` (helper, stated below): `dot3 λ (∑ᵢ cᵢ • yᵢ) = ∑ᵢ cᵢ · dot3 λ yᵢ`: induction on the finset
  (`Finset.sum_induction` or `Finset.induction_on`) with `dot3` unfolded, `Prod.fst_add`, `Prod.snd_add`, `Prod.smul_fst`,
  `Prod.smul_snd`, `smul_eq_mul`; or `simp [dot3, Finset.mul_sum, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib]; ring`.
* `yg_prod_chirp`: unfold `ygChirp`, rewrite each factor with `yg_pow_chirp`; `Finset.prod_mul_distrib`, `Finset.prod_const`,
  `Finset.card_univ`, `Fintype.card_fin`, `Complex.ofReal_pow`; `← Complex.exp_sum`; unfold `yePhase`, `yeF`;
  `yg_dot3_sum`; `push_cast`; `Finset.mul_sum`; `congr 1; ring` termwise.
* `yg_signal_expand`: `rw [yg_gwSignal_eq, yg_cplx_expand]`, termwise `yg_prod_chirp`, unfold `yeDisc`;
  `Finset.mul_sum`; `ring` termwise (`Finset.sum_congr rfl`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `ygPow` of a real multiple of a phase. -/
theorem yg_pow_chirp (e : Bool) (c θ : ℝ) :
    ygPow e ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((yeSgn e * θ : ℝ) : ℂ)) := by
  cases e
  · simp only [ygPow, yeSgn, Bool.false_eq_true, ite_false, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, map_ofNat]
    congr 2
    push_cast
    ring
  · simp [ygPow, yeSgn]

/-- `dot3` is linear in its second argument. -/
theorem yg_dot3_sum {ι : Type*} (s : Finset ι) (lam : ℝ × ℝ × ℝ) (c : ι → ℝ) (y : ι → ℝ × ℝ × ℝ) :
    dot3 lam (∑ i ∈ s, c i • y i) = ∑ i ∈ s, c i * dot3 lam (y i) := by
  unfold dot3
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The product of the signed GW samples along a multi-index is the amplitude power times a phase of `yeF`. -/
theorem yg_prod_chirp {l n : ℕ} (ε : Fin l → Bool) (J : Fin l → Fin n) (t : Fin n → ℝ) (B D κ : ℝ)
    (lam : ℝ × ℝ × ℝ) :
    ∏ i, ygPow (ε i) (ygChirp t B D κ lam (J i)) =
      ((ygAmp B D κ : ℝ) : ℂ) ^ l * yePhase lam (yeF ε (fun i => t (J i))) := by
  have h : ∀ i, ygPow (ε i) (ygChirp t B D κ lam (J i)) =
      ((ygAmp B D κ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ((yeSgn (ε i) * dot3 lam (cubicp (t (J i))) : ℝ) : ℂ)) :=
    fun i => yg_pow_chirp (ε i) (ygAmp B D κ) (dot3 lam (cubicp (t (J i))))
  have hd : dot3 lam (yeF ε (fun i => t (J i))) =
      ∑ i, yeSgn (ε i) * dot3 lam (cubicp (t (J i))) :=
    yg_dot3_sum Finset.univ lam (fun i => yeSgn (ε i)) (fun i => cubicp (t (J i)))
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  unfold yePhase
  rw [hd, Complex.ofReal_sum, Finset.mul_sum]

/-- `Tm(s, …, s)` for the GW signal as the amplitude power times a sum of `2^l` sampled k-fold sums. -/
theorem yg_signal_expand {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (t : Fin n → ℝ) (B D κ : ℝ)
    (lam : ℝ × ℝ × ℝ) :
    ((Tm (fun _ => gwSignal U t B D κ lam) : ℝ) : ℂ) =
      ((ygAmp B D κ : ℝ) : ℂ) ^ l * ∑ ε : Fin l → Bool, yeDisc ε t (ygCoef U Tm ε) lam := by
  simp only [yg_gwSignal_eq]
  rw [yg_cplx_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  unfold yeDisc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [yg_prod_chirp]
  ring

end GwExponent.Algebra

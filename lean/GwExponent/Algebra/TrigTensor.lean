-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Trigonometric expansion and tensor Parseval for phase ensembles (package `TrigTensor`)

For `μ_θ = phaseMean β v θ` and real coefficients `c` on words `w : Fin j → L × Fin 2`:
  `∑_w c_w ∏ₜ μ_{θ, w t} = β^j ∑_{e ∈ {±}^j} ∑_{l : Fin j → L} c^{(e)}_l e(θ · ∑ₜ eₜ v(lₜ))`
with `c^{(e)} = ctil c e`, and `∑_e ‖c^{(e)}‖² = 2^{-j} ‖c‖²` (per slot, `(cos, sin) ↦ (e⁺, e⁻)` is `2^{-1/2}`
times a unitary).

Source: LOWER.md Lemma 1.4, proof, first two sentences.

Proof plan.
1. Per slot: `cos(2πx) = (e(x) + e(-x))/2`, `sin(2πx) = (-i/2) e(x) + (i/2) e(-x)` (`Complex.cos`,
   `Complex.sin` definitions, `Complex.ofReal_cos`, `Complex.ofReal_sin`, `Complex.exp_neg`); so
   `phaseMean β v θ (l, q) = β ∑_{b : Bool} wco b q · e(esgn b · θ·v(l))`.
2. Product over slots of sums = sum over sign patterns of products: `Finset.prod_univ_sum`
   (`∏ₜ ∑_b = ∑_{e : Fin j → Bool} ∏ₜ`), `Complex.exp_sum` / `cexp` additivity
   (`Complex.exp_add`, `Finset.prod` of exponentials), linearity of `pdot` and `tupleVec`.
3. Reindex `w : Fin j → L × Fin 2` as `(l, q)` (`Equiv.arrowProdEquivProdArrow`, `Fintype.sum_prod_type'`).
4. Parseval: `‖z‖² = z · conj z` (`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`); expand
   `∑_e |∑_q c_q W_{e,q}|² = ∑_{q,q'} c_q c_{q'} ∏ₜ (∑_b wco(b,qₜ) conj wco(b,q'ₜ))` (`Finset.prod_univ_sum`
   again), and the per-slot Gram matrix is `(1/2) I` (four cases, `Fin 2` and `Bool` by `decide`/`simp`).
-/

open Finset

namespace GwExponent.Algebra

/-- Letter sum reindexing. -/
private lemma sum_letters {j : ℕ} {L' : Type*} [Fintype L'] {N : Type*} [AddCommMonoid N]
    (F : (Fin j → L' × Fin 2) → N) :
    ∑ w : Fin j → L' × Fin 2, F w = ∑ l : Fin j → L', ∑ q : Fin j → Fin 2, F (fun t => (l t, q t)) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin j) (fun _ => L') (fun _ => Fin 2)) _ _ ?_
  intro w
  rfl

/-- Per-letter trigonometric expansion. -/
private lemma letter_expand (x : ℝ) (q : Fin 2) :
    (((if q = 0 then Real.cos (2 * Real.pi * x) else Real.sin (2 * Real.pi * x)) : ℝ) : ℂ) =
      ∑ b : Bool, wco b q * cexp (esgn b * x) := by
  rw [Fintype.sum_bool]
  have hE : ∀ s : ℝ, cexp s = Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := fun s => rfl
  fin_cases q
  · simp [wco, esgn, hE, Complex.ofReal_cos, Complex.cos, Complex.exp_neg]
    ring_nf
  · simp [wco, esgn, hE, Complex.ofReal_sin, Complex.sin, Complex.exp_neg]
    ring_nf

/-- A phase vector of a signed tuple is the signed sum of the phase products. -/
private lemma pdot_tuple {L' : Type*} {j : ℕ} {M : Fin 3 → ℕ} (θ : PLabel M) (v : L' → Fin 3 → ℝ)
    (e : Fin j → Bool) (l : Fin j → L') :
    pdot θ (tupleVec v e l) = ∑ t, esgn (e t) * pdot θ (v (l t)) := by
  unfold pdot tupleVec
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Product of exponentials of real arguments. -/
private lemma cexp_prod {j : ℕ} (s : Fin j → ℝ) : ∏ t, cexp (s t) = cexp (∑ t, s t) := by
  unfold cexp
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- One term of the expansion: the product over the slots of a fixed word. -/
private lemma prod_letters {L' : Type*} {j : ℕ} {M : Fin 3 → ℕ} (β : ℝ) (v : L' → Fin 3 → ℝ)
    (θ : PLabel M) (l : Fin j → L') (q : Fin j → Fin 2) :
    ∏ t, (((phaseMean β v θ (l t, q t)) : ℝ) : ℂ) =
      (β : ℂ) ^ j * ∑ e : Fin j → Bool, (∏ t, wco (e t) (q t)) * cexp (pdot θ (tupleVec v e l)) := by
  have h1 : ∀ t, (((phaseMean β v θ (l t, q t)) : ℝ) : ℂ) =
      (β : ℂ) * ∑ b : Bool, wco b (q t) * cexp (esgn b * pdot θ (v (l t))) := by
    intro t
    unfold phaseMean
    rw [Complex.ofReal_mul, letter_expand]
  rw [Finset.prod_congr rfl (fun t _ => h1 t), Finset.prod_mul_distrib, Fintype.prod_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, cexp_prod, pdot_tuple]


/-- Gram matrix of one slot: `∑_b wco(b,a) conj(wco(b,a')) = δ_{aa'} / 2`. -/
private lemma slot_gram (a a' : Fin 2) :
    ∑ b : Bool, wco b a * (starRingEnd ℂ) (wco b a') = if a = a' then (1 / 2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [wco, Complex.ext_iff, map_div₀, map_ofNat] <;> norm_num

/-- Gram product over the slots of two words. -/
private lemma word_gram {j : ℕ} (q q' : Fin j → Fin 2) :
    ∑ e : Fin j → Bool, (∏ t, wco (e t) (q t)) * ∏ t, (starRingEnd ℂ) (wco (e t) (q' t)) =
      if q = q' then (1 / 2 : ℂ) ^ j else 0 := by
  have h1 : ∑ e : Fin j → Bool, (∏ t, wco (e t) (q t)) * ∏ t, (starRingEnd ℂ) (wco (e t) (q' t)) =
      ∏ t, ∑ b : Bool, wco b (q t) * (starRingEnd ℂ) (wco b (q' t)) := by
    rw [Fintype.prod_sum (fun t b => wco b (q t) * (starRingEnd ℂ) (wco b (q' t)))]
    exact Finset.sum_congr rfl fun e _ => by rw [← Finset.prod_mul_distrib]
  rw [h1]
  simp only [slot_gram]
  by_cases h : q = q'
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, q t ≠ q' t := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (mem_univ t) (by simp [ht])

/-- Parseval for one block of words: `∑_e ‖∑_q f_q W_{e,q}‖² = 2^{-j} ∑_q f_q²`. -/
private lemma block_parseval (j : ℕ) (f : (Fin j → Fin 2) → ℝ) :
    ∑ e : Fin j → Bool, ‖∑ q : Fin j → Fin 2, ((f q : ℝ) : ℂ) * ∏ t, wco (e t) (q t)‖ ^ 2 =
      (1 / 2 : ℝ) ^ j * ∑ q, f q ^ 2 := by
  have key : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, key]
  have hz : ∀ e : Fin j → Bool,
      (∑ q : Fin j → Fin 2, ((f q : ℝ) : ℂ) * ∏ t, wco (e t) (q t)) *
        (starRingEnd ℂ) (∑ q : Fin j → Fin 2, ((f q : ℝ) : ℂ) * ∏ t, wco (e t) (q t)) =
      ∑ q : Fin j → Fin 2, ∑ q' : Fin j → Fin 2, ((f q : ℂ) * (f q' : ℂ)) *
        ((∏ t, wco (e t) (q t)) * ∏ t, (starRingEnd ℂ) (wco (e t) (q' t))) := by
    intro e
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_prod]
    ring
  rw [Finset.sum_congr rfl fun e _ => hz e, Finset.sum_comm]
  simp only [Finset.sum_comm (γ := Fin j → Bool), ← Finset.mul_sum, word_gram]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sum, sq, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun q _ => by ring


variable {L : Type*} [Fintype L] [DecidableEq L] {M : Fin 3 → ℕ}

theorem trig_expand (β : ℝ) (v : L → Fin 3 → ℝ) (j : ℕ) (c : (Fin j → L × Fin 2) → ℝ)
    (θ : PLabel M) :
    (((∑ w : Fin j → L × Fin 2, c w * ∏ t, phaseMean β v θ (w t) : ℝ)) : ℂ) =
      (β : ℂ) ^ j * ∑ e : Fin j → Bool, ∑ l : Fin j → L, ctil c e l * cexp (pdot θ (tupleVec v e l)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [sum_letters]
  have hL : ∀ (l : Fin j → L) (q : Fin j → Fin 2),
      ((c (fun t => (l t, q t)) : ℝ) : ℂ) * ∏ t, (((phaseMean β v θ (l t, q t)) : ℝ) : ℂ) =
        ∑ e : Fin j → Bool, (β : ℂ) ^ j * (((c (fun t => (l t, q t)) : ℝ) : ℂ) *
          ((∏ t, wco (e t) (q t)) * cexp (pdot θ (tupleVec v e l)))) := by
    intro l q
    rw [prod_letters]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [hL]
  have hR : ∀ (e : Fin j → Bool) (l : Fin j → L), ctil c e l * cexp (pdot θ (tupleVec v e l)) =
      ∑ q : Fin j → Fin 2, ((c (fun t => (l t, q t)) : ℝ) : ℂ) *
        ((∏ t, wco (e t) (q t)) * cexp (pdot θ (tupleVec v e l))) := by
    intro e l
    unfold ctil
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [hR, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm

theorem tensor_parseval (j : ℕ) (c : (Fin j → L × Fin 2) → ℝ) :
    ∑ e : Fin j → Bool, ∑ l : Fin j → L, ‖ctil c e l‖ ^ 2 = (1 / 2 : ℝ) ^ j * ∑ w, c w ^ 2 := by
  rw [Finset.sum_comm]
  simp only [ctil]
  rw [Finset.sum_congr rfl fun l _ => block_parseval j (fun q => c (fun t => (l t, q t)))]
  rw [sum_letters]
  simp only [Finset.mul_sum]

end GwExponent.Algebra

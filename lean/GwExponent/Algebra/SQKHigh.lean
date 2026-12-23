-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQKOrth

/-!
# k-sample queries: the part of order ≥ 2 (package `SQKHigh`)

Source: SQ.md sect. 2.2, proof of Corollary 2.3: "By Cauchy-Schwarz, ∑_{|S| ≥ 2} |<φ^{=S}, g^{⊗S}>| ≤
sd(φ) ((1+x)^k - 1 - kx)^{1/2} ≤ sd(φ) k x (kx ≤ 1)".

Statements (`x = eθ_Z gDen²`).
* `binom_tail_le`: `0 ≤ x`, `k x ≤ 1` → `(1+x)^k - 1 - k x ≤ (k x)²`.
* `sum_pow_card_ge_two`: `∑_{|S| ≥ 2} x^{|S|} = (1+x)^k - 1 - k x` (subsets of `Fin k`).
* `high_bound`: `|∑_{|S| ≥ 2} eθ(φ G_S)| ≤ √(varU φ) · √((1+x)^k - 1 - k x)`.
* `high_bound_lin`: if moreover `k x ≤ 1`: `|∑_{|S| ≥ 2} eθ(φ G_S)| ≤ √(varU φ) · (k x)`.

Proof plan.
* `binom_tail_le`: `(1+x)^k ≤ exp(kx)` (`Real.add_one_le_exp`, `Real.exp_nat_mul`/`pow_le_pow_left₀`), and
  `exp u - 1 - u ≤ u²` for `|u| ≤ 1` (`Real.abs_exp_sub_one_sub_id_le`, `le_abs_self`).
* `sum_pow_card_ge_two`: `∑_{S} x^{|S|} = (1+x)^k` (`Finset.sum_pow_mul_eq_add_pow x 1 univ`, `one_pow`, `mul_one`,
  `Finset.powerset_univ`, `card_univ`, `Fintype.card_fin`); the sets with `|S| ≤ 1` contribute `1 + k x`
  (`Finset.sum_filter_add_sum_filter_not`; `|S| = 0` iff `S = ∅`; `|S| = 1` sets are `powersetCard 1 univ`, card `k`,
  `Finset.sum_const`, `Finset.card_powersetCard`, `Nat.choose_one_right`).
* `high_bound`: `F = filter (2 ≤ card)`, `H w = ∑_{S∈F} G_S w`. `eθ (φ G_S) = eθ ((φ - eθ φ) G_S)` (`eθ_G`, `S ≠ ∅`), so the
  sum is `eθ ((φ - p₀) H)` (linearity). Cauchy-Schwarz for `eθ`: `|eθ (u v)| ≤ √(eθ u²) √(eθ v²)`
  (`Finset.sum_mul_sq_le_sq_mul_sq`, `Real.sqrt_le_sqrt`, `abs_le_of_sq_le`... or `inner_mul_le_norm_mul_norm` in
  `EuclideanSpace`); `eθ ((φ - p₀)²) = varU φ` (expand); `eθ H² = ∑_{S,T ∈ F} eθ(G_S G_T) = ∑_{S∈F} x^{|S|}`
  (`Finset.sum_mul_sum`, `eθ_G_mul_G`, `Finset.sum_ite_eq`), then `sum_pow_card_ge_two`.
* `high_bound_lin`: `high_bound`, `binom_tail_le`, `Real.sqrt_le_sqrt`, `Real.sqrt_sq` (`k x ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L]

/-- `eθ` of a nonnegative function is nonnegative. -/
private lemma eθ_nonneg_aux {Θ : Type*} [Fintype Θ] (f : Θ → ℝ) (hf : ∀ θ, 0 ≤ f θ) : 0 ≤ eθ f :=
  div_nonneg (sum_nonneg fun θ _ => hf θ) (Nat.cast_nonneg _)

/-- `eθ` commutes with finite sums of functions. -/
private lemma eθ_sum_fun_aux {Θ : Type*} [Fintype Θ] {ι : Type*} (s : Finset ι) (f : ι → Θ → ℝ) :
    eθ (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, eθ (f i) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- Subtracting a constant from the first factor: `eθ((f - c) G) = eθ(f G) - c eθ G`. -/
private lemma eθ_sub_mul_aux {Θ : Type*} [Fintype Θ] (f G : Θ → ℝ) (c : ℝ) :
    eθ (fun θ => (f θ - c) * G θ) = eθ (fun θ => f θ * G θ) - c * eθ G := by
  unfold eθ
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Expansion of the centred second moment: `eθ((f - c)²) = eθ(f²) - 2c eθ f + c²` on a non-empty type. -/
private lemma eθ_sq_sub_aux {Θ : Type*} [Fintype Θ] [Nonempty Θ] (f : Θ → ℝ) (c : ℝ) :
    eθ (fun θ => (f θ - c) ^ 2) = eθ (fun θ => f θ ^ 2) - 2 * c * eθ f + c ^ 2 := by
  have hN : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ θ, (f θ - c) ^ 2 = f θ ^ 2 - 2 * c * f θ + c ^ 2 := fun θ => by ring
  unfold eθ
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Cauchy-Schwarz for `eθ`: `|eθ(u v)| ≤ √(eθ u²) √(eθ v²)`. -/
private lemma eθ_cs_aux {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u v : Θ → ℝ) :
    |eθ (fun θ => u θ * v θ)| ≤ Real.sqrt (eθ (fun θ => u θ ^ 2)) * Real.sqrt (eθ (fun θ => v θ ^ 2)) := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hB : 0 ≤ eθ (fun θ => u θ ^ 2) := eθ_nonneg_aux _ fun θ => sq_nonneg _
  have hcs : (∑ θ, u θ * v θ) ^ 2 ≤ (∑ θ, u θ ^ 2) * ∑ θ, v θ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hA : eθ (fun θ => u θ * v θ) ^ 2 ≤ eθ (fun θ => u θ ^ 2) * eθ (fun θ => v θ ^ 2) := by
    unfold eθ
    rw [div_pow, show (∑ θ, u θ ^ 2) / (Fintype.card Θ : ℝ) * ((∑ θ, v θ ^ 2) / (Fintype.card Θ : ℝ)) =
      ((∑ θ, u θ ^ 2) * ∑ θ, v θ ^ 2) / (Fintype.card Θ : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  calc |eθ (fun θ => u θ * v θ)| = Real.sqrt (eθ (fun θ => u θ * v θ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (eθ (fun θ => u θ ^ 2) * eθ (fun θ => v θ ^ 2)) := Real.sqrt_le_sqrt hA
    _ = _ := Real.sqrt_mul hB _

/-- Binomial tail: `(1+x)^k - 1 - kx ≤ (kx)²` when `0 ≤ x` and `kx ≤ 1`. -/
theorem binom_tail_le {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hkx : (k : ℝ) * x ≤ 1) :
    (1 + x) ^ k - 1 - k * x ≤ ((k : ℝ) * x) ^ 2 := by
  have h1 : (1 + x) ^ k ≤ Real.exp (k * x) := by
    rw [Real.exp_natCast_mul, ← add_comm]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
  have hk : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
  have h2 : |(k : ℝ) * x| ≤ 1 := by rw [abs_of_nonneg hk]; exact hkx
  have h3 := Real.abs_exp_sub_one_sub_id_le h2
  have h4 := le_abs_self (Real.exp (k * x) - 1 - k * x)
  linarith

/-- Sum of `x^{|S|}` over the subsets of `Fin k` with at least two elements. -/
theorem sum_pow_card_ge_two (x : ℝ) (k : ℕ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), x ^ S.card = (1 + x) ^ k - 1 - k * x := by
  have hall : ∑ S : Finset (Fin k), x ^ S.card * (1:ℝ) ^ (k - S.card) = (x + 1) ^ k := by
    have := Fintype.sum_pow_mul_eq_add_pow (Fin k) x 1
    simpa using this
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset (Fin k) => 2 ≤ S.card)] at hall
  have hc : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => ¬ 2 ≤ S.card), x ^ S.card * (1:ℝ) ^ (k - S.card)
      = 1 + k * x := by
    have hset : univ.filter (fun S : Finset (Fin k) => ¬ 2 ≤ S.card) =
        powersetCard 0 (univ : Finset (Fin k)) ∪ powersetCard 1 (univ : Finset (Fin k)) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
      omega
    rw [hset, sum_union (disjoint_powersetCard_of_ne zero_ne_one _ _)]
    have e0 : ∑ S ∈ powersetCard 0 (univ : Finset (Fin k)), x ^ S.card * (1:ℝ) ^ (k - S.card) = 1 := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ))]
      · simp
      · intro S hS
        rw [mem_powersetCard] at hS
        rw [hS.2]; simp
    have e1 : ∑ S ∈ powersetCard 1 (univ : Finset (Fin k)), x ^ S.card * (1:ℝ) ^ (k - S.card) = k * x := by
      rw [sum_congr rfl (g := fun _ => x)]
      · simp
      · intro S hS
        rw [mem_powersetCard] at hS
        rw [hS.2]; simp
    rw [e0, e1]
  have hpow : (x + 1) ^ k = (1 + x) ^ k := by rw [add_comm]
  rw [hpow] at hall
  simp only [one_pow, mul_one] at hall hc
  linarith

/-- Second-order part: `|∑_{|S| ≥ 2} eθ(φ G_S)| ≤ √(varU φ) √((1+x)^k - 1 - kx)`. -/
theorem high_bound [Nonempty L] (μ0 : L × Fin 2 → ℝ) {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    |∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), eθ (fun w => φ w * ∏ i ∈ S, gDen μ0 (w i))| ≤
      Real.sqrt (varU φ) *
        Real.sqrt ((1 + eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) ^ k - 1 -
          k * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) := by
  -- Step 1: the sum equals `eθ ((φ - eθ φ) H)` with `H = ∑_{|S| ≥ 2} G_S`.
  have step1 : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
      eθ (fun w => φ w * ∏ i ∈ S, gDen μ0 (w i)) =
      eθ (fun w => (φ w - eθ φ) *
        ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), ∏ i ∈ S, gDen μ0 (w i)) := by
    simp_rw [Finset.mul_sum]
    rw [eθ_sum_fun_aux]
    refine sum_congr rfl fun S hS => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp (by have := (mem_filter.mp hS).2; omega)
    rw [eθ_sub_mul_aux φ (fun w => ∏ i ∈ S, gDen μ0 (w i)) (eθ φ), eθ_G μ0 S hSne]
    ring
  -- Step 2: the second moment of `H` is `∑_{|S| ≥ 2} x^{|S|}`.
  have step2 : eθ (fun w : Fin k → L × (Fin 2 → Bool) => (∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
        ∏ i ∈ S, gDen μ0 (w i)) ^ 2) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
        eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) ^ S.card := by
    have hsq : (fun w : Fin k → L × (Fin 2 → Bool) => (∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
        ∏ i ∈ S, gDen μ0 (w i)) ^ 2) =
        fun w => ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
          ∑ T ∈ univ.filter (fun T : Finset (Fin k) => 2 ≤ T.card),
            (∏ i ∈ S, gDen μ0 (w i)) * ∏ i ∈ T, gDen μ0 (w i) := by
      funext w
      rw [sq, sum_mul_sum]
    rw [hsq, eθ_sum_fun_aux]
    refine sum_congr rfl fun S hS => ?_
    rw [eθ_sum_fun_aux]
    rw [sum_congr rfl fun T _ => eθ_G_mul_G μ0 S T, sum_ite_eq]
    simp [hS]
  -- Step 3: Cauchy-Schwarz and the variance identity.
  have hvar : eθ (fun θ => (φ θ - eθ φ) ^ 2) = varU φ := by
    rw [eθ_sq_sub_aux]
    unfold varU
    ring
  have cs := eθ_cs_aux (fun θ => φ θ - eθ φ)
    (fun w => ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), ∏ i ∈ S, gDen μ0 (w i))
  rw [hvar, step2] at cs
  rw [step1, ← sum_pow_card_ge_two (eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) k]
  exact cs

/-- Linear bound: if `k x ≤ 1` then `|∑_{|S| ≥ 2} eθ(φ G_S)| ≤ √(varU φ) · k x`. -/
theorem high_bound_lin [Nonempty L] (μ0 : L × Fin 2 → ℝ) {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ)
    (hkx : (k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) ≤ 1) :
    |∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), eθ (fun w => φ w * ∏ i ∈ S, gDen μ0 (w i))| ≤
      Real.sqrt (varU φ) * ((k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) := by
  have h := high_bound μ0 φ
  have hx0 : 0 ≤ eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) :=
    eθ_nonneg_aux _ fun z => sq_nonneg _
  have hk0 : 0 ≤ (k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) :=
    mul_nonneg (Nat.cast_nonneg k) hx0
  have hb := binom_tail_le hx0 hkx
  have hs : Real.sqrt ((1 + eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) ^ k - 1 -
      k * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) ≤
      (k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2) := by
    calc _ ≤ Real.sqrt (((k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen μ0 z ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hb
      _ = _ := Real.sqrt_sq hk0
  exact le_trans h (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))

end GwExponent.Algebra

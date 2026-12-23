-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQKOrth

/-!
# k-sample queries: the first-order part (package `SQKFirst`)

Source: SQ.md sect. 2.2, proof of Corollary 2.3: "The |S| = 1 part equals E_{D_0}[ψ g_θ] = Δ_θ(P_ψ) with
ψ(z) = ∑_s φ^{={s}}(z), ‖ψ‖² ≤ k ∑_s ‖φ^{={s}}‖² ≤ k p₀(1-p₀)". Here `ψ = firstOrder φ = ∑_i sqSlice i φ`
(the constant `k p₀` does not change shifts or variances).

Statements (`Z = L × (Fin 2 → Bool)`, `L` non-empty).
* `first_eq`: `∑_{|S| = 1} eθ(φ G_S) = uMean μ₀ ψ - uMean 0 ψ`.
* `eθ_slice`: `eθ_Z (sqSlice i φ) = eθ φ`.
* `sum_varU_slice_le` (Bessel): `∑_i varU_Z (sqSlice i φ) ≤ varU φ`.
* `varU_firstOrder_le`: `varU_Z ψ ≤ k · varU φ`.

Proof plan.
* `first_eq`: the sets with `|S| = 1` are the singletons (`Finset.card_eq_one`; reindex by
  `Finset.sum_map`/`Finset.sum_bij` with `i ↦ {i}`); `∏_{j∈{i}} g(w j) = g(w i)`; `eθ_split` gives
  `eθ(φ g(w_i)) = eθ_Z(g · sqSlice i φ)`; sum over `i` (`Finset.mul_sum`, linearity of `eθ`). Right side:
  `uMean_eq_eθ` at `μ₀` and `uMean_zero_eq`, difference `eθ_Z(ψ g)`.
* `eθ_slice`: `eθ_split` with `u = 1`, read backwards: `eθ φ = eθ (φ · 1) = eθ_Z (sqSlice i φ)`.
* `sum_varU_slice_le`: put `p₀ = eθ φ`, `c_i(w) = sqSlice i φ (w i) - p₀` on `Fin k → Z`. Facts:
  (a) `eθ (c_i²) = varU (sqSlice i φ)` (`eθ_split` with `F = 1`, `u = (sqSlice - p₀)²`, `eθ_slice`);
  (b) `eθ ((φ - p₀) c_i) = varU (sqSlice i φ)` (`eθ_split` with `F = φ - p₀`, `u = sqSlice i φ - p₀`);
  (c) `eθ (c_i c_j) = 0` for `i ≠ j`: by `eθ_split` at `i` the inner average of `c_j` over the other coordinates
  is `eθ_Z (sqSlice j φ) - p₀ = 0` (second `eθ_split` at `j` inside, or a direct reindexing with
  `Equiv.funSplitAt` twice). Then `0 ≤ eθ ((φ - p₀ - ∑ c_i)²) = varU φ - 2 ∑ varU sqSlice + ∑ varU sqSlice`
  (expand, `Finset.sum_mul_sum`, (a)-(c)). This is the hardest package of the k-sample part.
* `varU_firstOrder_le`: `ψ - eθ ψ = ∑_i (sqSlice i φ - p₀)` (`eθ_slice`); `(∑_i u_i)² ≤ k ∑ u_i²`
  (`sq_sum_le_card_mul_sum_sq`), average, `sum_varU_slice_le`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L : Type*} [Fintype L]

/-! ### Uniform-expectation helpers (private) -/

/-- Uniform expectation of a constant on a non-empty type. -/
private lemma fo_eθ_const {Θ : Type*} [Fintype Θ] [Nonempty Θ] (c : ℝ) :
    eθ (fun _ : Θ => c) = c := by
  have hc : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [eθ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c hc]

/-- Uniform expectation is additive. -/
private lemma fo_eθ_add {Θ : Type*} [Fintype Θ] (f g : Θ → ℝ) :
    eθ (fun θ => f θ + g θ) = eθ f + eθ g := by
  simp only [eθ]
  rw [← add_div, Finset.sum_add_distrib]

/-- Uniform expectation is subtractive. -/
private lemma fo_eθ_sub {Θ : Type*} [Fintype Θ] (f g : Θ → ℝ) :
    eθ (fun θ => f θ - g θ) = eθ f - eθ g := by
  simp only [eθ]
  rw [← sub_div, Finset.sum_sub_distrib]

/-- Uniform expectation commutes with a constant factor. -/
private lemma fo_eθ_mul {Θ : Type*} [Fintype Θ] (c : ℝ) (f : Θ → ℝ) :
    eθ (fun θ => c * f θ) = c * eθ f := by
  simp only [eθ]
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation of a finite sum. -/
private lemma fo_eθ_sum {Θ ι : Type*} [Fintype Θ] (s : Finset ι) (g : ι → Θ → ℝ) :
    eθ (fun θ => ∑ i ∈ s, g i θ) = ∑ i ∈ s, eθ (g i) := by
  simp only [eθ]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Uniform expectation is monotone. -/
private lemma fo_eθ_mono {Θ : Type*} [Fintype Θ] {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) :
    eθ f ≤ eθ g := by
  simp only [eθ]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform mean of the squared deviation is the uniform variance. -/
private lemma fo_eθ_dev_sq {Θ : Type*} [Fintype Θ] [Nonempty Θ] (f : Θ → ℝ) :
    eθ (fun θ => (f θ - eθ f) ^ 2) = varU f := by
  have h : (fun θ => (f θ - eθ f) ^ 2) = fun θ => (f θ ^ 2 - 2 * eθ f * f θ) + (eθ f) ^ 2 := by
    funext θ
    ring
  rw [h, fo_eθ_add, fo_eθ_sub, fo_eθ_mul, fo_eθ_const]
  unfold varU
  ring

/-- A product of functions of two different coordinates of a product has uniform mean the product of means. -/
private lemma fo_eθ_two_coord {Z : Type*} [Fintype Z] [Nonempty Z] {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (f g : Z → ℝ) :
    eθ (fun w : Fin k → Z => f (w i) * g (w j)) = eθ f * eθ g := by
  let h : Fin k → (Z → ℝ) := fun m => if m = i then f else if m = j then g else fun _ => 1
  have hp : ∀ w : Fin k → Z, f (w i) * g (w j) = ∏ m, h m (w m) := by
    intro w
    rw [Fintype.prod_eq_mul i j hij]
    · simp [h, Ne.symm hij]
    · intro x hx
      simp [h, hx.1, hx.2]
  rw [show (fun w : Fin k → Z => f (w i) * g (w j)) = fun w => ∏ m, h m (w m) from funext hp,
    eθ_prod_coord]
  rw [Fintype.prod_eq_mul i j hij]
  · simp [h, Ne.symm hij]
  · intro x hx
    simp [h, hx.1, hx.2, fo_eθ_const]

/-! ### Dependence on the first sqSlice -/

theorem first_eq [Nonempty L] (μ0 : L × Fin 2 → ℝ) {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 1), eθ (fun w => φ w * ∏ i ∈ S, gDen μ0 (w i)) =
      uMean μ0 (firstOrder φ) - uMean 0 (firstOrder φ) := by
  have hset : univ.filter (fun S : Finset (Fin k) => S.card = 1) =
      univ.image (fun i => ({i} : Finset (Fin k))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.card_eq_one]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  rw [hset, Finset.sum_image]
  swap
  · intro a _ b _ h
    exact Finset.singleton_inj.mp h
  have hterm : ∀ i : Fin k,
      eθ (fun w : Fin k → L × (Fin 2 → Bool) => φ w * ∏ j ∈ ({i} : Finset (Fin k)), gDen μ0 (w j))
        = eθ (fun z : L × (Fin 2 → Bool) => sqSlice i φ z * gDen μ0 z) := by
    intro i
    simp only [Finset.prod_singleton]
    rw [eθ_split i φ (gDen μ0)]
    congr 1
    funext z
    simp only [sqSlice]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsum : ∑ i : Fin k, eθ (fun z : L × (Fin 2 → Bool) => sqSlice i φ z * gDen μ0 z)
      = eθ (fun z : L × (Fin 2 → Bool) => firstOrder φ z.1 z.2 * gDen μ0 z) := by
    rw [← fo_eθ_sum]
    congr 1
    funext z
    simp only [firstOrder, Finset.sum_mul, Prod.mk.eta]
  rw [hsum, uMean_eq_eθ, uMean_zero_eq, ← fo_eθ_sub]
  congr 1
  funext z
  ring

theorem eθ_slice {k : ℕ} (i : Fin k) (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    eθ (sqSlice i φ) = eθ φ := by
  have h := eθ_split i φ (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul] at h
  exact h.symm

/-- The squared deviation of one sqSlice, averaged over the `k`-tuple. -/
private lemma fo_eθ_sq_slice [Nonempty L] {k : ℕ} (i : Fin k) (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    eθ (fun w : Fin k → L × (Fin 2 → Bool) => (sqSlice i φ (w i) - eθ φ) ^ 2) = varU (sqSlice i φ) := by
  have h := eθ_split i (fun _ : Fin k → L × (Fin 2 → Bool) => (1 : ℝ))
    (fun z => (sqSlice i φ z - eθ φ) ^ 2)
  simp only [one_mul, mul_one, fo_eθ_const] at h
  rw [h, ← eθ_slice i φ]
  exact fo_eθ_dev_sq (sqSlice i φ)

/-- The product of the centred first sqSlice with the centred function, averaged, is the sqSlice variance. -/
private lemma fo_eθ_mul_slice [Nonempty L] {k : ℕ} (i : Fin k)
    (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    eθ (fun w : Fin k → L × (Fin 2 → Bool) => (φ w - eθ φ) * (sqSlice i φ (w i) - eθ φ)) =
      varU (sqSlice i φ) := by
  have hin : ∀ z : L × (Fin 2 → Bool),
      eθ (fun r : {j // j ≠ i} → L × (Fin 2 → Bool) =>
        φ ((Equiv.funSplitAt i (L × (Fin 2 → Bool))).symm (z, r)) - eθ φ) = sqSlice i φ z - eθ φ := by
    intro z
    rw [fo_eθ_sub, fo_eθ_const]
    rfl
  have h := eθ_split i (fun w => φ w - eθ φ) (fun z => sqSlice i φ z - eθ φ)
  simp only [hin] at h
  rw [h, ← eθ_slice i φ]
  have h2 := fo_eθ_dev_sq (sqSlice i φ)
  simp only [sq] at h2
  exact h2

/-- Two different slices are uncorrelated (centred). -/
private lemma fo_eθ_cross [Nonempty L] {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    eθ (fun w : Fin k → L × (Fin 2 → Bool) => (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ)) = 0 := by
  have hz : ∀ m : Fin k, eθ (fun z : L × (Fin 2 → Bool) => sqSlice m φ z - eθ φ) = 0 := by
    intro m
    rw [fo_eθ_sub, fo_eθ_const, eθ_slice m φ, sub_self]
  have h : eθ (fun w : Fin k → L × (Fin 2 → Bool) => (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ))
      = eθ (fun z : L × (Fin 2 → Bool) => sqSlice i φ z - eθ φ) *
        eθ (fun z : L × (Fin 2 → Bool) => sqSlice j φ z - eθ φ) :=
    fo_eθ_two_coord (f := fun z => sqSlice i φ z - eθ φ) (g := fun z => sqSlice j φ z - eθ φ) i j hij
  rw [h, hz i, hz j, zero_mul]

theorem sum_varU_slice_le [Nonempty L] {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    ∑ i, varU (sqSlice i φ) ≤ varU φ := by
  have key : ∀ w : Fin k → L × (Fin 2 → Bool),
      (φ w - eθ φ - ∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2 =
        (φ w - eθ φ) ^ 2 - 2 * ∑ i, (φ w - eθ φ) * (sqSlice i φ (w i) - eθ φ) +
          ∑ i, ∑ j, (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ) := by
    intro w
    have h1 : (∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2 =
        ∑ i, ∑ j, (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ) := by
      rw [sq, Finset.sum_mul_sum]
    have h2 : (φ w - eθ φ) * ∑ i, (sqSlice i φ (w i) - eθ φ) =
        ∑ i, (φ w - eθ φ) * (sqSlice i φ (w i) - eθ φ) := by
      rw [Finset.mul_sum]
    calc (φ w - eθ φ - ∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2
        = (φ w - eθ φ) ^ 2 - 2 * ((φ w - eθ φ) * ∑ i, (sqSlice i φ (w i) - eθ φ))
            + (∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  have hnn : 0 ≤ eθ (fun w : Fin k → L × (Fin 2 → Bool) =>
      (φ w - eθ φ - ∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2) := by
    simp only [eθ]
    exact div_nonneg (Finset.sum_nonneg fun w _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hexp : eθ (fun w : Fin k → L × (Fin 2 → Bool) =>
      (φ w - eθ φ - ∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2) = varU φ - ∑ i, varU (sqSlice i φ) := by
    have hA : eθ (fun w : Fin k → L × (Fin 2 → Bool) => (φ w - eθ φ) ^ 2) = varU φ :=
      fo_eθ_dev_sq φ
    have hC : ∀ i j : Fin k,
        eθ (fun w : Fin k → L × (Fin 2 → Bool) => (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ))
          = if i = j then varU (sqSlice i φ) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, ← fo_eθ_sq_slice i φ]
        congr 1
        funext w
        ring
      · rw [if_neg hij, fo_eθ_cross i j hij φ]
    rw [show (fun w : Fin k → L × (Fin 2 → Bool) =>
        (φ w - eθ φ - ∑ i, (sqSlice i φ (w i) - eθ φ)) ^ 2) =
        fun w => ((φ w - eθ φ) ^ 2 - 2 * ∑ i, (φ w - eθ φ) * (sqSlice i φ (w i) - eθ φ)) +
          ∑ i, ∑ j, (sqSlice i φ (w i) - eθ φ) * (sqSlice j φ (w j) - eθ φ) from funext key]
    simp only [fo_eθ_add, fo_eθ_sub, fo_eθ_mul, fo_eθ_sum, hA, fo_eθ_mul_slice, hC]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp] at hnn
  linarith

theorem varU_firstOrder_le [Nonempty L] {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    varU (fun z : L × (Fin 2 → Bool) => firstOrder φ z.1 z.2) ≤ k * varU φ := by
  have hfun : (fun z : L × (Fin 2 → Bool) => firstOrder φ z.1 z.2) =
      fun z => ∑ i, sqSlice i φ z := rfl
  have hmean : eθ (fun z : L × (Fin 2 → Bool) => ∑ i, sqSlice i φ z) = k * eθ φ := by
    rw [fo_eθ_sum]
    simp [eθ_slice]
  have hdev : eθ (fun z : L × (Fin 2 → Bool) =>
      (∑ i, sqSlice i φ z - eθ (fun z : L × (Fin 2 → Bool) => ∑ i, sqSlice i φ z)) ^ 2)
      = varU (fun z : L × (Fin 2 → Bool) => ∑ i, sqSlice i φ z) :=
    fo_eθ_dev_sq _
  rw [hfun, ← hdev, hmean]
  have hpt : ∀ z : L × (Fin 2 → Bool),
      (∑ i, sqSlice i φ z - (k : ℝ) * eθ φ) ^ 2 = (∑ i, (sqSlice i φ z - eθ φ)) ^ 2 := by
    intro z
    simp [Finset.sum_sub_distrib]
  have hle : ∀ z : L × (Fin 2 → Bool),
      (∑ i, (sqSlice i φ z - eθ φ)) ^ 2 ≤ (k : ℝ) * ∑ i, (sqSlice i φ z - eθ φ) ^ 2 := by
    intro z
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => sqSlice i φ z - eθ φ)
    simpa using h
  have hdevi : ∀ i : Fin k,
      eθ (fun z : L × (Fin 2 → Bool) => (sqSlice i φ z - eθ φ) ^ 2) = varU (sqSlice i φ) := by
    intro i
    have h := fo_eθ_dev_sq (sqSlice i φ)
    rw [eθ_slice i φ] at h
    exact h
  calc eθ (fun z : L × (Fin 2 → Bool) => (∑ i, sqSlice i φ z - (k : ℝ) * eθ φ) ^ 2)
      = eθ (fun z : L × (Fin 2 → Bool) => (∑ i, (sqSlice i φ z - eθ φ)) ^ 2) := by
        congr 1
        funext z
        exact hpt z
    _ ≤ eθ (fun z : L × (Fin 2 → Bool) => (k : ℝ) * ∑ i, (sqSlice i φ z - eθ φ) ^ 2) :=
        fo_eθ_mono hle
    _ = (k : ℝ) * ∑ i, varU (sqSlice i φ) := by
        rw [fo_eθ_mul, fo_eθ_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hdevi i
    _ ≤ (k : ℝ) * varU φ := mul_le_mul_of_nonneg_left (sum_varU_slice_le φ) (Nat.cast_nonneg _)

end GwExponent.Algebra

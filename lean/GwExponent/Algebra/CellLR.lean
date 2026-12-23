-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Likelihood ratio of a row block (package `CellLR`)

Source: CELL.md Thm 5.1 proof (`E_θ F = E₀[L_B F]`, `L_B = ∏_c L_{D_c}`, `E₀ L_B² = ∏_{j∈B}(1 + μ_j²)`) and
Thm 6.1 proof (`1 + x ≤ eˣ`).

* `cell_expect_dep`: for `F` reading only `B`, `E_μ F = E₀[blockLR μ B · F]` (no condition on `μ`).
* `cell_blockLR_cells`: `blockLR μ B = ∏_c blockLR μ (cellSet B col c)`; `cell_blockLR_dep`: each factor reads only its cell.
* `cell_expect_blockLR_sq`: `E₀ (blockLR μ B)² = ∏_{j∈B} (1 + μ_j²)`.
* `cell_prod_le_exp`: `∏_{j∈B} (1 + μ_j²) ≤ exp (Σ_{j∈B} μ_j²)`.

Proof plan. `cell_expect_dep`: `prodLaw μ x = nullLaw x * blockLR μ B x * blockLR μ Bᶜ x` (unfold, `Finset.prod_mul_distrib`,
`Finset.prod_filter_mul_prod_filter_not`), then sum the factor `blockLR μ Bᶜ` out: group `x` by its restriction to `B`
(use `cell_expect_split`-style pairing, or `Fintype.sum_equiv` with `(ι → Bool) ≃ ({j // j ∈ B} → Bool) × ({j // j ∉ B} → Bool)`
(`Equiv.piEquivPiSubtypeProd`), `Finset.sum_mul_sum`, and `Σ_y ∏_{j∉B} (1 + μ_j sgn y_j)/2 = 1`, `Finset.prod_univ_sum`).
`cell_blockLR_cells`: `Finset.prod_fiberwise` (`B` split by `col`). `cell_expect_blockLR_sq`: product over coordinates of
`E₀ (1 + μ sgn x)² = 1 + μ²` (`sgn_sq`, `Finset.prod_univ_sum` over `Bool`; compare WeakBlock's `sum_prod_bool`).
`cell_prod_le_exp`: `Real.add_one_le_exp`, `Finset.prod_le_prod`, `Real.exp_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Helper lemmas -/

/-- A product over `B` is a product over all coordinates with factor `1` off `B`. -/
private lemma prod_mem_eq_ite (B : Finset ι) (f : ι → ℝ) :
    ∏ j ∈ B, f j = ∏ j, if j ∈ B then f j else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Splitting a product over all coordinates into the part on `B` and the part off `B`. -/
private lemma prod_eq_split (B : Finset ι) (a : ι → ℝ) :
    ∏ j, a j = (∏ j, if j ∈ B then (1 : ℝ) else a j) * ∏ j, if j ∈ B then a j else 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The two signs of a fair coordinate with mean `m` have weights summing to one. -/
private lemma half_sum_sgn (m : ℝ) : (1 + m * sgn true) / 2 + (1 + m * sgn false) / 2 = 1 := by
  simp [sgn] <;> ring

/-- Off `B` the weight product `∏_j (if j ∈ B then 1 else φ j (x j))` is a product over the subtype `{j // j ∉ B}`. -/
private lemma prod_outside (B : Finset ι) (φ : ι → Bool → ℝ) (x : ι → Bool) :
    ∏ j, (if j ∈ B then (1 : ℝ) else φ j (x j)) = ∏ j : {j // j ∉ B}, φ j.1 (x j.1) := by
  simp only [← dite_eq_ite]
  rw [Fintype.prod_dite]
  simp

/-- Weights on a finite type with total mass one per coordinate have total mass one on the cube. -/
private lemma sum_cube_prod_one {S : Type*} [Fintype S] [DecidableEq S] (φ : S → Bool → ℝ)
    (hφ : ∀ s, φ s true + φ s false = 1) :
    ∑ c : S → Bool, ∏ s, φ s (c s) = 1 := by
  rw [← Fintype.prod_sum (fun s b => φ s b)]
  exact Finset.prod_eq_one fun s _ => by rw [Fintype.sum_bool]; exact hφ s

/-- For a function `G` reading only `B`, the sum against a product of weights off `B` does not depend on the
weights: it is the sum of `G` over the inputs that are zero off `B`. -/
private lemma sum_out_eq (B : Finset ι) (φ : ι → Bool → ℝ) (hφ : ∀ j, φ j true + φ j false = 1)
    (G : (ι → Bool) → ℝ) (hG : CellDep B G) :
    ∑ x, (∏ j, if j ∈ B then (1 : ℝ) else φ j (x j)) * G x =
      ∑ a : {j // j ∈ B} → Bool, G (fun j => if h : j ∈ B then a ⟨j, h⟩ else false) := by
  set e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ B) (fun _ : ι => Bool) with he
  have hsplit : ∀ F : (ι → Bool) → ℝ,
      ∑ x, F x = ∑ a : {j // j ∈ B} → Bool, ∑ c : {j // j ∉ B} → Bool, F (e.symm (a, c)) := by
    intro F
    calc ∑ x, F x = ∑ p : ({j // j ∈ B} → Bool) × ({j // j ∉ B} → Bool), F (e.symm p) :=
          (Equiv.sum_comp e.symm F).symm
      _ = _ := Fintype.sum_prod_type _
  rw [hsplit]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hG' : ∀ c : {j // j ∉ B} → Bool,
      G (e.symm (a, c)) = G (fun j => if h : j ∈ B then a ⟨j, h⟩ else false) := by
    intro c
    refine hG _ _ fun j hj => ?_
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  have hφc : ∀ c : {j // j ∉ B} → Bool,
      (∏ j, if j ∈ B then (1 : ℝ) else φ j (e.symm (a, c) j)) = ∏ j : {j // j ∉ B}, φ j.1 (c j) := by
    intro c
    rw [prod_outside B (fun j b => φ j b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have hone := sum_cube_prod_one (fun j : {j // j ∉ B} => φ j.1) (fun j => hφ j.1)
  calc ∑ c : {j // j ∉ B} → Bool, (∏ j, if j ∈ B then (1 : ℝ) else φ j (e.symm (a, c) j)) * G (e.symm (a, c))
      = ∑ c : {j // j ∉ B} → Bool, (∏ j : {j // j ∉ B}, φ j.1 (c j)) *
          G (fun j => if h : j ∈ B then a ⟨j, h⟩ else false) :=
        Finset.sum_congr rfl fun c _ => by rw [hφc c, hG' c]
    _ = G (fun j => if h : j ∈ B then a ⟨j, h⟩ else false) := by
        rw [← Finset.sum_mul, hone, one_mul]


/-- Per-coordinate split of the likelihood ratio: `nullLaw x * blockLR μ B x` is the weight `1/2` on every
coordinate times `(1 + μ_j sgn x_j)` on `B`. -/
private lemma nullLaw_mul_blockLR_split (B : Finset ι) (μ : ι → ℝ) (x : ι → Bool) :
    nullLaw x * blockLR μ B x =
      (∏ j, if j ∈ B then (1 : ℝ) else 1 / 2) * ∏ j, if j ∈ B then (1 + μ j * sgn (x j)) / 2 else 1 := by
  unfold nullLaw prodLaw blockLR
  beta_reduce
  rw [prod_mem_eq_ite B, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Expectation of a function reading only `B` under the product law, as a null expectation. -/
theorem cell_expect_dep (B : Finset ι) (μ : ι → ℝ) (F : (ι → Bool) → ℝ) (hF : CellDep B F) :
    expect (prodLaw μ) F = expect nullLaw (fun x => blockLR μ B x * F x) := by
  have hGd : CellDep B (fun x => (∏ j, if j ∈ B then (1 + μ j * sgn (x j)) / 2 else 1) * F x) := by
    intro x y hxy
    have hp : (∏ j, if j ∈ B then (1 + μ j * sgn (x j)) / 2 else 1) =
        ∏ j, if j ∈ B then (1 + μ j * sgn (y j)) / 2 else 1 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ B
      · simp [hj, hxy j hj]
      · simp [hj]
    dsimp only
    rw [hp, hF x y hxy]
  have hL := sum_out_eq B (fun j b => (1 + μ j * sgn b) / 2) (fun j => half_sum_sgn (μ j)) _ hGd
  have hR := sum_out_eq B (fun _ _ => (1 : ℝ) / 2) (fun _ => by norm_num) _ hGd
  dsimp only at hL hR
  have key1 : ∀ x : ι → Bool, prodLaw μ x * F x =
      (∏ j, if j ∈ B then (1 : ℝ) else (1 + μ j * sgn (x j)) / 2) *
        ((∏ j, if j ∈ B then (1 + μ j * sgn (x j)) / 2 else 1) * F x) := by
    intro x
    unfold prodLaw
    rw [prod_eq_split B (fun j => (1 + μ j * sgn (x j)) / 2)]
    ring
  have key2 : ∀ x : ι → Bool, nullLaw x * (blockLR μ B x * F x) =
      (∏ j, if j ∈ B then (1 : ℝ) else 1 / 2) *
        ((∏ j, if j ∈ B then (1 + μ j * sgn (x j)) / 2 else 1) * F x) := by
    intro x
    calc nullLaw x * (blockLR μ B x * F x) = (nullLaw x * blockLR μ B x) * F x := by ring
      _ = _ := by rw [nullLaw_mul_blockLR_split B μ x]; ring
  unfold GwExponent.Streaming.expect
  simp only [key1, key2]
  exact hL.trans hR.symm

/-- The block likelihood ratio refines over the cells of `B`. -/
theorem cell_blockLR_cells (B : Finset ι) (col : ι → κ) (μ : ι → ℝ) (x : ι → Bool) :
    blockLR μ B x = ∏ c, blockLR μ (cellSet B col c) x := by
  unfold blockLR cellSet
  rw [Finset.prod_fiberwise B col]

/-- Each cell factor of the block likelihood ratio reads only its cell. -/
theorem cell_blockLR_dep (B : Finset ι) (col : ι → κ) (μ : ι → ℝ) (c : κ) :
    CellDep (cellSet B col c) (blockLR μ (cellSet B col c)) := by
  intro x y hxy
  unfold blockLR
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hxy j hj]

/-- Second null moment of the block likelihood ratio: `∏_{j∈B} (1 + μ_j²)`. -/
theorem cell_expect_blockLR_sq (B : Finset ι) (μ : ι → ℝ) :
    expect nullLaw (fun x => blockLR μ B x ^ 2) = ∏ j ∈ B, (1 + μ j ^ 2) := by
  have h1 : ∀ x : ι → Bool, nullLaw x * blockLR μ B x ^ 2 =
      ∏ j, (if j ∈ B then (1 + μ j * sgn (x j)) ^ 2 else 1) / 2 := by
    intro x
    unfold nullLaw prodLaw blockLR
    beta_reduce
    rw [← Finset.prod_pow, prod_mem_eq_ite B, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h2 : ∀ j, ∑ b : Bool, (if j ∈ B then (1 + μ j * sgn b) ^ 2 else 1) / 2 =
      if j ∈ B then 1 + μ j ^ 2 else 1 := by
    intro j
    by_cases hj : j ∈ B
    · simp [hj, sgn] <;> ring
    · simp [hj]
  simp only [GwExponent.Streaming.expect]
  calc ∑ x, nullLaw x * blockLR μ B x ^ 2
      = ∑ x : ι → Bool, ∏ j, (if j ∈ B then (1 + μ j * sgn (x j)) ^ 2 else 1) / 2 :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∏ j, ∑ b : Bool, (if j ∈ B then (1 + μ j * sgn b) ^ 2 else 1) / 2 :=
        (Fintype.prod_sum (fun j b => (if j ∈ B then (1 + μ j * sgn b) ^ 2 else 1) / 2)).symm
    _ = ∏ j, (if j ∈ B then 1 + μ j ^ 2 else 1) := Finset.prod_congr rfl fun j _ => h2 j
    _ = ∏ j ∈ B, (1 + μ j ^ 2) := (prod_mem_eq_ite B _).symm

/-- The product `∏_{j∈B} (1 + μ_j²)` is at most `exp (∑_{j∈B} μ_j²)`. -/
theorem cell_prod_le_exp (B : Finset ι) (μ : ι → ℝ) :
    ∏ j ∈ B, (1 + μ j ^ 2) ≤ Real.exp (∑ j ∈ B, μ j ^ 2) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  linarith [Real.add_one_le_exp (μ j ^ 2)]

end GwExponent.Algebra

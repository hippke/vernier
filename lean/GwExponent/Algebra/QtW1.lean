-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtDefs
import GwExponent.Algebra.ValWalshOrth

/-!
# Lemma W1: Walsh coefficients of the sign Hankel determinant (part `Qt`)

Source: SIGNDET.md Lemma W1 and sect. 5 item 1 (`walsh_det_hankel`): `c_S = ∑_(σ : odd(σ) = S) sgn(σ)`.

## Step 1 (`qt_sgn_sq`, `qt_prod_sq_one`)
Source: SIGNDET.md Lemma W1, proof ("on the cube x_l^a = x_l^(a mod 2)").

Statement `qt_prod_sq_one`: for `g : α → β` (finite types) and `f : β → ℝ` with `f l ^ 2 = 1`,
`∏ a, f (g a) = ∏ l ∈ univ.filter (fun l => Odd #{a | g a = l}), f l`.

Plan. `Finset.prod_fiberwise` (or `Finset.prod_comp`): `∏ a, f (g a) = ∏ l, f l ^ #{a | g a = l}`
(`Finset.prod_const` on each fibre). For each `l`: `f l ^ n = if Odd n then f l else 1` (`Nat.even_or_odd'`: `n = 2t` or
`2t + 1`; `pow_mul`, `pow_succ`, `hf l`, `one_pow`; `Nat.not_odd_iff_even`). Then `Finset.prod_ite`, `Finset.prod_const_one`,
`mul_one` and `Finset.prod_filter`.
`qt_sgn_sq`: `sgn b ^ 2 = 1` by `cases b <;> simp [sgn]` (also with `norm_num`).

## Step 2 (`qt_det_signHankel_eq`)
Source: SIGNDET.md Lemma W1: `det H(x) = ∑_σ sgn(σ) x_(odd(σ))` on the cube.

Plan. `Matrix.det_apply`: `det M = ∑ σ, Equiv.Perm.sign σ • ∏ i, M (σ i) i`; the `ℤˣ`-smul becomes `(sign σ : ℝ) * _`
(`Units.smul_def`, `zsmul_eq_mul`, `Int.cast_...`; `simp [Units.smul_def]`). For each `σ`, `M (σ i) i = sgn (x (qtHankIdx d (σ i) i))`
(`Matrix.of_apply`) and `qtHankIdx d (σ i) i = qtHankIdx d i (σ i)` (`Fin.ext`, `Nat.add_comm`). Then `qt_prod_sq_one`
with `g a = qtHankIdx d a (σ a)`, `f l = sgn (x l)`, `qt_sgn_sq`; the right side is `chi (qtOddSet d σ) x` by `rfl`
(unfold `chi`, `qtOddSet`).

## Step 3 (`qt_walsh_det_signHankel`)
Plan. Rewrite the function by `funext` with `qt_det_signHankel_eq`; `walsh_sum`, then `walsh_smul` on each summand,
`walsh_chi` (all from `ValWalshOrth`, proved): `∑ σ, sign σ * (if S = qtOddSet d σ then 1 else 0)`; `mul_ite`, `mul_one`,
`mul_zero`, `Finset.sum_ite`, `Finset.sum_const_zero`, `add_zero`, `Finset.sum_filter`, and `eq_comm` inside the filter
(`Finset.filter_congr`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra


/-- `sgn b ^ 2 = 1`: the sign of a bit is `±1`. -/
theorem qt_sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

/-- A power of a real `f` with `f ^ 2 = 1` is `f` for odd exponents and `1` for even ones. -/
private lemma qt_pow_sq_one (f : ℝ) (hf : f ^ 2 = 1) (n : ℕ) :
    f ^ n = if Odd n then f else 1 := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [pow_mul, hf, one_pow, if_neg (Nat.not_odd_iff_even.mpr (even_two_mul t))]
  · rw [pow_succ, pow_mul, hf, one_pow, one_mul, if_pos (odd_two_mul_add_one t)]

/-- Product over a cube coordinate map with `±1`-valued factors: the product collapses to the
odd-fibre labels (the cube identity `x_l^a = x_l^(a mod 2)`). -/
theorem qt_prod_sq_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) (f : β → ℝ)
    (hf : ∀ l, f l ^ 2 = 1) :
    ∏ a, f (g a) = ∏ l ∈ Finset.univ.filter (fun l => Odd (Finset.univ.filter fun a => g a = l).card), f l := by
  have h1 : ∏ a, f (g a) = ∏ l, f l ^ (Finset.univ.filter fun a => g a = l).card := by
    rw [← Finset.prod_fiberwise Finset.univ g (fun a => f (g a))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.prod_const]
  rw [h1, Finset.prod_filter]
  exact Finset.prod_congr rfl fun l _ => qt_pow_sq_one (f l) (hf l) _

theorem qt_det_signHankel_eq (d : ℕ) (x : Fin (2 * d - 1) → Bool) :
    (qtSignHankel d x).det = ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * chi (qtOddSet d σ) x := by
  have hc : ∀ a b : Fin d, qtHankIdx d a b = qtHankIdx d b a := fun a b => Fin.ext (Nat.add_comm _ _)
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i, qtSignHankel d x (σ i) i = ∏ l ∈ qtOddSet d σ, sgn (x l) := by
    have h := qt_prod_sq_one (fun a => qtHankIdx d a (σ a)) (fun l => sgn (x l)) (fun l => qt_sgn_sq (x l))
    calc ∏ i, qtSignHankel d x (σ i) i
        = ∏ i, sgn (x (qtHankIdx d i (σ i))) :=
          Finset.prod_congr rfl fun i _ => by simp [qtSignHankel, hc (σ i) i]
      _ = ∏ l ∈ qtOddSet d σ, sgn (x l) := h
  rw [Units.smul_def, zsmul_eq_mul, hprod]
  rfl


theorem qt_walsh_det_signHankel (d : ℕ) (S : Finset (Fin (2 * d - 1))) :
    walsh (fun x => (qtSignHankel d x).det) S =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => qtOddSet d σ = S), (Equiv.Perm.sign σ : ℝ) := by
  have hf : (fun x => (qtSignHankel d x).det) =
      fun x => ∑ σ ∈ Finset.univ, (Equiv.Perm.sign σ : ℝ) * chi (qtOddSet d σ) x :=
    funext fun x => qt_det_signHankel_eq d x
  rw [hf, walsh_sum]
  simp only [walsh_smul, walsh_chi]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : qtOddSet d σ = S
  · simp [h]
  · simp [h, Ne.symm h]

end GwExponent.Algebra

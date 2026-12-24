-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbLatFin`: `bccHom` is injective; only finitely many lattice points are nearer than `0`

Statements:
* `tb_bccHom_injective`: `bccHom` is injective (its image is the BCC lattice `{k₀ ≡ k₁ ≡ k₂ mod 2}`);
* `tb_bccHom_ne_zero`: `k ≠ 0 → bccHom k ≠ 0`;
* `tb_near_finite`: for every `g`, the set `{k | sqn (g - bccHom k) ≤ sqn g}` is finite.

Proof plan.
1. `tb_bccHom_injective`: `bccHom` is an additive hom, so it suffices that `bccHom k = 0 → k = 0`
   (`injective_iff_map_eq_zero`). From `congrFun h 2`: `(k 2 : ℝ) = 0`, so `k 2 = 0` (`Int.cast_eq_zero`); then
   `congrFun h 0`: `2 * (k 0 : ℝ) = 0`, so `k 0 = 0`; same for `k 1`; `funext i; fin_cases i`. Use the simp lemmas
   `tb_bccHom_apply0/1/2`, `exact_mod_cast`.
2. `tb_bccHom_ne_zero`: from 1 and `map_zero`.
3. `tb_near_finite`: let `b = bccHom k`. `sqn (g - b) ≤ sqn g` gives `sqn b ≤ 2 ⟨b, g⟩` (expand: `tb_sqn_eq`,
   `nlinarith`/`linarith` after `ring_nf`), and by Cauchy-Schwarz-free bounds `|b i| ≤ 2 √(3 · sqn g) + ...`; simplest:
   with `M := |g 0| + |g 1| + |g 2|`, `sqn b ≤ 2 Σ |b i| |g i| ≤ 2 · (max_i |b i|) · M`, so `max_i |b i| ≤ 2 M`
   (if `max |b i| > 0`; `max_i |b i|² ≤ sqn b`). Hence `|k 2| ≤ 2M` and `|2 k_i + k 2| ≤ 2M`, so `|k i| ≤ 2M` for all
   `i`. Put `N := ⌈2M⌉₊` (as an integer) and show the set is contained in `Set.Icc (-N) N` in `Fin 3 → ℤ`
   (`Pi.le_def`), which is finite (`Set.finite_Icc` -- `Fin 3 → ℤ` is a `LocallyFiniteOrder`; alternatively
   `(Set.Icc (-N) N : Set ℤ).pi`-style finiteness `Set.Finite.pi`). Coordinate-wise bounds: work with the three
   reals `b0 b1 b2` and `nlinarith [abs_nonneg ..., sq_abs ...]`; the cleanest route is the per-coordinate bound
   `b i ^ 2 ≤ sqn b ≤ 2 Σ_j |b j| |g j| ≤ 2 (|b0|+|b1|+|b2|) M` and `(|b0|+|b1|+|b2|)² ≤ 3 sqn b`, giving
   `|b0|+|b1|+|b2| ≤ 6 M`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_bccHom_injective : Function.Injective bccHom := by
  rw [injective_iff_map_eq_zero]
  intro k h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [tb_bccHom_apply0, tb_bccHom_apply1, tb_bccHom_apply2, Pi.zero_apply] at h0 h1 h2
  have k2 : k 2 = 0 := by exact_mod_cast h2
  have k0 : k 0 = 0 := by
    have : (k 0 : ℝ) = 0 := by
      have : (k 2 : ℝ) = 0 := by exact_mod_cast k2
      linarith
    exact_mod_cast this
  have k1 : k 1 = 0 := by
    have : (k 1 : ℝ) = 0 := by
      have : (k 2 : ℝ) = 0 := by exact_mod_cast k2
      linarith
    exact_mod_cast this
  funext i
  fin_cases i <;> simpa

theorem tb_bccHom_ne_zero (k : Fin 3 → ℤ) (hk : k ≠ 0) : bccHom k ≠ 0 := by
  intro h
  apply hk
  apply tb_bccHom_injective
  rw [h, map_zero]

theorem tb_near_finite (g : Fin 3 → ℝ) : {k : Fin 3 → ℤ | sqn (g - bccHom k) ≤ sqn g}.Finite := by
  set C : ℝ := 4 * sqn g + 1 with hC
  have hsg : 0 ≤ sqn g := by rw [tb_sqn_eq]; positivity
  apply (Set.finite_Icc (-(⌈C⌉₊ : ℤ) • (1 : Fin 3 → ℤ)) ((⌈C⌉₊ : ℤ) • (1 : Fin 3 → ℤ))).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  rw [tb_sqn_eq, tb_sqn_eq] at hk
  simp only [Pi.sub_apply, tb_bccHom_apply0, tb_bccHom_apply1, tb_bccHom_apply2] at hk
  set b0 : ℝ := 2 * (k 0 : ℝ) + k 2 with hb0
  set b1 : ℝ := 2 * (k 1 : ℝ) + k 2 with hb1
  set b2 : ℝ := (k 2 : ℝ) with hb2
  have hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 ≤ 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) := by
    nlinarith [sq_nonneg (b0 - 2 * g 0), sq_nonneg (b1 - 2 * g 1), sq_nonneg (b2 - 2 * g 2)]
  rw [tb_sqn_eq] at hC
  have key : ∀ x : ℝ, x ^ 2 ≤ 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) → |x| ≤ C := by
    intro x hx
    rcases le_or_gt |x| 1 with h | h
    · rw [hC]; nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    · have : |x| ≤ |x| ^ 2 := by nlinarith
      rw [sq_abs] at this
      rw [hC]; linarith
  have c0 := key b0 (by nlinarith [sq_nonneg b1, sq_nonneg b2])
  have c1 := key b1 (by nlinarith [sq_nonneg b0, sq_nonneg b2])
  have c2 := key b2 (by nlinarith [sq_nonneg b1, sq_nonneg b0])
  have hN : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  rw [abs_le] at c0 c1 c2
  have e0 : (k 0 : ℝ) ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℝ) ≤ k 0 := by
    constructor <;> linarith [c0.1, c0.2, c2.1, c2.2]
  have e1 : (k 1 : ℝ) ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℝ) ≤ k 1 := by
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have e2 : (k 2 : ℝ) ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℝ) ≤ k 2 := by
    constructor <;> linarith [c2.1, c2.2]
  have f0 : k 0 ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℤ) ≤ k 0 := by exact_mod_cast e0
  have f1 : k 1 ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℤ) ≤ k 1 := by exact_mod_cast e1
  have f2 : k 2 ≤ ⌈C⌉₊ ∧ -(⌈C⌉₊ : ℤ) ≤ k 2 := by exact_mod_cast e2
  constructor
  · intro i; fin_cases i <;> simp [f0.2, f1.2, f2.2]
  · intro i; fin_cases i <;> simp [f0.1, f1.1, f2.1]

end GwPaper.Ct

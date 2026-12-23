-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: the GW signal family has a flat envelope (package `XpGW`)

Source: brief Xp, item 2 ("Check whether the flat-envelope hypothesis holds for `gwSignal` and prove that instance").
It holds: `gwSignal U t B D κ lam = U w` with complex samples `w_j = (√κ/(D√B)) e^{2πi λ·p(t_j)}` of constant modulus
`|w_j|² = κ/(D²B)`, and `U` is a real-linear isometry (`hU`). Hence a segment subspace made of `U`-images of vectors
supported in a sample segment `J` captures at most `|J| κ/(D²B)` of the signal energy, for EVERY source parameter
`lam` (label-independent cap), and the caps of disjoint segments sum to at most `n κ/(D²B) = ‖gwSignal‖²`.

* `xp_gw_measurable`: `gwSignal U t B D κ` is measurable in `lam` (continuous: `U` is a linear map between
  finite-dimensional spaces, `LinearMap.continuous_of_finiteDimensional`; the sample vector is continuous in `lam`
  (`continuous_pi`, `Complex.continuous_exp`, `dot3`, `cubicp` polynomial); `Continuous.measurable`).
* `xp_gw_normSq`: `‖gwSignal‖² = n κ/(D²B)`. Plan: `hU`, `‖c · e^{iφ}‖ = |c|` (`Complex.norm_exp_ofReal_mul_I`,
  `Complex.norm_real`, `norm_mul`), `Real.sq_sqrt`, `div_pow`, `Finset.sum_const`, `Finset.card_univ`.
* `xp_gw_inner_disjoint` (helper): `⟪U a, U b⟫ = 0` if `a` and `b` have disjoint supports.
  Plan: polarisation: `‖U(a+b)‖² = ∑ ‖a_j + b_j‖² = ∑ ‖a_j‖² + ∑ ‖b_j‖²` (pointwise one of the two vanishes) and
  `‖U a + U b‖² = ‖U a‖² + 2⟪U a, U b⟫ + ‖U b‖²` (`norm_add_sq_real`, `map_add`).
* `xp_gw_segEnergy`: `‖P_{V q} (gwSignal … lam)‖² ≤ |J q| κ/(D²B)` when every `v ∈ V q` is `U z` with `z`
  supported in `J q`.
  Plan: `b := stdOrthonormalBasis ℝ (V q)`; `‖P s‖² = ∑ᵢ ⟪bᵢ, s⟫²` (Parseval in `V q`,
  `OrthonormalBasis.sum_sq_norm_inner_right` + `⟪bᵢ, P s⟫ = ⟪bᵢ, s⟫`). Split the sample vector `w = w_J + w_{Jᶜ}`
  (`Finset.indicator`/`if j ∈ J q`), `s = U w_J + U w_{Jᶜ}`; `⟪bᵢ, U w_{Jᶜ}⟫ = 0` by the helper (`bᵢ = U zᵢ`,
  `zᵢ` supported in `J q`); Bessel `Orthonormal.sum_inner_products_le` for `U w_J`, and
  `‖U w_J‖² = ∑_{j ∈ J q} |w_j|² = |J q| κ/(D²B)` (`hU`, `Finset.sum_ite_mem`/`Finset.sum_filter`).
* `xp_gw_sum_card`: disjoint segments: `∑_q |J q| ≤ n` (`Finset.card_biUnion` with pairwise disjointness,
  `Finset.card_le_univ`; cast with `Nat.cast_sum`, `Nat.cast_le`).
-/

open MeasureTheory

namespace GwExponent.Algebra

open GwExponent

/-- The (constant-modulus) sample vector of the GW signal. -/
private noncomputable def gwVec {n : ℕ} (t : Fin n → ℝ) (B D κ : ℝ) (lam : ℝ × ℝ × ℝ) : Fin n → ℂ :=
  fun j => ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))

private lemma gwSignal_eq {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ)
    (lam : ℝ × ℝ × ℝ) : gwSignal U t B D κ lam = U (gwVec t B D κ lam) := rfl

/-- Every sample of the GW signal has squared modulus `κ/(D²B)`. -/
private lemma gwVec_normSq {n : ℕ} (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B)
    (hκ : 0 ≤ κ) (lam : ℝ × ℝ × ℝ) (j : Fin n) :
    ‖gwVec t B D κ lam j‖ ^ 2 = κ / (D ^ 2 * B) := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))‖ = 1 := by
    have : (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))
        = ((2 * Real.pi * dot3 lam (cubicp (t j)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  unfold gwVec
  rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt hκ, Real.sq_sqrt hB.le]

theorem xp_gw_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ) :
    Measurable (gwSignal U t B D κ) := by
  have hU : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hw : Continuous (gwVec t B D κ) := by
    unfold gwVec
    refine continuous_pi fun j => continuous_const.mul (Complex.continuous_exp.comp ?_)
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    unfold dot3 cubicp
    fun_prop
  exact (hU.comp hw).measurable

theorem xp_gw_normSq {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hκ : 0 ≤ κ) (lam : ℝ × ℝ × ℝ) :
    ‖gwSignal U t B D κ lam‖ ^ 2 = n * (κ / (D ^ 2 * B)) := by
  rw [gwSignal_eq, hU]
  simp [gwVec_normSq t hB hκ lam]

theorem xp_gw_inner_disjoint {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (a b : Fin n → ℂ) (hab : ∀ j, a j = 0 ∨ b j = 0) :
    inner ℝ (U a) (U b) = 0 := by
  have h1 : ‖U a + U b‖ ^ 2 = ‖U a‖ ^ 2 + 2 * inner ℝ (U a) (U b) + ‖U b‖ ^ 2 :=
    norm_add_sq_real _ _
  have h2 : ‖U a + U b‖ ^ 2 = ‖U a‖ ^ 2 + ‖U b‖ ^ 2 := by
    rw [← map_add, hU, hU, hU, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hab j with h | h <;> simp [h]
  linarith

theorem xp_gw_segEnergy {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hκ : 0 ≤ κ) (V : Submodule ℝ (Sp d)) (J : Finset (Fin n))
    (hJ : ∀ v ∈ V, ∃ z : Fin n → ℂ, v = U z ∧ ∀ j ∉ J, z j = 0) (lam : ℝ × ℝ × ℝ) :
    ‖V.starProjection (gwSignal U t B D κ lam)‖ ^ 2 ≤ J.card * (κ / (D ^ 2 * B)) := by
  classical
  set w := gwVec t B D κ lam with hw
  set wJ : Fin n → ℂ := fun j => if j ∈ J then w j else 0 with hwJ
  set wC : Fin n → ℂ := fun j => if j ∈ J then 0 else w j with hwC
  have hsplit : gwSignal U t B D κ lam = U wJ + U wC := by
    rw [gwSignal_eq, ← map_add]
    congr 1
    funext j
    by_cases h : j ∈ J <;> simp [hwJ, hwC, h, hw]
  set b := stdOrthonormalBasis ℝ V with hb
  have hP : ‖V.starProjection (gwSignal U t B D κ lam)‖ ^ 2
      = ∑ i, ‖inner ℝ (b i : Sp d) (gwSignal U t B D κ lam)‖ ^ 2 := by
    have h0 := b.sum_sq_norm_inner_right (V.orthogonalProjectionOnto (gwSignal U t B D κ lam))
    have hn : ‖V.orthogonalProjectionOnto (gwSignal U t B D κ lam)‖
        = ‖V.starProjection (gwSignal U t B D κ lam)‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    rw [← hn, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hcoord : ∀ i, inner ℝ (b i : Sp d) (gwSignal U t B D κ lam) = inner ℝ (b i : Sp d) (U wJ) := by
    intro i
    obtain ⟨z, hz, hzJ⟩ := hJ _ (b i).2
    rw [hsplit, inner_add_right, hz, xp_gw_inner_disjoint U hU z wC, add_zero]
    intro j
    by_cases h : j ∈ J
    · right; simp [hwC, h]
    · left; exact hzJ j h
  have horth : Orthonormal ℝ (fun i => (b i : Sp d)) :=
    b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hbes := horth.sum_inner_products_le (s := Finset.univ) (U wJ)
  have hnorm : ‖U wJ‖ ^ 2 = J.card * (κ / (D ^ 2 * B)) := by
    rw [hU]
    have : ∀ j, ‖wJ j‖ ^ 2 = if j ∈ J then κ / (D ^ 2 * B) else 0 := by
      intro j
      by_cases h : j ∈ J
      · simp [hwJ, h, hw, gwVec_normSq t hB hκ lam j]
      · simp [hwJ, h]
    simp [this, Finset.sum_ite_mem]
  rw [hP, ← hnorm]
  simpa [hcoord] using hbes

theorem xp_gw_sum_card {n Q : ℕ} (J : Fin Q → Finset (Fin n))
    (hJ : Pairwise fun q q' => Disjoint (J q) (J q')) :
    ∑ q, ((J q).card : ℝ) ≤ n := by
  have h : ∑ q, (J q).card = (Finset.univ.biUnion J).card :=
    (Finset.card_biUnion fun q _ q' _ hq => hJ hq).symm
  have h2 : (Finset.univ.biUnion J).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.biUnion J)
  exact_mod_cast h ▸ h2

end GwExponent.Algebra

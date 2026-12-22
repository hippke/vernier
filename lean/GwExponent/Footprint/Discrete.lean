-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs
import GwExponent.Lemmas

/-!
# From the sampled pair transform to the gate footprint

Let `z = (√κ/(D√B)) e^{2πi λ·p(tⱼ)}` and `s = U z`,
`U` a real-linear isometry `ℂⁿ → ℝ^d`. Then `ν = sᵀAs = ⟨H z, z⟩` with `H = Uᵀ A U` real PSD on
`ℂⁿ ≅ ℝ²ⁿ`, `‖H‖_F ≤ ‖A‖_F = 1`. With `J` = multiplication by `i`, `H' = H + Jᵀ H J ⪰ H` commutes
with `J`, so `⟨H' z, z⟩ = z* H_c z` for a complex Hermitian `H_c` with complex Frobenius norm
`≤ √2`. Hence `0 ≤ ν ≤ |z* H_c z| = (κ/D²) |discResponse t B Kc λ|` with `Kc = H_cᵀ`
(`‖Kc‖_F² ≤ 2`), and the sampled sixth-moment bound `htransfer` gives the result.

Concretely, `U (z)` is `Re` of `∑ⱼ conj(zⱼ) cⱼ` with the complex columns `cⱼ = U(eⱼ) + i U(i eⱼ)`;
the isometry property makes the real vectors `U(eⱼ)`, `U(i eⱼ)` orthonormal. The matrix
`Kc = (conj(cⱼ)ᵀ A cₖ)_{jk}` is independent of `λ`, and `ν(z) + ν(iz) = ∑ⱼₖ zⱼ conj(zₖ) Kc_jk`.
The Frobenius bound `‖Kc‖_F² ≤ 2 ‖A‖_F²` follows from Bessel's inequality for the orthonormal family.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

section Helpers

variable {n d : ℕ}

private lemma sq_norm_complex (x : ℂ) : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- Polarisation: `⟪U z, U w⟫` is the real part of the Hermitian product `∑ conj (z j) * w j`. -/
private lemma inner_U_eq (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (z w : Fin n → ℂ) :
    inner ℝ (U z) (U w) = ∑ j, ((z j).re * (w j).re + (z j).im * (w j).im) := by
  have h2 : ‖U (z + w)‖ ^ 2 = ‖U z‖ ^ 2 + 2 * inner ℝ (U z) (U w) + ‖U w‖ ^ 2 := by
    rw [map_add, norm_add_sq_real]
  rw [hU, hU, hU] at h2
  have key : ∑ j, ‖(z + w) j‖ ^ 2 - ∑ j, ‖z j‖ ^ 2 - ∑ j, ‖w j‖ ^ 2
      = 2 * ∑ j, ((z j).re * (w j).re + (z j).im * (w j).im) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, sq_norm_complex, Complex.add_re, Complex.add_im]
    ring
  linarith

/-- The family `e_j` (for `Sum.inl j`) and `i e_j` (for `Sum.inr j`) in `ℂⁿ`. -/
private def zfam (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℂ) :=
  Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j Complex.I)

/-- The real vectors `U (e_j)` and `U (i e_j)` form an orthonormal family in `ℝ^d`. -/
private lemma orthonormal_family (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) :
    Orthonormal ℝ (fun p => U (zfam n p)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_U_eq U hU]
  rcases p with j | j <;> rcases q with j' | j' <;>
    simp only [zfam, Sum.elim_inl, Sum.elim_inr, Pi.single_apply] <;>
    by_cases h : j = j' <;> subst_vars <;>
    simp [apply_ite Complex.re, apply_ite Complex.im, Complex.I_re, Complex.I_im, eq_comm]

/-- Bessel-type bound: for an orthonormal family and a symmetric matrix,
`∑ₚ∑_q (vₚᵀ A v_q)² ≤ ‖A‖_F²`. -/
private lemma frob_bound {ι : Type*} [Fintype ι] (v : ι → Sp d) (hv : Orthonormal ℝ v)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, A i j = A j i) :
    ∑ p, ∑ q, (∑ i, ∑ j, v p i * A i j * v q j) ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have hstep1 : ∀ q, ∑ p, (∑ i, ∑ j, v p i * A i j * v q j) ^ 2
      ≤ ∑ i, (∑ j, A i j * v q j) ^ 2 := by
    intro q
    set y : Sp d := WithLp.toLp 2 (fun i => ∑ j, A i j * v q j) with hy
    have h1 := hv.sum_inner_products_le (x := y) (s := Finset.univ)
    have h2 : ∀ p, inner ℝ (v p) y = ∑ i, v p i * ∑ j, A i j * v q j := by
      intro p
      simp [hy, PiLp.inner_apply, mul_comm]
    have h3 : ‖y‖ ^ 2 = ∑ i, (∑ j, A i j * v q j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hy, Real.norm_eq_abs, sq_abs]
    simp only [h2, Real.norm_eq_abs, sq_abs] at h1
    rw [h3] at h1
    calc ∑ p, (∑ i, ∑ j, v p i * A i j * v q j) ^ 2
        = ∑ p, (∑ i, v p i * ∑ j, A i j * v q j) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ _ := h1
  have hstep2 : ∀ i, ∑ q, (∑ j, A i j * v q j) ^ 2 ≤ ∑ j, A j i ^ 2 := by
    intro i
    set x : Sp d := WithLp.toLp 2 (fun j => A j i) with hx
    have h1 := hv.sum_inner_products_le (x := x) (s := Finset.univ)
    have h2 : ∀ q, inner ℝ (v q) x = ∑ j, A j i * v q j := by
      intro q
      simp [hx, PiLp.inner_apply]
    have h3 : ‖x‖ ^ 2 = ∑ j, A j i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hx, Real.norm_eq_abs, sq_abs]
    simp only [h2, Real.norm_eq_abs, sq_abs] at h1
    rw [h3] at h1
    calc ∑ q, (∑ j, A i j * v q j) ^ 2 = ∑ q, (∑ j, A j i * v q j) ^ 2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [hA i j]
      _ ≤ _ := h1
  calc ∑ p, ∑ q, (∑ i, ∑ j, v p i * A i j * v q j) ^ 2
      = ∑ q, ∑ p, (∑ i, ∑ j, v p i * A i j * v q j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ q, ∑ i, (∑ j, A i j * v q j) ^ 2 := Finset.sum_le_sum fun q _ => hstep1 q
    _ = ∑ i, ∑ q, (∑ j, A i j * v q j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, A j i ^ 2 := Finset.sum_le_sum fun i _ => hstep2 i
    _ = ∑ i, ∑ j, A i j ^ 2 := by
          rw [Finset.sum_comm]

/-- Coordinates of `U z`: `U z a = ∑ⱼ (Re zⱼ · U(eⱼ) a + Im zⱼ · U(i eⱼ) a)`. -/
private lemma U_apply_eq (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (z : Fin n → ℂ) (a : Fin d) :
    U z a = ∑ j, ((z j).re * U (zfam n (Sum.inl j)) a + (z j).im * U (zfam n (Sum.inr j)) a) := by
  have hz : z = ∑ j, ((z j).re • zfam n (Sum.inl j) + (z j).im • zfam n (Sum.inr j)) := by
    funext k
    simp [zfam, Pi.single_apply, Finset.sum_apply, Complex.real_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Complex.re_add_im]
  conv_lhs => rw [hz]
  simp [map_sum, map_add, map_smul, WithLp.ofLp_sum, Finset.sum_apply]

/-- The complex entries `c_j a = U(eⱼ) a + i U(i eⱼ) a` of the sampled signal columns. -/
private noncomputable def gwC (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (j : Fin n) (a : Fin d) : ℂ :=
  (U (zfam n (Sum.inl j)) a : ℂ) + Complex.I * (U (zfam n (Sum.inr j)) a : ℂ)

/-- The Hermitian matrix `M_jk = ∑_{a,b} conj(c_j a) A_ab c_k b` of the gate `A` under `U`.
It does not depend on the time-frequency point `λ`. -/
private noncomputable def gwM (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => ∑ a, ∑ b, (starRingEnd ℂ) (gwC U j a) * (A a b : ℂ) * gwC U k b

/-- Four-fold sums can be reordered. -/
private lemma sum4_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → ι → κ → κ → ℂ) :
    ∑ a, ∑ b, ∑ j, ∑ k, F a b j k = ∑ j, ∑ k, ∑ a, ∑ b, F a b j k := by
  calc ∑ a, ∑ b, ∑ j, ∑ k, F a b j k = ∑ a, ∑ j, ∑ b, ∑ k, F a b j k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, ∑ k, F a b j k := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, ∑ b, F a b j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, ∑ b, F a b j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- Polarised identity: the real quadratic form of `U z` plus that of `U (i z)` equals the real
part of the complex form `∑ zⱼ conj(zₖ) M_jk`. -/
private lemma qf_add_I (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (A : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin n → ℂ) :
    (∑ i, ∑ j, U z i * A i j * U z j) + (∑ i, ∑ j, U (Complex.I • z) i * A i j * U (Complex.I • z) j)
      = (∑ j, ∑ k, z j * (starRingEnd ℂ) (z k) * gwM U A j k).re := by
  set w : Fin d → ℂ := fun a => ∑ j, (starRingEnd ℂ) (z j) * gwC U j a with hw
  have h1 : ∀ a, U z a = (w a).re := by
    intro a
    rw [U_apply_eq, hw]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [gwC, Complex.mul_re, Complex.mul_im]
  have h2 : ∀ a, U (Complex.I • z) a = (w a).im := by
    intro a
    rw [U_apply_eq, hw]
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [gwC, Complex.mul_re, Complex.mul_im]
    ring
  have key : ∑ a, ∑ b, (A a b : ℂ) * ((starRingEnd ℂ) (w a) * w b)
      = ∑ j, ∑ k, z j * (starRingEnd ℂ) (z k) * gwM U A j k := by
    have hterm : ∀ a b, (A a b : ℂ) * ((starRingEnd ℂ) (w a) * w b)
        = ∑ j, ∑ k, z j * (starRingEnd ℂ) (z k) *
            ((starRingEnd ℂ) (gwC U j a) * (A a b : ℂ) * gwC U k b) := by
      intro a b
      simp only [hw, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
    rw [sum4_comm (fun a b j k => z j * (starRingEnd ℂ) (z k) *
      ((starRingEnd ℂ) (gwC U j a) * (A a b : ℂ) * gwC U k b))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [gwM, Finset.mul_sum]
  rw [← key, Complex.re_sum]
  simp only [Complex.re_sum]
  simp only [h1, h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real Gram-type form `T(p,q) = vₚᵀ A v_q` of the family `v_p = U (zfam p)`. -/
private noncomputable def gwT (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (A : Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin n ⊕ Fin n) : ℝ :=
  ∑ i, ∑ j, U (zfam n p) i * A i j * U (zfam n q) j

/-- Real part of the sampled matrix: `Re M_jk = T(α_j, α_k) + T(β_j, β_k)`. -/
private lemma gwM_re (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin n) :
    (gwM U A j k).re = gwT U A (Sum.inl j) (Sum.inl k) + gwT U A (Sum.inr j) (Sum.inr k) := by
  unfold gwM gwT
  simp only [Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gwC, zfam, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Imaginary part of the sampled matrix: `Im M_jk = T(α_j, β_k) - T(β_j, α_k)`. -/
private lemma gwM_im (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin n) :
    (gwM U A j k).im = gwT U A (Sum.inl j) (Sum.inr k) - gwT U A (Sum.inr j) (Sum.inl k) := by
  unfold gwM gwT
  simp only [Complex.im_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gwC, zfam, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The Frobenius bound for the sampled matrix: `∑ⱼₖ |M_jk|² ≤ 2 ‖A‖_F²`. -/
private lemma gwM_frob (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, A i j = A j i) :
    ∑ j, ∑ k, ‖gwM U A j k‖ ^ 2 ≤ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  have hF : ∑ p, ∑ q, gwT U A p q ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    frob_bound (fun p => U (zfam n p)) (orthonormal_family U hU) A hA
  have hsplit : ∑ p, ∑ q, gwT U A p q ^ 2 = ∑ j, ∑ k,
      (gwT U A (Sum.inl j) (Sum.inl k) ^ 2 + gwT U A (Sum.inr j) (Sum.inr k) ^ 2
        + gwT U A (Sum.inl j) (Sum.inr k) ^ 2 + gwT U A (Sum.inr j) (Sum.inl k) ^ 2) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    abel
  have hpoint : ∀ j k, ‖gwM U A j k‖ ^ 2 ≤ 2 * (gwT U A (Sum.inl j) (Sum.inl k) ^ 2
        + gwT U A (Sum.inr j) (Sum.inr k) ^ 2 + gwT U A (Sum.inl j) (Sum.inr k) ^ 2
        + gwT U A (Sum.inr j) (Sum.inl k) ^ 2) := by
    intro j k
    rw [sq_norm_complex, gwM_re, gwM_im]
    nlinarith [sq_nonneg (gwT U A (Sum.inl j) (Sum.inl k) - gwT U A (Sum.inr j) (Sum.inr k)),
      sq_nonneg (gwT U A (Sum.inl j) (Sum.inr k) + gwT U A (Sum.inr j) (Sum.inl k))]
  calc ∑ j, ∑ k, ‖gwM U A j k‖ ^ 2
      ≤ ∑ j, ∑ k, 2 * (gwT U A (Sum.inl j) (Sum.inl k) ^ 2
        + gwT U A (Sum.inr j) (Sum.inr k) ^ 2 + gwT U A (Sum.inl j) (Sum.inr k) ^ 2
        + gwT U A (Sum.inr j) (Sum.inl k) ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k
    _ = 2 * ∑ p, ∑ q, gwT U A p q ^ 2 := by
        rw [hsplit, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i, ∑ j, A i j ^ 2 := by linarith

/-- Conjugate of a chirp factor: `conj (exp (2π i b)) = exp (-(2π i b))` for real `b`. -/
private lemma conj_exp_two_pi_I (b : ℝ) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)))
      = Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- Pair of chirp samples: `ζ_j conj(ζ_k) = c² exp(2π i (a_j - a_k))` for real phases. -/
private lemma chirp_pair (c a b : ℝ) :
    ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))) *
        (starRingEnd ℂ) ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)))
      = (c : ℂ) ^ 2 * Complex.exp (2 * Real.pi * Complex.I * ((a - b : ℝ) : ℂ)) := by
  have h : Complex.exp (2 * Real.pi * Complex.I * ((a - b : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [map_mul, Complex.conj_ofReal, conj_exp_two_pi_I, h, sq]
  ring

/-- The pointwise bound: the response of the gravitational-wave signal is nonnegative and at
most `(κ/D²) ‖discResponse M λ‖`, where `M` does not depend on `λ`. -/
private lemma response_le (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (g : Gate d) (lam : ℝ × ℝ × ℝ) :
    0 ≤ response g (gwSignal U t B D κ lam) ∧
      response g (gwSignal U t B D κ lam)
        ≤ κ / D ^ 2 * ‖discResponse t B (gwM U g.A) lam‖ := by
  set c : ℝ := Real.sqrt κ / (D * Real.sqrt B) with hc_def
  set ζ : Fin n → ℂ := fun j =>
    (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ)) with hζ
  have hsig : gwSignal U t B D κ lam = U ζ := rfl
  have hid := qf_add_I U g.A ζ
  have hnn := response_nonneg g (U (Complex.I • ζ))
  have hnn' : 0 ≤ ∑ i, ∑ j, U (Complex.I • ζ) i * g.A i j * U (Complex.I • ζ) j := hnn
  have hc2 : c ^ 2 * B = κ / D ^ 2 := by
    rw [hc_def, div_pow, mul_pow, Real.sq_sqrt hκ, Real.sq_sqrt hB.le]
    field_simp
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hQ : ∑ j, ∑ k, ζ j * (starRingEnd ℂ) (ζ k) * gwM U g.A j k
      = (c : ℂ) ^ 2 * ((B : ℂ) * discResponse t B (gwM U g.A) lam) := by
    have hd : ∀ j k, dot3 lam (cubicp (t j) - cubicp (t k))
        = dot3 lam (cubicp (t j)) - dot3 lam (cubicp (t k)) := by
      intro j k
      simp only [dot3, Prod.fst_sub, Prod.snd_sub]
      ring
    have hterm : ∀ j k, ζ j * (starRingEnd ℂ) (ζ k) * gwM U g.A j k
        = (c : ℂ) ^ 2 * (gwM U g.A j k * Complex.exp (2 * Real.pi * Complex.I *
            (dot3 lam (cubicp (t j) - cubicp (t k)) : ℂ))) := by
      intro j k
      simp only [hζ]
      rw [hd j k, chirp_pair c (dot3 lam (cubicp (t j))) (dot3 lam (cubicp (t k)))]
      ring
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm j k]
    unfold discResponse
    rw [mul_inv_cancel_left₀ hBc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hnorm : ‖(c : ℂ) ^ 2 * ((B : ℂ) * discResponse t B (gwM U g.A) lam)‖
      = κ / D ^ 2 * ‖discResponse t B (gwM U g.A) lam‖ := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hB, sq_abs, ← hc2]
    ring
  have hr : response g (U ζ) = ∑ i, ∑ j, U ζ i * g.A i j * U ζ j := rfl
  rw [hsig]
  refine ⟨response_nonneg g (U ζ), ?_⟩
  have h1 : response g (U ζ) ≤ (∑ j, ∑ k, ζ j * (starRingEnd ℂ) (ζ k) * gwM U g.A j k).re := by
    linarith [hid, hnn', hr]
  have h2 := Complex.re_le_norm (∑ j, ∑ k, ζ j * (starRingEnd ℂ) (ζ k) * gwM U g.A j k)
  rw [hQ, hnorm] at h2
  rw [hQ] at h1
  linarith

end Helpers

theorem gw_footprint {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (μ : Measure (ℝ × ℝ × ℝ)) (CT : ℝ≥0∞)
    (htransfer : ∀ Kc : Matrix (Fin n) (Fin n) ℂ,
      ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
        CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3))
    (g : Gate d) :
    ∫⁻ lam, ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6) ∂μ ≤
      8 * ENNReal.ofReal (κ ^ 6 / D ^ 12) * CT := by
  have hA : ∀ i j, g.A i j = g.A j i := by
    intro i j
    have h := congrFun (congrFun g.psd.isHermitian.eq i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    exact h.symm
  have hF : ∑ i, ∑ j, g.A i j ^ 2 = 1 := g.frob
  have hM := gwM_frob U hU g.A hA
  rw [hF] at hM
  have hS2 : ∑ j, ∑ k, ‖gwM U g.A j k‖ ^ 2 ≤ 2 := by linarith
  have hS3 : 0 ≤ ∑ j, ∑ k, ‖gwM U g.A j k‖ ^ 2 := by positivity
  have hpt : ∀ lam, ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6)
      ≤ ENNReal.ofReal ((κ / D ^ 2) ^ 6) * ‖discResponse t B (gwM U g.A) lam‖ₑ ^ 6 := by
    intro lam
    obtain ⟨h0, h1⟩ := response_le U t hB hD hκ g lam
    have hK6 : 0 ≤ (κ / D ^ 2) ^ 6 := by positivity
    calc ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6)
        ≤ ENNReal.ofReal ((κ / D ^ 2 * ‖discResponse t B (gwM U g.A) lam‖) ^ 6) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 6)
      _ = ENNReal.ofReal ((κ / D ^ 2) ^ 6) *
            ENNReal.ofReal ‖discResponse t B (gwM U g.A) lam‖ ^ 6 := by
          rw [mul_pow, ENNReal.ofReal_mul hK6, ENNReal.ofReal_pow (norm_nonneg _) 6]
      _ = ENNReal.ofReal ((κ / D ^ 2) ^ 6) * ‖discResponse t B (gwM U g.A) lam‖ₑ ^ 6 := by
          rw [ofReal_norm]
  have h8 : ENNReal.ofReal ((∑ j, ∑ k, ‖gwM U g.A j k‖ ^ 2) ^ 3) ≤ 8 := by
    calc ENNReal.ofReal ((∑ j, ∑ k, ‖gwM U g.A j k‖ ^ 2) ^ 3)
        ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal (by
          have := pow_le_pow_left₀ hS3 hS2 3
          norm_num at this ⊢
          linarith)
      _ = 8 := by norm_num
  calc ∫⁻ lam, ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6) ∂μ
      ≤ ∫⁻ lam, ENNReal.ofReal ((κ / D ^ 2) ^ 6) * ‖discResponse t B (gwM U g.A) lam‖ₑ ^ 6 ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((κ / D ^ 2) ^ 6) * ∫⁻ lam, ‖discResponse t B (gwM U g.A) lam‖ₑ ^ 6 ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((κ / D ^ 2) ^ 6) *
        (CT * ENNReal.ofReal ((∑ j, ∑ k, ‖gwM U g.A j k‖ ^ 2) ^ 3)) :=
        mul_le_mul_of_nonneg_left (htransfer _) (by positivity)
    _ ≤ ENNReal.ofReal ((κ / D ^ 2) ^ 6) * (CT * 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by simp)) (by positivity)
    _ = 8 * ENNReal.ofReal (κ ^ 6 / D ^ 12) * CT := by
        rw [show κ ^ 6 / D ^ 12 = (κ / D ^ 2) ^ 6 by ring]
        ring

end GwExponent

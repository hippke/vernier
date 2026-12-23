-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Yg: shared definitions (assembly of the k-linear footprints of `gwSignal`)

Designer: Yg (r54_arch, 2026-12-23). Brief: the design notes. Report:
the design report. All definitions are complete (no sorry).

* `ygContEst k ε L C a` / `ygDiscEst k ε L C a`: abbreviations of the continuous estimate (the hypothesis shape of
  `yf_transfer`, the conclusion shape of `yc_ext_nonbalanced`) and of the sampled estimate (the conclusion shape of
  `yg_disc_all`) for ONE order `k` and ONE sign pattern `ε`. They only abbreviate statements; no headline theorem
  carries them as a hypothesis.
* Pattern algebra: `ygNeg ε = (¬εᵢ)ᵢ`, `ygConjT A = conj ∘ A`, `ygPermT σ A J = A (J ∘ σ⁻¹)`, and the tensor product
  `ygTensor A A' J = A (J|first k slots) · A' (J|last k' slots)` on `Fin (k + k')`.
* Real-to-complex expansion (EXTENSION.md sect. D, "split real quadratures into the finitely many sign patterns"):
  `ygBasis n τ j` is `eⱼ` (`τ = true`) or `i eⱼ` (`τ = false`) in `ℂⁿ`; `ygRe τ z` is `Re z` or `Im z`;
  `ygPow e z` is `z` or `z̄`; `ygC τ e` are the coefficients of `Re z = (z + z̄)/2`, `Im z = (-i z + i z̄)/2`;
  `ygCoef U Tm ε J = 2^{-l} ∑_τ Tm(U b_{τ₁ J₁}, …, U b_{τ_l J_l}) ∏ᵢ ygC τᵢ εᵢ` is the complex coefficient tensor of the
  pattern `ε`, so that `Tm(Uw, …, Uw) = ∑_ε ∑_J ygCoef U Tm ε J ∏ᵢ ygPow εᵢ (w_{Jᵢ})` (checked numerically,
  `expansion_check.py`).
* `ygAmp B D κ = √κ / (D √B)` and `ygChirp t B D κ λ = (ygAmp · e^{2πi λ·p(tⱼ)})ⱼ`; `gwSignal U t B D κ λ = U (ygChirp …)`
  holds by `rfl`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The continuous extension estimate for one order `k` and one sign pattern `ε` (shape of the hypothesis of
`yf_transfer`). -/
def ygContEst (k : ℕ) (ε : Fin k → Bool) (L C : ℝ) (a : ℕ) : Prop :=
  ∀ T' : ℝ, 2 ≤ T' → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
    (∀ x, x ∉ yeCube k T' → f x = 0) →
    ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal (C * (1 + Real.log T') ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k)

/-- The sampled estimate for one order `k` and one sign pattern `ε` (shape of the conclusion of `yg_disc_all`). -/
def ygDiscEst (k : ℕ) (ε : Fin k → Bool) (L C : ℝ) (a : ℕ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (T B : ℝ), yeRegime L T B t → ∀ A : (Fin k → Fin n) → ℂ,
    ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal (C * (1 + Real.log T) ^ a * B ^ 6) * ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k)

/-- The negated sign pattern. -/
def ygNeg {k : ℕ} (ε : Fin k → Bool) : Fin k → Bool := fun i => !ε i

/-- The entrywise conjugate tensor. -/
noncomputable def ygConjT {k n : ℕ} (A : (Fin k → Fin n) → ℂ) : (Fin k → Fin n) → ℂ :=
  fun J => starRingEnd ℂ (A J)

/-- The tensor with permuted slots: `J ↦ A (J ∘ σ⁻¹)`. -/
def ygPermT {k n : ℕ} (σ : Equiv.Perm (Fin k)) (A : (Fin k → Fin n) → ℂ) : (Fin k → Fin n) → ℂ :=
  fun J => A (fun i => J (σ.symm i))

/-- The tensor product of a `k`-tensor and a `k'`-tensor, a `(k + k')`-tensor. -/
def ygTensor {k k' n : ℕ} (A : (Fin k → Fin n) → ℂ) (A' : (Fin k' → Fin n) → ℂ)
    (J : Fin (k + k') → Fin n) : ℂ :=
  A (fun i => J (Fin.castAdd k' i)) * A' (fun i => J (Fin.natAdd k i))

/-- The real basis of `ℂⁿ`: `eⱼ` for `τ = true`, `i eⱼ` for `τ = false`. -/
noncomputable def ygBasis (n : ℕ) (τ : Bool) (j : Fin n) : Fin n → ℂ :=
  if τ then Pi.single j (1 : ℂ) else Pi.single j Complex.I

/-- The real coordinate: `Re z` for `τ = true`, `Im z` for `τ = false`. -/
def ygRe (τ : Bool) (z : ℂ) : ℝ := if τ then z.re else z.im

/-- `z` for `e = true`, `z̄` for `e = false`. -/
noncomputable def ygPow (e : Bool) (z : ℂ) : ℂ := if e then z else starRingEnd ℂ z

/-- Coefficients of `Re z = (1·z + 1·z̄)/2` (`τ = true`) and `Im z = (-i·z + i·z̄)/2` (`τ = false`). -/
noncomputable def ygC (τ e : Bool) : ℂ := if τ then 1 else if e then -Complex.I else Complex.I

/-- The complex coefficient tensor of the sign pattern `ε` in the expansion of `Tm(Uw, …, Uw)`. -/
noncomputable def ygCoef {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (ε : Fin l → Bool) (J : Fin l → Fin n) : ℂ :=
  (1 / 2 : ℂ) ^ l * ∑ τ : Fin l → Bool,
    ((Tm (fun i => U (ygBasis n (τ i) (J i))) : ℝ) : ℂ) * ∏ i, ygC (τ i) (ε i)

/-- The amplitude `√κ / (D √B)` of the GW samples. -/
noncomputable def ygAmp (B D κ : ℝ) : ℝ := Real.sqrt κ / (D * Real.sqrt B)

/-- The complex sample vector of the GW signal: `ygAmp · e^{2πi λ·p(tⱼ)}`. -/
noncomputable def ygChirp {n : ℕ} (t : Fin n → ℝ) (B D κ : ℝ) (lam : ℝ × ℝ × ℝ) : Fin n → ℂ :=
  fun j => ((ygAmp B D κ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))

/-- The GW signal is `U` applied to the complex sample vector (definitional). -/
theorem yg_gwSignal_eq {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ)
    (lam : ℝ × ℝ × ℝ) : gwSignal U t B D κ lam = U (ygChirp t B D κ lam) := rfl

end GwExponent.Algebra

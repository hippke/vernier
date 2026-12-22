-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Footprint definitions: the cubic phase model

`cubicp t = (t, t²/2, t³/6)` is the phase curve; a source at `λ ∈ ℝ³` has phase
`2π λ · cubicp t`. For `t = m + h/2`, `u = m - h/2` one has
`cubicp t - cubicp u = cubicP (h, m) = (h, h m, h m²/2 + h³/24)`.
-/

open MeasureTheory

namespace GwExponent

/-- The cubic phase curve. -/
noncomputable def cubicp (t : ℝ) : ℝ × ℝ × ℝ := (t, t ^ 2 / 2, t ^ 3 / 6)

/-- The time-difference map `(h, m) ↦ cubicp (m + h/2) - cubicp (m - h/2)`. -/
noncomputable def cubicP (q : ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.1 * q.2, q.1 * q.2 ^ 2 / 2 + q.1 ^ 3 / 24)

/-- Euclidean pairing on `ℝ³`. -/
def dot3 (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The one-sided (`h > 0`) response of a kernel `F` written in `(h, m)` coordinates. -/
noncomputable def halfResponse (F : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∫ q in {q : ℝ × ℝ | 0 < q.1},
    F q * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP q) : ℂ))

/-- The continuous pair transform `R_K(λ) = ∬ K(t,u) e^{2πi λ·(p(t)-p(u))} dt du`. -/
noncomputable def pairResponse (K : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∫ q, K q * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp q.1 - cubicp q.2) : ℂ))

/-- The sampled pair transform `B⁻¹ ∑ⱼₖ Kⱼₖ e^{2πi λ·(p(tⱼ)-p(tₖ))}`. -/
noncomputable def discResponse {n : ℕ} (t : Fin n → ℝ) (B : ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℝ × ℝ × ℝ) : ℂ :=
  (B : ℂ)⁻¹ * ∑ j, ∑ k, Kc j k *
    Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j) - cubicp (t k)) : ℂ))

/-- The GW signal vector: unit-amplitude complex chirp samples `(√κ/(D√B)) e^{2πi λ·p(tⱼ)}`,
embedded into the real data space by a real-linear isometry `U` (fixed polarisation, channels and
whitening absorbed in `U`). -/
noncomputable def gwSignal {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ)
    (lam : ℝ × ℝ × ℝ) : Sp d :=
  U (fun j => ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ)))

end GwExponent

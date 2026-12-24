-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScSerFun

/-!
# Sc package `ScNcDens`: `ℓ(λ,y) ρ₄(y)` is the Poisson mixture of χ² densities

`ℓ(λ,y) ρ₄(y) = Σ_k p_k(λ/2) densF (k+1) y` (noncentral χ²₄ density), as a `HasSum`, every real `y`.

Term identity: `e^{-μ} (λy/4)^k/(k!(k+1)!) · (y/4) e^{-y/2}
  = [e^{-μ} μ^k/k!] · [e^{-(y/2)} (y/2)^{k+1}/(2 (k+1)!)]` with `μ = λ/2` (`(λy/4)^k = μ^k (y/2)^k`).

Source: `ScDefs.lean` header; `GwQ1/Noncentral.lean` (`poisW`), `GwQ1/Erlang.lean` (`densF`).

## Proof plan
`(sc_serTerm_summable 1 (lam*y/4)).hasSum` gives `HasSum (term) (scSerFun 1 (lam*y/4))`; multiply by the
constant `e^{-λ/2} · rho4 y` (`HasSum.mul_left`), identify the sum with `ell lam y * rho4 y`
(`sc_ell_eq`-style `rfl` unfolding, `ring`) and the terms with `poisW (lam/2) k * densF (k+1) y`
(`funext k; unfold GwQ1.poisW GwQ1.densF rho4; rw [mul_pow, div_pow, Nat.factorial_succ]; push_cast; ring`).
-/

open Real GwQ1

namespace GwPaper.Sg

theorem sc_hasSum_ell_rho4 (lam y : ℝ) :
    HasSum (fun k : ℕ => poisW (lam / 2) k * densF (k + 1) y) (ell lam y * rho4 y) := by
  have h := ((sc_serTerm_summable 1 (lam * y / 4)).hasSum).mul_left
    (Real.exp (-(lam / 2)) * rho4 y)
  have hv : ell lam y * rho4 y = Real.exp (-(lam / 2)) * rho4 y *
      ∑' k : ℕ, (lam * y / 4) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
    unfold ell; ring
  rw [hv]
  convert h using 1
  funext k
  have hkey : (lam * y / 4) ^ k = (lam / 2) ^ k * (y / 2) ^ k := by
    rw [← mul_pow]; ring_nf
  unfold poisW densF rho4
  rw [hkey, pow_succ, Nat.factorial_succ]
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
  push_cast
  field_simp
  ring

end GwPaper.Sg

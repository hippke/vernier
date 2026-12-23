-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevThmA
import GwExponent.Algebra.LevL1
import GwExponent.Algebra.LevAlpha

/-!
# The one-level level-set lemma for a span, and the level-set obstruction (Def 2.1)

Source: LEVELSET.md Def 1.1 (`E_θ ‖α_V‖² ≤ dim(V) Γ(V)`), Def 2.1 and the sentence after it.
**Addition (brief item 2):** the notes use "frame estimate summed over an orthonormal basis, then Markov"
(sect. 4.1/4.2) but never state it for a general span; stated here.

Statements (`v` null-orthonormal, `R` elements, `V = span v`, `SubFrame μ V Γ`):
* `lev_eθ_alphaSq_le`: `E_θ ‖α_V‖² ≤ Γ R`.
* `levelset_span`: for `τ > 0`, the labels where the best output of `V` is at least `τ` have mass
  `P(‖α_V‖² ≥ τ²) ≤ Γ R / τ²`.
* `mls_obstruction` (Def 2.1 + Thm A): if some `E` with `P(E) ≤ 1/(4K)` has
  `E_θ[1_{E^c}‖α_V‖²] < c²/(4 Γ_W)`, then no `T = ∑ a_k b_k` (`a_k ∈ V`, `b_k ∈ W`) with `σ_T > 0` is
  `(c, K)`-spread (`c > 0`, `Γ_W > 0`).

Plan. `lev_eθ_alphaSq_le`: `alphaSq = ∑_r u_{v_r}²`, `lev_eθ_sum`, `SubFrame` at `v_r ∈ V`
(`Submodule.subset_span`), `E₀ v_r² = nullIp (v r) (v r) = 1` (`NullOrthonormal`, `sq`), `Finset.sum_const`,
`card_fin`. `levelset_span`: `mean_levelset` with `lev_alphaSq_nonneg`. `mls_obstruction`: `thmA` gives
`c²/(4Γ_W) ≤ offE`, contradiction with `lt_irrefl`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem lev_eθ_alphaSq_le (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    {Γ : ℝ} (hΓ : SubFrame μ (Submodule.span ℝ (Set.range v)) Γ) :
    eθ (alphaSq μ v) ≤ Γ * R := by
  -- each `v r` lies in `V` and has null second moment `1`, so its response is at most `Γ`
  have hrow : ∀ r, eθ (fun θ => shift μ (v r) θ ^ 2) ≤ Γ := by
    intro r
    have h := hΓ (v r) (Submodule.subset_span (Set.mem_range_self r))
    have hn : mlExt (fun y => v r y ^ 2) 0 = 1 := by
      have h1 : nullIp (v r) (v r) = 1 := by simpa using hv r r
      unfold nullIp at h1
      simpa [sq] using h1
    rw [hn, mul_one] at h
    exact h
  calc eθ (alphaSq μ v)
      = eθ (fun θ => ∑ r, shift μ (v r) θ ^ 2) := rfl
    _ = ∑ r, eθ (fun θ => shift μ (v r) θ ^ 2) :=
        lev_eθ_sum (univ : Finset (Fin R)) (fun r θ => shift μ (v r) θ ^ 2)
    _ ≤ ∑ _r : Fin R, Γ := Finset.sum_le_sum fun r _ => hrow r
    _ = Γ * R := by simp [mul_comm]

theorem levelset_span (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    {Γ : ℝ} (hΓ : SubFrame μ (Submodule.span ℝ (Set.range v)) Γ) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ alphaSq μ v θ)) ≤ Γ * R / τ ^ 2 := by
  exact mean_levelset (lev_alphaSq_nonneg μ v) (lev_eθ_alphaSq_le μ hv hΓ) hτ

theorem mls_obstruction (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {R : ℕ}
    (v : Fin R → (ι → Bool) → ℝ) (hvA : ∀ r, InL20 A (v r)) (hv : NullOrthonormal v)
    (W : Submodule ℝ ((ι → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w) {Γ : ℝ} (hΓ : SubFrame μ W Γ)
    {c K : ℝ} (hc : 0 < c) (E : Finset Θ) (hE : lmass E ≤ 1 / (4 * K))
    (hlow : offE E (alphaSq μ v) < c ^ 2 / (4 * Γ))
    {M : ℕ} (a b : Fin M → (ι → Bool) → ℝ) (ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v))
    (hb : ∀ k, b k ∈ W) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x)) :
    ¬ IsSpread μ (fun x => ∑ k, a k x * b k x) c K := by
  intro hsp
  obtain ⟨_, hall⟩ := thmA μ hAB v hvA hv W hWB hΓ a b ha hb hc hσ hsp
  have h := hall E hE
  linarith

end GwExponent.Algebra

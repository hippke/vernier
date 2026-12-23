-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevThmA
import GwExponent.Algebra.LevCor23
import GwExponent.Algebra.LevBlockFrame

/-!
# Unequal energies: Thm A and Cor 2.3 for the chirp with a small-energy B block

Source: LEVELSET.md sect. 6, Cor 6.1 (i), (ii).

Statements (`m ≥ 1`, any `h`; `B` a set of letters with samples in `S`, `h_B² := h²|S|/m³`):
* `thmA_chirp_unequal` (Cor 6.1 (i)): `T = ∑ a_k b_k`, `a_k ∈ span v` (`v` orthonormal in `L²₀(A)`),
  `b_k ∈ W ⊆ L²₀(B)` arbitrary; `T` `(c,K)`-spread, `σ_T > 0`, `c > 0` ⇒ `e^{h_B²} - 1 > 0` and every `E` with
  `P(E) ≤ 1/(4K)` has `E[1_{E^c}‖α_V‖²] ≥ c² / (4 (e^{h_B²} - 1))`.
* `cor23_chirp_unequal` (Cor 6.1 (ii)): one product `(q - E₀q)(c' - E₀c')`, any `c'` depending on `B`:
  `c² ≤ 16 K (e^{h_B²} - 1) γ₁(q)²`.

Plan. `thmA` with `Γ := e^{h_B²} - 1` and `lev_subFrame_chirp_block`; `cor23` with `lev_shift_sq_chirp_block`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem thmA_chirp_unequal (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A B : Finset (CIdx m)} (hAB : Disjoint A B)
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) {R : ℕ}
    (v : Fin R → (CIdx m → Bool) → ℝ) (hvA : ∀ r, InL20 A (v r)) (hv : NullOrthonormal v)
    (W : Submodule ℝ ((CIdx m → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w)
    {M : ℕ} (a b : Fin M → (CIdx m → Bool) → ℝ) (ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v))
    (hb : ∀ k, b k ∈ W) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x))
    (hsp : IsSpread (chirpMean m h) (fun x => ∑ k, a k x * b k x) c K) :
    0 < Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1 ∧
      ∀ E : Finset (Label m), lmass E ≤ 1 / (4 * K) →
        c ^ 2 / (4 * (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1)) ≤ offE E (alphaSq (chirpMean m h) v) := by
  -- Thm A with the frame bound `Γ = e^{h_B²} - 1` of the block `B` (`lev_subFrame_chirp_block`);
  -- `thmA` itself gives `0 < Γ`.
  exact thmA (chirpMean m h) hAB v hvA hv W hWB (lev_subFrame_chirp_block m hm h B S hBS W hWB)
    a b ha hb hc hσ hsp

theorem cor23_chirp_unequal (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A B : Finset (CIdx m)} (hAB : Disjoint A B)
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) {q c' : (CIdx m → Bool) → ℝ}
    (hq : DepOn A q) (hc' : DepOn B c') (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {c K : ℝ}
    (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (fun x => centre q x * centre c' x) c K) :
    c ^ 2 ≤ 16 * K * (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * l1Adv (chirpMean m h) q ^ 2 := by
  -- Cor 2.3 with the block frame bound `E_θ u_{c'}² ≤ (e^{h_B²} - 1) σ_{c'}²` (`lev_shift_sq_chirp_block`).
  exact cor23 (chirpMean m h) hAB hq hc' hσq hσc (lev_shift_sq_chirp_block m hm h B S hBS hc') hc hsp

end GwExponent.Algebra

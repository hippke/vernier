-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevCor23
import GwExponent.Algebra.LevChirpFrame
import GwExponent.Algebra.LevLinear
import GwExponent.Algebra.ValWalshOrth
import GwExponent.Algebra.ProdCentredProd

/-!
# Cor 2.3 for the chirp: one cheap factor times any degree-bounded factor cannot detect

Source: LEVELSET.md Cor 2.3 ("no size or circuit hypothesis on the B factor: one cheap factor times anything of
bounded degree cannot detect") with Lemma 1.2 (a) for the B factor.

Statements (`m ≥ 1`, any `h`):
* `lev_shift_sq_window`: if `c'` has Walsh support in sizes `{0} ∪ [8, D]`, then
  `E_θ u_{c'}² ≤ 729 Cbox8 (∑_{j=8}^{D} λ_j) σ_{c'}²`.
* `cor23_chirp_window`: `q` on `A`, `c'` on `B` (disjoint) with that support, `σ_q, σ_{c'} > 0`,
  `(q - E₀q)(c' - E₀c')` `(c, K)`-spread, `c > 0` ⇒ `c² ≤ 16 K · 729 Cbox8 (∑_{j=8}^{D} λ_j) · γ₁(q)²`.

Plan. `centre c'` has the Walsh coefficients of `c'` off `∅` and `0` at `∅` (`walsh_add`, `walsh_smul`,
`walsh_chi` with `chi ∅ = 1`, `mlExt_eq_walsh`/`degPart_zero` for the mean). `V := span {centre c'}`
(`Submodule.mem_span_singleton`: elements `a • centre c'`, Walsh coefficients scale). `lev_subFrame_chirp_window`
at `centre c'`; `shift (centre c') = shift c'` (`mlExt_centre`), `E₀ (centre c')² = nullVar c'`
(`mlExt_centre_sq`-style: unfold, or `lev_nullVar_of_centred` plus `nullVar` of a shift by a constant).
Then `cor23` with `Γ = 729 Cbox8 ∑ λ_j`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Walsh coefficients of a centred function: the constant `E₀ c` is removed, so the coefficient at
`∅` vanishes and every other coefficient is unchanged. Uses `walsh_add`, `walsh_const`. -/
private lemma lcc_walsh_centre {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → Bool) → ℝ)
    (S : Finset ι) : walsh (centre c) S = if S = ∅ then 0 else walsh c S := by
  have hc : centre c = fun x => c x + (fun _ : ι → Bool => -mlExt c 0) x := by
    funext x
    simp only [centre, sub_eq_add_neg]
  -- the empty coefficient of `c` is its null mean
  have h0 : walsh c ∅ = mlExt c 0 := by
    have e : (fun x => c x * chi (∅ : Finset ι) x) = c := by
      funext x
      simp [chi]
    unfold walsh
    rw [e]
    rfl
  rw [hc, walsh_add, walsh_const]
  split_ifs with hS
  · subst hS
    rw [h0]
    ring
  · ring

/-- Centring does not change the response: `shift μ (centre q) = shift μ q`, since the mean
`E₀ q` is a constant that cancels in the difference. Uses `mlExt_centre`. -/
private lemma lcc_shift_centre {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) (q : (ι → Bool) → ℝ) (θ : Θ) : shift μ (centre q) θ = shift μ q θ := by
  unfold shift
  simp only [mlExt_centre]
  ring

theorem lev_shift_sq_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ) {c' : (CIdx m → Bool) → ℝ}
    (hc' : ∀ S : Finset (CIdx m), walsh c' S ≠ 0 → S.card = 0 ∨ (8 ≤ S.card ∧ S.card ≤ D)) :
    eθ (fun θ => shift (chirpMean m h) c' θ ^ 2) ≤
      729 * (Cbox8 : ℝ) * (∑ j ∈ Icc 8 D, lamJ m h j) * nullVar c' := by
  -- the subspace spanned by the centred function
  have hV : ∀ f ∈ Submodule.span ℝ {centre c'}, ∀ S : Finset (CIdx m), walsh f S ≠ 0 →
      8 ≤ S.card ∧ S.card ≤ D := by
    intro f hf S hS
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have e : walsh (a • centre c') S = a * walsh (centre c') S := walsh_smul a (centre c') S
    rw [e] at hS
    have hw : walsh (centre c') S ≠ 0 := right_ne_zero_of_mul hS
    rw [lcc_walsh_centre] at hw
    by_cases hS0 : S = ∅
    · simp [hS0] at hw
    · simp only [hS0, ↓reduceIte] at hw
      rcases hc' S hw with h1 | h1
      · exact absurd (Finset.card_eq_zero.1 h1) hS0
      · exact h1
  have hs := lev_subFrame_chirp_window m hm h D (Submodule.span ℝ {centre c'}) hV
  have hmem : centre c' ∈ Submodule.span ℝ {centre c'} := Submodule.mem_span_singleton_self _
  have key := hs (centre c') hmem
  rw [mlExt_centre_sq] at key
  simp only [lcc_shift_centre] at key
  exact key

theorem cor23_chirp_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ) {A B : Finset (CIdx m)}
    (hAB : Disjoint A B) {q c' : (CIdx m → Bool) → ℝ} (hq : DepOn A q) (hcB : DepOn B c')
    (hc' : ∀ S : Finset (CIdx m), walsh c' S ≠ 0 → S.card = 0 ∨ (8 ≤ S.card ∧ S.card ≤ D))
    (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x => centre q x * centre c' x) c K) :
    c ^ 2 ≤ 16 * K * (729 * (Cbox8 : ℝ) * ∑ j ∈ Icc 8 D, lamJ m h j) * l1Adv (chirpMean m h) q ^ 2 := by
  exact cor23 (chirpMean m h) hAB hq hcB hσq hσc (lev_shift_sq_window m hm h D hc') hc hsp

end GwExponent.Algebra

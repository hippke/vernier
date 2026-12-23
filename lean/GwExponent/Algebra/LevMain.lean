-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevThmASpan
import GwExponent.Algebra.LevLevelSet
import GwExponent.Algebra.LevProj
import GwExponent.Algebra.LevChirpFrame
import GwExponent.Algebra.LevTLevel
import GwExponent.Algebra.LevCor23Size
import GwExponent.Algebra.LevCor23Chirp
import GwExponent.Algebra.LevUnequal
import GwExponent.Algebra.LevCor44Chirp
import GwExponent.Algebra.ValWalshOrth

/-!
# Part Lev: headline theorems (LEVELSET.md)

Source: `LEVELSET.md`, Thm A, Def 1.1, Def 2.1, Lemma 2.2, Cor 2.3, Cor 4.3 (a),
Cor 4.4, Cor 6.1 (i), (ii). All statements are finite with explicit constants; the chirp statements use
`chirp_frame_uncond` (no hypothesis on the chirp).

* `lev_main_thmA`: Thm A for the span of arbitrary A-side factors, generic frame on the B side (= `thmA_span`).
* `lev_main_thmA_chirp_window`: Thm A for the chirp, B side any subspace of `L²₀(B)` with Fourier degrees in
  `[8, D]`: `E[1_{E^c}‖α_V‖²] ≥ c² / (4 · 729 Cbox8 ∑_{j=8}^{D} λ_j)` off every `E` of mass `≤ 1/(4K)`.
* `lev_main_levelset_chirp`: level-set lemma for spans of chirp-window functions:
  `P(‖α_V‖² ≥ τ²) ≤ 729 Cbox8 (∑_{j=8}^{D} λ_j) R / τ²`.
* `lev_main_cor23_chirp`: Cor 2.3 for the chirp, B factor of degree `≤ D` (no size hypothesis on it).
* `lev_main_cor23_unequal`: Cor 6.1 (ii), B block of small energy.
* `lev_main_cor44_chirp`: Cor 4.4, explicit.

Plan: each is the named theorem of the imported packages (`exact`), except `lev_main_thmA_chirp_window` and
`lev_main_levelset_chirp`, which combine `thmA` resp. `levelset_span` with `lev_subFrame_chirp_window` (for the
level set: `span v ≤ V`, so `SubFrame` restricts, `Submodule.span_le`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Walsh coefficients of a linear combination of functions lying in the degree window `[8, D]` vanish
outside that window: the vanishing outside the window is preserved by sums and scalar multiples, so it
passes from the generators `v r` to their span. -/
private theorem lev_walsh_span_window (m : ℕ) (D : ℕ) {R : ℕ} {v : Fin R → (CIdx m → Bool) → ℝ}
    (hvdeg : ∀ r, ∀ S : Finset (CIdx m), walsh (v r) S ≠ 0 → 8 ≤ S.card ∧ S.card ≤ D) :
    ∀ f ∈ Submodule.span ℝ (Set.range v), ∀ S : Finset (CIdx m),
      walsh f S ≠ 0 → 8 ≤ S.card ∧ S.card ≤ D := by
  have key : ∀ f ∈ Submodule.span ℝ (Set.range v), ∀ S : Finset (CIdx m),
      ¬ (8 ≤ S.card ∧ S.card ≤ D) → walsh f S = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      intro S hS
      by_contra hne
      exact hS (hvdeg r S hne)
    | zero => intro S _; simp [walsh, GwExponent.Streaming.expect]
    | add x y _ _ hx hy =>
      intro S hS
      rw [show (x + y : (CIdx m → Bool) → ℝ) = fun z => x z + y z from rfl, walsh_add,
        hx S hS, hy S hS, add_zero]
    | smul a x _ hx =>
      intro S hS
      rw [show (a • x : (CIdx m → Bool) → ℝ) = fun z => a * x z from rfl, walsh_smul, hx S hS, mul_zero]
  intro f hf S hS
  by_contra hn
  exact hS (key f hf S hn)

theorem lev_main_thmA {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {M : ℕ}
    (a b : Fin M → (ι → Bool) → ℝ) (haA : ∀ k, InL20 A (a k))
    (W : Submodule ℝ ((ι → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w) {Γ : ℝ} (hΓ : SubFrame μ W Γ)
    (hb : ∀ k, b k ∈ W) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x))
    (hsp : IsSpread μ (fun x => ∑ k, a k x * b k x) c K) :
    ∃ (R : ℕ) (v : Fin R → (ι → Bool) → ℝ), R ≤ M ∧ NullOrthonormal v ∧ (∀ r, InL20 A (v r)) ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range a) ∧ 0 < Γ ∧
      ∀ E : Finset Θ, lmass E ≤ 1 / (4 * K) → c ^ 2 / (4 * Γ) ≤ offE E (alphaSq μ v) := by
  exact thmA_span μ hAB a b haA W hWB hΓ hb hc hσ hsp

theorem lev_main_thmA_chirp_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ) {A B : Finset (CIdx m)}
    (hAB : Disjoint A B) {R : ℕ}
    (v : Fin R → (CIdx m → Bool) → ℝ) (hvA : ∀ r, InL20 A (v r)) (hv : NullOrthonormal v)
    (W : Submodule ℝ ((CIdx m → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w)
    (hWdeg : ∀ w ∈ W, ∀ S : Finset (CIdx m), walsh w S ≠ 0 → 8 ≤ S.card ∧ S.card ≤ D)
    {M : ℕ} (a b : Fin M → (CIdx m → Bool) → ℝ) (ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v))
    (hb : ∀ k, b k ∈ W) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x))
    (hsp : IsSpread (chirpMean m h) (fun x => ∑ k, a k x * b k x) c K) :
    ∀ E : Finset (Label m), lmass E ≤ 1 / (4 * K) →
      c ^ 2 / (4 * (729 * (Cbox8 : ℝ) * ∑ j ∈ Icc 8 D, lamJ m h j)) ≤ offE E (alphaSq (chirpMean m h) v) := by
  intro E hE
  have hΓ := lev_subFrame_chirp_window m hm h D W hWdeg
  exact (thmA (chirpMean m h) hAB v hvA hv W hWB hΓ a b ha hb hc hσ hsp).2 E hE

theorem lev_main_levelset_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ) {R : ℕ}
    {v : Fin R → (CIdx m → Bool) → ℝ} (hv : NullOrthonormal v)
    (hvdeg : ∀ r, ∀ S : Finset (CIdx m), walsh (v r) S ≠ 0 → 8 ≤ S.card ∧ S.card ≤ D)
    {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ alphaSq (chirpMean m h) v θ)) ≤
      729 * (Cbox8 : ℝ) * (∑ j ∈ Icc 8 D, lamJ m h j) * R / τ ^ 2 := by
  exact levelset_span (chirpMean m h) hv
    (lev_subFrame_chirp_window m hm h D _ (lev_walsh_span_window m D hvdeg)) hτ

theorem lev_main_cor23_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (D : ℕ) {A B : Finset (CIdx m)}
    (hAB : Disjoint A B) {q c' : (CIdx m → Bool) → ℝ} (hq : DepOn A q) (hcB : DepOn B c')
    (hc' : ∀ S : Finset (CIdx m), walsh c' S ≠ 0 → S.card = 0 ∨ (8 ≤ S.card ∧ S.card ≤ D))
    (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x => centre q x * centre c' x) c K) :
    c ^ 2 ≤ 16 * K * (729 * (Cbox8 : ℝ) * ∑ j ∈ Icc 8 D, lamJ m h j) * l1Adv (chirpMean m h) q ^ 2 := by
  exact cor23_chirp_window m hm h D hAB hq hcB hc' hσq hσc hc hsp

theorem lev_main_cor23_unequal (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A B : Finset (CIdx m)} (hAB : Disjoint A B)
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) {q c' : (CIdx m → Bool) → ℝ}
    (hq : DepOn A q) (hc' : DepOn B c') (hσq : 0 < nullVar q) (hσc : 0 < nullVar c') {c K : ℝ}
    (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (fun x => centre q x * centre c' x) c K) :
    c ^ 2 ≤ 16 * K * (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * l1Adv (chirpMean m h) q ^ 2 := by
  exact cor23_chirp_unequal m hm h hAB S hBS hq hc' hσq hσc hc hsp

theorem lev_main_cor44_chirp (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {e R : ℕ} (he : 1 ≤ e)
    (χ : CIdx m → Fin (e + 1) × Fin 8)
    {T : (Fin e → Fin 8 → CIdx m) → (Fin 8 → CIdx m) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin 8 → CIdx m) → ℝ} {C : (Fin e → Fin R) → (Fin 8 → CIdx m) → ℝ}
    (hTk : IsBlockTucker T R p C) {c K : ℝ} (hc : 0 < c) (hσ : 0 < bNormSq T)
    (hsp : BSpread (chirpMean m h) T c K)
    (hX : 4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16) ≤ (Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6) :
    min 1 (c ^ 2 / 4) * ((Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6 / (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16)))
      ≤ R := by
  exact cor44_chirp_max m hm hh he χ hT hTk hc hσ hsp hX

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspProdCS
import GwExponent.Algebra.RspChirp

/-!
# Response-form statements for general circuits: headline theorems (package `RspMain`)

Source: `RESPFORM.md` sect. 2.1 (Prop P) and 2.3 (Thm E (a)-(c)); report
the design report.

* Prop P (disjoint letters, every real mean vector): `rsp_main_prod_mlExt`, `rsp_main_prod_shift`, `rsp_main_junk_shift`,
  `rsp_main_prod_nullVar`, `rsp_main_junk_nullVar`, `rsp_main_junk_bound`.
* Thm E (a): `rsp_main_thmE` (exp form), `rsp_main_thmE_prod` (sharper product form, no orthonormality needed).
* Thm E (b): `rsp_main_cell` (generic frame), `rsp_main_cell_chirp`.
* Thm E (c): `rsp_main_count` (generic frame), `rsp_main_count_chirp` (no hypothesis on the chirp).

Proof plan: each theorem is `exact` of the corresponding package theorem (named in the docstring of each statement).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {π : Type*} [DecidableEq π]

/-- `rsp_prod_mlExt`. -/
theorem rsp_main_prod_mlExt {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (y : ι → ℝ) :
    mlExt (fun x => f x * g x) y = mlExt f y * mlExt g y := by
  exact rsp_prod_mlExt hAB hf hg y

/-- `rsp_prod_shift`. -/
theorem rsp_main_prod_shift {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (fun x => f x * g x) θ =
      shift μ f θ * mlExt g 0 + mlExt f 0 * shift μ g θ + shift μ f θ * shift μ g θ := by
  exact rsp_prod_shift hAB hf hg μ θ

/-- `rsp_junk_shift`. -/
theorem rsp_main_junk_shift {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (fun x => f x * centre g x) θ = (mlExt f 0 + shift μ f θ) * shift μ g θ := by
  exact rsp_junk_shift hAB hf hg μ θ

/-- `rsp_prod_nullVar`. -/
theorem rsp_main_prod_nullVar {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    nullVar (fun x => f x * g x) = (mlExt g 0) ^ 2 * nullVar f + rspSecond f * nullVar g := by
  exact rsp_prod_nullVar hAB hf hg

/-- `rsp_junk_nullVar`. -/
theorem rsp_main_junk_nullVar {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    nullVar (fun x => f x * centre g x) = rspSecond f * nullVar g := by
  exact rsp_junk_nullVar hAB hf hg

/-- `rsp_junk_bound`. -/
theorem rsp_main_junk_bound {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    |shift μ (fun x => f x * centre g x) θ| ≤
      Real.sqrt (nullVar (fun x => f x * centre g x)) * Real.sqrt (1 + rspRatio μ f θ ^ 2) *
        |rspRatio μ g θ| := by
  exact rsp_junk_bound hAB hf hg μ θ

/-- `rsp_thmE`. -/
theorem rsp_main_thmE (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) :
    |shift μ f θ| ≤ Real.sqrt (nullVar f) * Real.sqrt (Real.exp (rspFormSq e (μ θ)) - 1) := by
  exact rsp_thmE μ he hf θ

/-- `rsp_thmE_prod`. -/
theorem rsp_main_thmE_prod (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) :
    shift μ f θ ^ 2 ≤ (∏ i, (1 + rspProj e (μ θ) i ^ 2) - 1) * nullVar f := by
  exact rsp_thmE_prod μ hf θ

/-- `rsp_cell_mass`. -/
theorem rsp_main_cell (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) {K8 : ℝ} (hF : FrameBound μ 8 K8) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift μ f θ ^ 2)) ≤
      (r : ℝ) ^ 8 * K8 / Real.log (1 + τ ^ 2) ^ 8 := by
  exact rsp_cell_mass μ he hf hF hτ

/-- `rsp_count`. -/
theorem rsp_main_count (μ : Θ → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) (hK8 : 0 ≤ K8) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → ι → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (ι → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (ι → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread μ p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤ (T.card : ℝ) * (R : ℝ) ^ 8 * K8 := by
  exact rsp_count μ hF hK8 T r hr e he Φ hΦ p hp hc hN0 hσ hroot hsp

end Generic

section Chirp

variable {π : Type*} [DecidableEq π]

/-- `rsp_cell_chirp`. -/
theorem rsp_main_cell_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {r : ℕ} {e : Fin r → CIdx m → ℝ} (he : RspOrtho e)
    {f : (CIdx m → Bool) → ℝ} (hf : RspFormPiece e f) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift (chirpMean m h) f θ ^ 2)) ≤
      (r : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) / Real.log (1 + τ ^ 2) ^ 8 := by
  exact rsp_cell_chirp m hm h he hf hτ

/-- `rsp_count_chirp`. -/
theorem rsp_main_count_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → CIdx m → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (CIdx m → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (R : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  exact rsp_count_chirp m hm h T r hr e he Φ hΦ p hp hc hN0 hσ hroot hsp

end Chirp

end GwExponent.Algebra

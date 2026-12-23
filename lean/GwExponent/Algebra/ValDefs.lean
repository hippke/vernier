-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Feature/statistic schemes (VALIANT.md sect. 3): shared definitions (part B, FROZEN)

Source: `VALIANT.md` sect. 3.1-3.3. Builds on `GwExponent.Algebra.Defs`
(part A, frozen): `walsh`, `chi`, `mlExt`, `shift`, `nullVar`, `eθ`, `FrameBound`, `ChirpBoxCount8`.
Definitions only (no `sorry`); every analytic input stays an explicit hypothesis of the theorems.

## Conventions

* **Two bits per time index.** The index type of sign bits is `L × Fin 2` (time `l`, quadrature `q`);
  for the chirp `L = Fin (m³)` and `L × Fin 2 = CIdx m`. A Walsh set `S : Finset (L × Fin 2)` touches the
  times `tset S = S.image Prod.fst` (the `π(T)` of VALIANT.md 3.2).
* **Coefficient vectors.** `ofCoef a = ∑_S a_S χ_S` turns a Walsh coefficient vector into a cube function;
  `restrictW P f` keeps the Walsh coefficients of `f` on the sets with `P S` (the Hoeffding components
  of VALIANT.md 3.2 are `restrictW (fun S => tset S = U) f`). `smallPart f` (components on `≤ 2` times)
  and `largePart f` (components on `≥ 3` times) are `T^small`, `T^large` of the proof of Theorem 5.
* **Schemes.** `Scheme L D N`: `D` features `feat s` (cube functions) with declared time supports
  `supp s`, and `N` block statistics `stat b = const b + ∑_s coef b s · feat s` (real coefficients;
  complex schemes reduce to real ones with `2D` features and `2N` statistics, see `detects_of_complex`
  in `ValSplit`). Class `F(w)`: `Scheme.Local w` (every feature depends only on the bits at the at most `w`
  times of its support). Class `F_mono`: `Scheme.Mono` (every feature is a single Hoeffding component,
  i.e. all its Walsh sets touch the same set of times; true for Walsh characters and for the real and
  imaginary parts of monomials in `z_l`, `conj z_l`).
* **Criterion.** `Detects μ T c θ`: `Var₀ T > 0` and `|E_θ T - E₀ T| ≥ c √Var₀ T`. The condition
  `Var₀ T > 0` is **added** to VALIANT.md 3.1 item 3: without it a constant statistic detects every label
  (`0 ≥ 0`) and Theorem 5 is false (one statistic would suffice).
  `detected μ Sc c` is the set of labels detected by at least one statistic.
* **Lemma 4 count.** `qExp j = ⌈8/j⌉` (for `j ≥ 1`), `lCount K J δ = ∑_{j=1}^J K_j (J/δ)^{2 q_j}`, where
  `K_j` is a frame constant at word length `q_j · j ≥ 8`; the label count of Lemma 4 is
  `card Θ · lCount K J δ` (for the chirp `card Θ = m⁶ = n²` and `K_j = 729 C h^{2 q_j j}/m⁶`, `chirpK`).
* **Component weight.** `timeWeight y l = y_{l0}² + y_{l1}² + y_{l0}² y_{l1}²`
  (`= ∑_{∅ ≠ A ⊆ {l0,l1}} ∏_{i∈A} y_i²`), `chirpR2 m h = (h²/n)(1 + h²/(4n))` is the `r²` of VALIANT.md 3.2.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Coefficient vectors, restriction, detection -/

section Coef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube function with Walsh coefficients `a`: `x ↦ ∑_S a_S χ_S(x)`. -/
noncomputable def ofCoef (a : Finset ι → ℝ) (x : ι → Bool) : ℝ := ∑ S : Finset ι, a S * chi S x

/-- Keep the Walsh coefficients of `f` on the sets satisfying `P`, drop the others. -/
noncomputable def restrictW (P : Finset ι → Prop) [DecidablePred P] (f : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  ofCoef (fun S => if P S then walsh f S else 0)

/-- Per-statistic detection criterion (VALIANT.md 3.1 item 3, with `Var₀ > 0` added). -/
def Detects {Θ : Type*} (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) (θ : Θ) : Prop :=
  0 < nullVar f ∧ c * Real.sqrt (nullVar f) ≤ |shift μ f θ|

/-- `q_j = ⌈8/j⌉` for `j ≥ 1` (so that `q_j · j ≥ 8`). -/
def qExp (j : ℕ) : ℕ := (j + 7) / j

/-- `L_J(δ) / card Θ = ∑_{j=1}^J K_j (J/δ)^{2 q_j}` (VALIANT.md Lemma 4). -/
noncomputable def lCount (K : ℕ → ℝ) (J : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 J, K j * ((J : ℝ) / δ) ^ (2 * qExp j)

/-- Tensor power of word coefficients: `W ↦ ∏_{k<q} c(k-th block of W)`, blocks of length `j`
via `finProdFinEquiv : Fin q × Fin j ≃ Fin (q * j)`. -/
def tensorCoef {j : ℕ} (c : (Fin j → ι) → ℝ) (q : ℕ) (W : Fin (q * j) → ι) : ℝ :=
  ∏ k : Fin q, c (fun t => W (finProdFinEquiv (k, t)))

end Coef

/-! ### Times, features, schemes -/

section Times

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Times touched by a Walsh set. -/
def tset (S : Finset (L × Fin 2)) : Finset L := S.image Prod.fst

/-- `f` depends only on the bits at the times in `U`. -/
def DependsOnTimes (f : (L × Fin 2 → Bool) → ℝ) (U : Finset L) : Prop :=
  ∀ x x' : L × Fin 2 → Bool, (∀ i : L × Fin 2, i.1 ∈ U → x i = x' i) → f x = f x'

/-- `f` is a single Hoeffding component: all its non-zero Walsh coefficients sit on sets touching the
same set of times `U`. -/
def SingleComp (f : (L × Fin 2 → Bool) → ℝ) : Prop :=
  ∃ U : Finset L, ∀ S : Finset (L × Fin 2), walsh f S ≠ 0 → tset S = U

/-- `T^small`: Hoeffding components on at most two times. -/
noncomputable def smallPart (f : (L × Fin 2 → Bool) → ℝ) : (L × Fin 2 → Bool) → ℝ :=
  restrictW (fun S => (tset S).card ≤ 2) f

/-- `T^large`: Hoeffding components on at least three times. -/
noncomputable def largePart (f : (L × Fin 2 → Bool) → ℝ) : (L × Fin 2 → Bool) → ℝ :=
  restrictW (fun S => 3 ≤ (tset S).card) f

/-- `ρ_l = y_{l0}² + y_{l1}² + y_{l0}² y_{l1}²`. -/
def timeWeight (y : L × Fin 2 → ℝ) (l : L) : ℝ :=
  y (l, 0) ^ 2 + y (l, 1) ^ 2 + y (l, 0) ^ 2 * y (l, 1) ^ 2

/-- A scheme with `D` features and `N` linear block statistics (VALIANT.md 3.1). -/
structure Scheme (L : Type*) (D N : ℕ) where
  feat : Fin D → (L × Fin 2 → Bool) → ℝ
  supp : Fin D → Finset L
  coef : Fin N → Fin D → ℝ
  const : Fin N → ℝ

namespace Scheme

variable {D N : ℕ}

/-- Block statistic `T_b = κ_b + ∑_s Ξ_{b,s} f_s`. -/
def stat (Sc : Scheme L D N) (b : Fin N) (x : L × Fin 2 → Bool) : ℝ :=
  Sc.const b + ∑ s, Sc.coef b s * Sc.feat s x

/-- Class `F(w)`: every feature depends only on the bits of its support of at most `w` times. -/
def Local (Sc : Scheme L D N) (w : ℕ) : Prop :=
  ∀ s, (Sc.supp s).card ≤ w ∧ DependsOnTimes (Sc.feat s) (Sc.supp s)

/-- Class `F_mono`: every feature is a single Hoeffding component (`supp` is ignored). -/
def Mono (Sc : Scheme L D N) : Prop := ∀ s, SingleComp (Sc.feat s)

end Scheme

open Classical in
/-- Labels detected by at least one block statistic. -/
noncomputable def detected {Θ : Type*} [Fintype Θ] {D N : ℕ} (μ : Θ → L × Fin 2 → ℝ)
    (Sc : Scheme L D N) (c : ℝ) : Finset Θ :=
  univ.filter (fun θ => ∃ b, Detects μ (Sc.stat b) c θ)

end Times

/-! ### Chirp constants -/

/-- `r² = (h²/n)(1 + h²/(4n))`, `n = m³`. -/
noncomputable def chirpR2 (m : ℕ) (h : ℝ) : ℝ := h ^ 2 / (m : ℝ) ^ 3 * (1 + h ^ 2 / (4 * (m : ℝ) ^ 3))

/-- Chirp frame constant at word length `q_j · j` (from `chirp_frame`): `729 C h^{2 q_j j}/m⁶`. -/
noncomputable def chirpK (C : ℝ) (m : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  729 * C * h ^ (2 * (qExp j * j)) / (m : ℝ) ^ 6

end GwExponent.Algebra

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs
import GwExponent.Algebra.ValDefs

/-!
# Cut lemmas for arithmetic circuits with reuse: shared definitions (part `Cut`)

Sources: `LOWER.md` sect. 3.1-3.2 (Lemma 3.1, colour coding, Thm 3.2),
`CANCEL.md` sect. 1.1-1.3 (atomic cut norm `ν_R`, Prop 1.1, Thm 1.2) and sect. 3
(Lemma A, Lemma X), `DEGREE.md` sect. 2 (Lemma 2.1) and sect. 3 (Thm 3.3).
Definitions only, no theorems.

## Conventions (interface for the `Circ` part)

* **Tensors.** A degree-`j` tensor with rows `κ` (for circuits `κ = Fin j`, the colours) is a coefficient
  function `T : (κ → ι) → ℝ` on row words `w : κ → ι` (`w c` = the variable placed in row `c`).
  `tEval T y = ∑_w T w ∏_c y (w c)` is the polynomial it represents, `tNormSq T = ∑_w T w²`,
  `tNorm T = √(tNormSq T)`, `resp μ T = E_θ |T(μ_θ)|` (the functional `N1` of CANCEL sect. 1).
  `tEval`, `tNormSq` are defined for an arbitrary finite position type `α` (used for the two sides of a cut).
* **Colouring, set-multilinear.** `χ : ι → κ` assigns a row to each variable. `IsSection χ w`: every row
  `c` carries a variable of colour `c`. `SetML χ T`: `T` vanishes off sections, i.e. `T` is set-multilinear
  with rows = colour classes. For a set-multilinear `T`, distinct sections give distinct monomials, so
  `tNorm T` is the L2 (null) norm of the polynomial `tEval T` on the cube.
* **Cuts.** A cut is `A : Finset κ` (rows on one side). `RowsDep A g`: `g` depends only on the rows in `A`.
  `CutRankLE A R T`: `T w = ∑_{r < R} u_r(w) v_r(w)` with `u_r` depending only on the rows in `A` and
  `v_r` only on the rows in `Aᶜ` (flattening rank `≤ R`; this is the form a parse-tree decomposition
  `∑_g g ⊗ Q_g` produces directly). `Balanced A`: both sides have at least `|κ|/3` rows.
  `SideA A`, `SideB A` are the two sides as types, `splitW A` the bijection
  `(κ → ι) ≃ (SideA A → ι) × (SideB A → ι)`, `flat A T` the flattening matrix.
* **Frames on arbitrary position types.** `FrameBoundOn μ α K` is `FrameBound` (of `Defs`) with words
  `α → ι`; `FrameBound μ j K` is literally `FrameBoundOn μ (Fin j) K`. `FrameBoundSupp μ α P K` restricts
  the coefficients to words satisfying `P`. `IsSecOn g e w`: `g (w a) = e a` for every position `a`
  (sections on a side of a cut: `g = χ`, `e = Subtype.val`).
* **Decompositions, atomic cut norm.** `IsCutDecomp R T Ts A`: `T = ∑ₖ Ts k` and each `Ts k` has
  `CutRankLE (A k) R` on a balanced cut `A k`. `nuR R T` = infimum of `∑ₖ tNorm (Ts k)` over all such
  decompositions (CANCEL `ν_R`; `sInf ∅ = 0`, so every theorem about `nuR` is guarded by the existence of a
  decomposition, see `CutNu`).
* **Colour coding.** For `χ : ι → Fin j`: `colPart f χ y = ∑_{|S| = j, χ injective on S} f̂(S) y^S`
  (the colourful part `F_j^χ`), `colTensor f χ` its tensor (`f̂(image w)` on sections `w`).
* **Chirp scale.** `lamJ m h j = h^{2j} / (j! m⁶)` is LOWER's `λ_j` (`n = m³`, so `n² = m⁶`).
* **Lemma A / Lemma X.** `dPart a W y = ∑_{U ⊇ W} â(U) y^{U \ W}` is `(∂_W a)(y)`, `dNormSq a W = ‖∂_W a‖²`,
  `Homog a d`: all Walsh coefficients of `a` sit at sets of size `d`. `phiX Kf H u` is the per-side factor of
  Lemma X: `√(Kf u / u!)` for `u ≥ 8` (frame), `√(H^u / u!)` for `u ≤ 7` (pointwise bound).
* **Product lemma.** `DepOn A q`: the cube function `q` depends only on the coordinates in `A`;
  `centre q = q - E₀ q`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Tensors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Polynomial of a coefficient tensor on words `α → ι`: `∑_w T w ∏_a y (w a)`. -/
noncomputable def tEval {α : Type*} [Fintype α] [DecidableEq α] (T : (α → ι) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ w : α → ι, T w * ∏ a, y (w a)

/-- Squared coefficient norm `∑_w T w²`. -/
noncomputable def tNormSq {α : Type*} [Fintype α] [DecidableEq α] (T : (α → ι) → ℝ) : ℝ :=
  ∑ w : α → ι, T w ^ 2

/-- Coefficient norm `‖T‖`. -/
noncomputable def tNorm {α : Type*} [Fintype α] [DecidableEq α] (T : (α → ι) → ℝ) : ℝ :=
  Real.sqrt (tNormSq T)

/-- Response `E_θ |T(μ_θ)|`. -/
noncomputable def resp {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) (T : (α → ι) → ℝ) : ℝ :=
  eθ (fun θ => |tEval T (μ θ)|)

/-- Frame bound on words indexed by a finite position type `α`. -/
def FrameBoundOn (μ : Θ → ι → ℝ) (α : Type*) [Fintype α] [DecidableEq α] (K : ℝ) : Prop :=
  ∀ c : (α → ι) → ℝ, eθ (fun θ => tEval c (μ θ) ^ 2) ≤ K * tNormSq c

/-- Frame bound for coefficients supported on the words satisfying `P`. -/
def FrameBoundSupp (μ : Θ → ι → ℝ) (α : Type*) [Fintype α] [DecidableEq α] (P : (α → ι) → Prop)
    (K : ℝ) : Prop :=
  ∀ c : (α → ι) → ℝ, (∀ w, ¬ P w → c w = 0) → eθ (fun θ => tEval c (μ θ) ^ 2) ≤ K * tNormSq c

/-- Section condition with respect to a colour map `g` and position labels `e`. -/
def IsSecOn {α β : Type*} (g : ι → β) (e : α → β) (w : α → ι) : Prop := ∀ a, g (w a) = e a

end Tensors

section Cuts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Every row `c` carries a variable of colour `c`. -/
def IsSection (χ : ι → κ) (w : κ → ι) : Prop := ∀ c, χ (w c) = c

/-- Set-multilinear with rows = colour classes: `T` vanishes off sections. -/
def SetML (χ : ι → κ) (T : (κ → ι) → ℝ) : Prop := ∀ w, ¬ IsSection χ w → T w = 0

/-- `g` depends only on the rows in `A`. -/
def RowsDep (A : Finset κ) (g : (κ → ι) → ℝ) : Prop :=
  ∀ w w' : κ → ι, (∀ c ∈ A, w c = w' c) → g w = g w'

/-- Flattening rank across `(A | Aᶜ)` at most `R`, in decomposition form. -/
def CutRankLE (A : Finset κ) (R : ℕ) (T : (κ → ι) → ℝ) : Prop :=
  ∃ u v : Fin R → (κ → ι) → ℝ, (∀ r, RowsDep A (u r)) ∧ (∀ r, RowsDep Aᶜ (v r)) ∧
    ∀ w, T w = ∑ r, u r w * v r w

/-- Balanced cut: each side has at least a third of the rows. -/
def Balanced (A : Finset κ) : Prop :=
  Fintype.card κ ≤ 3 * A.card ∧ Fintype.card κ ≤ 3 * Aᶜ.card

/-- The rows in `A`, as a type. -/
abbrev SideA (A : Finset κ) := {c : κ // c ∈ A}

/-- The rows outside `A`, as a type. -/
abbrev SideB (A : Finset κ) := {c : κ // c ∉ A}

/-- Row words split along the cut. -/
def splitW (A : Finset κ) : (κ → ι) ≃ ((SideA A → ι) × (SideB A → ι)) :=
  Equiv.piEquivPiSubtypeProd (fun c => c ∈ A) (fun _ => ι)

/-- Flattening matrix of `T` across `(A | Aᶜ)`. -/
def flat (A : Finset κ) (T : (κ → ι) → ℝ) (a : SideA A → ι) (b : SideB A → ι) : ℝ :=
  T ((splitW A).symm (a, b))

/-- Section projection: keep the coefficients on sections only. -/
noncomputable def secProj (χ : ι → κ) (T : (κ → ι) → ℝ) (w : κ → ι) : ℝ := by
  classical
  exact if IsSection χ w then T w else 0

/-- `T = ∑ₖ Ts k`, each term of flattening rank `≤ R` on a balanced cut. -/
def IsCutDecomp (R : ℕ) (T : (κ → ι) → ℝ) {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ) :
    Prop :=
  T = ∑ k, Ts k ∧ ∀ k, Balanced (A k) ∧ CutRankLE (A k) R (Ts k)

/-- Atomic cut norm `ν_R(T)` (CANCEL sect. 1.1): infimum of `∑ₖ ‖Tₖ‖` over cut decompositions. -/
noncomputable def nuR (R : ℕ) (T : (κ → ι) → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (K : ℕ) (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ),
    IsCutDecomp R T Ts A ∧ ∑ k, tNorm (Ts k) = x}

end Cuts

section Colour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Colourful part `F_j^χ(y) = ∑_{|S| = j, χ injective on S} f̂(S) y^S`. -/
noncomputable def colPart {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) (y : ι → ℝ) : ℝ := by
  classical
  exact ∑ S ∈ ((univ : Finset ι).powersetCard j).filter (fun S : Finset ι => Set.InjOn χ (↑S : Set ι)),
    walsh f S * ∏ i ∈ S, y i

/-- Tensor of the colourful part: `f̂(image w)` on sections `w`, `0` elsewhere. -/
noncomputable def colTensor {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) (w : Fin j → ι) : ℝ := by
  classical
  exact if IsSection χ w then walsh f (univ.image w) else 0

/-- `λ_j = h^{2j} / (j! n²)` with `n = m³`. -/
noncomputable def lamJ (m : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  h ^ (2 * j) / ((j.factorial : ℝ) * (m : ℝ) ^ 6)

end Colour

section LemmaAX

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(∂_W a)(y) = ∑_{U ⊇ W} â(U) y^{U \ W}`. -/
noncomputable def dPart (a : (ι → Bool) → ℝ) (W : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ U ∈ (univ : Finset (Finset ι)).filter (fun U => W ⊆ U), walsh a U * ∏ i ∈ U \ W, y i

/-- `‖∂_W a‖² = ∑_{U ⊇ W} â(U)²`. -/
noncomputable def dNormSq (a : (ι → Bool) → ℝ) (W : Finset ι) : ℝ :=
  ∑ U ∈ (univ : Finset (Finset ι)).filter (fun U => W ⊆ U), walsh a U ^ 2

/-- `a` is homogeneous of degree `d`. -/
def Homog (a : (ι → Bool) → ℝ) (d : ℕ) : Prop := ∀ S : Finset ι, walsh a S ≠ 0 → S.card = d

/-- Per-side factor of Lemma X: frame constant for `u ≥ 8`, pointwise bound for `u ≤ 7`. -/
noncomputable def phiX (Kf : ℕ → ℝ) (H : ℝ) (u : ℕ) : ℝ :=
  if 8 ≤ u then Real.sqrt (Kf u / (u.factorial : ℝ)) else Real.sqrt (H ^ u / (u.factorial : ℝ))

/-- `q` depends only on the coordinates in `A`. -/
def DepOn (A : Finset ι) (q : (ι → Bool) → ℝ) : Prop :=
  ∀ x x' : ι → Bool, (∀ i ∈ A, x i = x' i) → q x = q x'

/-- Centred function `q - E₀ q`. -/
noncomputable def centre (q : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := q x - mlExt q 0

end LemmaAX

end GwExponent.Algebra

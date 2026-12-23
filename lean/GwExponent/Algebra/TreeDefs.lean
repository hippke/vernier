-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Tree tensor networks and top-down node splits: shared definitions (part `Tree`)

Source: `TREE.md` sect. 2 (Lemma 2.1, the isometric tree lemma) and sect. 4
(Def 4.1, Lemma 4.2, hypothesis (S), Lemma 4.3, Thm B, Cor B). Definitions only, no theorems.

## Size form (the central design decision)
TREE's node space `V(R) = span_g comp[g][R]` depends on the row set `R` only through `|R|` (row symmetry), and
`comp[g][R]` is a symmetric tensor. We therefore work with ONE space per size `k`:
`V_k = span_g gateTen C k g`, `gateTen C k g = (polI k).val C.gates g univ` (the polarised component of gate `g`
on all rows of `Fin k`; MLS/Spine semantics). A split class (TREE's size class `κ = (|F'|, sizes of 𝒦)`) is
represented by the representative datum whose free rows come first, followed by the children's rows:
words on `Fin k` are `catW h u v` (`u` free rows, `v` child rows, `h : f + k1 = k`).
The equivariant split maps `D^R_π` of TREE (S) enter only through their class representative `D_κ`:
since `V(univ)` consists of symmetric tensors and `y^{⊗k}` is symmetric, `x(y^{⊗k}) = ∑_κ ω_κ (D_κ x)(y^{⊗k})`
with `ω_κ` the number of data in the class. `SplitSys` asks exactly this, with `ω_κ` replaced by the
multinomial `w1 k f = C(k, f)` (one child) or `w2 k f k1 = C(k, f) C(k-f, k1)` (two ordered children); TREE's
(S) implies `SplitSys` with the same `N_s` (an unordered class with equal sizes is halved over the ordered pair).

## Objects
* `catW h u v`: word on `Fin k` from `u : Fin f → ι`, `v : Fin k1 → ι`, `h : f + k1 = k`.
* `contr h y T`: contraction of the first `f` rows of `T` with `y^{⊗f}` (TREE's `ι*`), a tensor on `Fin k1`.
* `InSpanG G x`: `x ∈ span G`. `InSpan2 G1 G2 z`: `z ∈ span G1 ⊗ span G2` (on `Fin (k1 + k2)`).
* `IsSplit1 f G T`: `T ∈ H_f ⊗ span G` (case 1 of Def 4.1, one big child);
  `IsSplit2 f G1 G2 T`: `T ∈ H_f ⊗ span G1 ⊗ span G2` (case 2, two big children).
* `SplitSys G b jhi Ns D1 D2`: hypothesis (S) in size form, for `2b + 16 ≤ k ≤ jhi`: case-1 classes
  `f ∈ [b, b+6]` (child size `k - f`), case-2 classes `f < b`, `k1 ∈ [8, k - f - 8]` (children `k1`, `k - f - k1`);
  the decomposition identity, the ranges and `ω_κ ‖D_κ x‖² ≤ N_s² ‖x‖²` on `V_k`.
* `TreeS C b jhi Ns`: (S) for the circuit's gate spans (maps existentially quantified, as in TREE).
* `betaSq ψ y = ∑_a ⟨ψ_a, y^{⊗n}⟩²` (`= ‖P_V y^{⊗n}‖²` for an orthonormal-or-zero basis `ψ` of `V`).
* `splitHS h y D ψ = ∑_a ‖ι* D ψ_a‖²`: squared Hilbert-Schmidt norm of `ι* ∘ D` on `span ψ` (isometric gauge).
* `splitHS1 k f y D ψ`: `splitHS` at the class `(k, f)` without a proof argument; `phiK ψ y k = √betaSq / √(k!)`.
* `treeEps c jhi = min 1 (c / (8 (jhi - 7)))`, `treeTau b jhi Ns H ε = (ε^{(3b+16)/8} / (2 b jhi Ns H²))²`,
  `kLeaf b = 2b + 16`.

## Tree lemma (TREE Lemma 2.1) for binary trees
`TShape`: leaves (`tag`, `k` rows) and nodes with `f` free rows and one or two children (the `tag` only makes
equal subtrees distinguishable). `rows` is the total row count (definitionally `f + rows c`, resp.
`f + (rows c1 + rows c2)`). Node spaces `V t : Fin s → Ten (rows t)`; `TNested V t`: every node space lies in
`H_f ⊗ (⊗ children's spaces)`. `nodeHS ψ y t`: the squared HS norm of the contraction of the free rows on the node
space (basis `ψ t`), `0` for leaves. `tGain ψ y hh t`: product over the nodes of `min (√(HS), hh^f)`, at leaves
`min (√betaSq, hh^k)`. `charged t`: number of nodes with `≥ 8` free rows (leaves: `≥ 8` rows).
-/

open Finset

namespace GwExponent.Algebra

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Word on `Fin k` from a free part `u` (rows `< f`) and a child part `v` (rows `≥ f`). -/
def catW {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) : Fin k → ι :=
  fun r => Fin.append u v (Fin.cast h.symm r)

/-- Contraction of the first `f` rows with `y^{⊗f}` (TREE's `ι*`). -/
noncomputable def contr {f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ) (T : (Fin k → ι) → ℝ) :
    (Fin k1 → ι) → ℝ :=
  fun v => ∑ u : Fin f → ι, T (catW h u v) * ∏ a, y (u a)

/-- `x` lies in the span of the family `G`. -/
def InSpanG {n s : ℕ} (G : Fin s → (Fin n → ι) → ℝ) (x : (Fin n → ι) → ℝ) : Prop :=
  ∃ c : Fin s → ℝ, ∀ w, x w = ∑ g, c g * G g w

/-- `z ∈ span G1 ⊗ span G2` on words `Fin.append v1 v2`. -/
def InSpan2 {s k1 k2 : ℕ} (G1 : Fin s → (Fin k1 → ι) → ℝ) (G2 : Fin s → (Fin k2 → ι) → ℝ)
    (z : (Fin (k1 + k2) → ι) → ℝ) : Prop :=
  ∃ c : Fin s → Fin s → ℝ, ∀ v1 v2, z (Fin.append v1 v2) = ∑ g1, ∑ g2, c g1 g2 * G1 g1 v1 * G2 g2 v2

/-- Case 1 of Def 4.1: `T ∈ H_f ⊗ span G` (free rows first). -/
def IsSplit1 {s k k1 : ℕ} (f : ℕ) (G : Fin s → (Fin k1 → ι) → ℝ) (T : (Fin k → ι) → ℝ) : Prop :=
  ∃ h : f + k1 = k, ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v, T (catW h u v) = ∑ g, Q g u * G g v

/-- Case 2 of Def 4.1: `T ∈ H_f ⊗ span G1 ⊗ span G2`. -/
def IsSplit2 {s k k1 k2 : ℕ} (f : ℕ) (G1 : Fin s → (Fin k1 → ι) → ℝ) (G2 : Fin s → (Fin k2 → ι) → ℝ)
    (T : (Fin k → ι) → ℝ) : Prop :=
  ∃ h : f + (k1 + k2) = k, ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
    T (catW h u (Fin.append v1 v2)) = ∑ g1, ∑ g2, Q g1 g2 u * G1 g1 v1 * G2 g2 v2

/-- `‖P_V y^{⊗n}‖²` in basis form: `∑_a ⟨ψ_a, y^{⊗n}⟩²`. -/
noncomputable def betaSq {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ a, tEval (ψ a) y ^ 2

/-- Squared Hilbert-Schmidt norm of `ι* ∘ D` on `span ψ` (`ψ` orthonormal-or-zero). -/
noncomputable def splitHS {s f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) (ψ : Fin s → (Fin k → ι) → ℝ) : ℝ :=
  ∑ a, tNormSq (contr h y (D (ψ a)))

/-- `splitHS` at the case-1 class `(k, f)` (child size `k - f`); `0` if `k < f`. -/
noncomputable def splitHS1 {s : ℕ} (k f : ℕ) (y : ι → ℝ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) (ψ : Fin s → (Fin k → ι) → ℝ) : ℝ :=
  if h : f ≤ k then splitHS (Nat.add_sub_of_le h) y D ψ else 0

/-- `Φ_k = ‖P_{V_k} y^{⊗k}‖ / √(k!)` for size-indexed bases `ψ k` (TREE Lemma 4.3). -/
noncomputable def phiK {s : ℕ} (ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (y : ι → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (betaSq (ψ k) y) / Real.sqrt (k.factorial : ℝ)

end Words

/-- Weight of a case-1 class: `C(k, f)` placements of the free rows. -/
def w1 (k f : ℕ) : ℕ := Nat.choose k f

/-- Weight of an ordered case-2 class: `C(k, f) C(k - f, k1)`. -/
def w2 (k f k1 : ℕ) : ℕ := Nat.choose k f * Nat.choose (k - f) k1

/-- Smallest split size `k_L = 2b + 16`; sizes `8 ≤ k < k_L` are leaves. -/
def kLeaf (b : ℕ) : ℕ := 2 * b + 16

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hypothesis (S) of TREE sect. 4 in size form (see the module docstring). -/
def SplitSys {s : ℕ} (G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (b jhi : ℕ) (Ns : ℝ)
    (D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)))
    (D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))) : Prop :=
  ∀ k, kLeaf b ≤ k → k ≤ jhi → ∀ x, InSpanG (G k) x →
    (∀ y : ι → ℝ, tEval x y =
        ∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * tEval (D1 k f x) y +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y) ∧
    (∀ f ∈ Icc b (b + 6), IsSplit1 f (G (k - f)) (D1 k f x) ∧
        (w1 k f : ℝ) * tNormSq (D1 k f x) ≤ Ns ^ 2 * tNormSq x) ∧
    (∀ f ∈ range b, ∀ k1 ∈ Icc 8 (k - f - 8),
        IsSplit2 f (G k1) (G (k - f - k1)) (D2 k f k1 x) ∧
        (w2 k f k1 : ℝ) * tNormSq (D2 k f k1 x) ≤ Ns ^ 2 * tNormSq x)

/-- Gate tensor on `k` rows: the polarised component of gate `g` on all rows of `Fin k` (TREE's `comp[g][R]`). -/
noncomputable def gateTen (C : Circuit ι) (k : ℕ) (g : Fin C.size) : (Fin k → ι) → ℝ :=
  (polI k).val C.gates g univ

/-- Hypothesis (S) for the circuit's full gate spans `V_k = span_g gateTen C k g`. -/
def TreeS (C : Circuit ι) (b jhi : ℕ) (Ns : ℝ) : Prop :=
  ∃ D1 D2, SplitSys (gateTen C) b jhi Ns D1 D2

end Split

/-- `ε = min 1 (c / (8 (jhi - 7)))` (TREE Thm B, `Wn = jhi - 7`). -/
noncomputable def treeEps (c : ℝ) (jhi : ℕ) : ℝ := min 1 (c / (8 * ((jhi : ℝ) - 7)))

/-- `τ = (ε^{(3b+16)/8} / (2 b jhi N_s H²))²` (TREE Thm B). -/
noncomputable def treeTau (b jhi : ℕ) (Ns H eps : ℝ) : ℝ :=
  (eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) / (2 * b * jhi * Ns * H ^ 2)) ^ 2

section Shapes

/-- Binary tree shapes with free rows at every node (`tag` distinguishes equal subtrees). -/
inductive TShape where
  | leaf (tag k : ℕ)
  | one (tag f : ℕ) (c : TShape)
  | two (tag f : ℕ) (c1 c2 : TShape)

/-- Total number of rows of a shape. -/
def TShape.rows : TShape → ℕ
  | .leaf _ k => k
  | .one _ f c => f + c.rows
  | .two _ f c1 c2 => f + (c1.rows + c2.rows)

/-- Number of charged nodes: nodes with `≥ 8` free rows, leaves with `≥ 8` rows. -/
def TShape.charged : TShape → ℕ
  | .leaf _ k => if 8 ≤ k then 1 else 0
  | .one _ f c => (if 8 ≤ f then 1 else 0) + c.charged
  | .two _ f c1 c2 => (if 8 ≤ f then 1 else 0) + (c1.charged + c2.charged)

/-- Number of nodes (leaves included). -/
def TShape.nodes : TShape → ℕ
  | .leaf _ _ => 1
  | .one _ _ c => 1 + c.nodes
  | .two _ _ c1 c2 => 1 + (c1.nodes + c2.nodes)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nesting: every node space lies in `H_f ⊗ (⊗ children's spaces)`. -/
def TNested {s : ℕ} (V : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) : TShape → Prop
  | .leaf _ _ => True
  | .one tag f c => (∀ g, ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v,
        V (.one tag f c) g (Fin.append u v) = ∑ g', Q g' u * V c g' v) ∧ TNested V c
  | .two tag f c1 c2 => (∀ g, ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
        V (.two tag f c1 c2) g (Fin.append u (Fin.append v1 v2)) =
          ∑ g1, ∑ g2, Q g1 g2 u * V c1 g1 v1 * V c2 g2 v2) ∧ TNested V c1 ∧ TNested V c2

/-- `ψ t` is an orthonormal-or-zero basis of `span (V t)` at every node of `t`. -/
def TBasis {s : ℕ} (V ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) : TShape → Prop
  | .leaf tag k => IsONZ (ψ (.leaf tag k)) ∧ (∀ a, InSpanG (V (.leaf tag k)) (ψ (.leaf tag k) a)) ∧
      ∀ g, InSpanG (ψ (.leaf tag k)) (V (.leaf tag k) g)
  | .one tag f c => (IsONZ (ψ (.one tag f c)) ∧ (∀ a, InSpanG (V (.one tag f c)) (ψ (.one tag f c) a)) ∧
      ∀ g, InSpanG (ψ (.one tag f c)) (V (.one tag f c) g)) ∧ TBasis V ψ c
  | .two tag f c1 c2 => (IsONZ (ψ (.two tag f c1 c2)) ∧
      (∀ a, InSpanG (V (.two tag f c1 c2)) (ψ (.two tag f c1 c2) a)) ∧
      ∀ g, InSpanG (ψ (.two tag f c1 c2)) (V (.two tag f c1 c2) g)) ∧ TBasis V ψ c1 ∧ TBasis V ψ c2

/-- Squared HS norm of the contraction of a node's free rows on its space (basis `ψ t`); `0` at leaves. -/
noncomputable def nodeHS {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) :
    TShape → ℝ
  | .leaf _ _ => 0
  | .one tag f c => ∑ a, tNormSq (fun v : Fin c.rows → ι =>
      ∑ u : Fin f → ι, ψ (.one tag f c) a (Fin.append u v) * ∏ i, y (u i))
  | .two tag f c1 c2 => ∑ a, tNormSq (fun v : Fin (c1.rows + c2.rows) → ι =>
      ∑ u : Fin f → ι, ψ (.two tag f c1 c2) a (Fin.append u v) * ∏ i, y (u i))

/-- Gain of a tree: product over the nodes of `min (√HS, hh^f)`, at leaves `min (√betaSq, hh^k)`. -/
noncomputable def tGain {s : ℕ} (ψ : (t : TShape) → Fin s → (Fin t.rows → ι) → ℝ) (y : ι → ℝ) (hh : ℝ) :
    TShape → ℝ
  | .leaf tag k => min (Real.sqrt (betaSq (ψ (.leaf tag k)) y)) (hh ^ k)
  | .one tag f c => min (Real.sqrt (nodeHS ψ y (.one tag f c))) (hh ^ f) * tGain ψ y hh c
  | .two tag f c1 c2 => min (Real.sqrt (nodeHS ψ y (.two tag f c1 c2))) (hh ^ f) *
      (tGain ψ y hh c1 * tGain ψ y hh c2)

end Shapes

end GwExponent.Algebra

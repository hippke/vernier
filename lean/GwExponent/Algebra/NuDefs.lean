-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Part `Nu`: the existence form of the norm hypothesis (NORMN.md), shared definitions

Source: `NORMN.md` sect. 1, 2, 3, 7. Definitions only, no theorems.

* `walshT f j`: the degree-`j` polarised Walsh tensor of an arbitrary cube function `f` (NORMN's `P_j` for a
  multilinear `p`): `walshT f j w = f̂(image w)` for injective `w`, else `0`. For a circuit with multilinear output
  it equals `polTensor C j` (`SpinePolEval.polTensor_eq`).
* `symT T` = `Sym T = (1/j!) ∑_π π_* T` (row symmetrisation), `w ↦ (1/j!) ∑_π T (w ∘ π)`.
* `TFrame ι j r` (NORMN Thm 3 "train frame", data only): prefix block lengths `ℓ 0, …, ℓ D` (`D + 1` levels), last
  block `b`, a row placement `e : Fin (pl ℓ D + b) ≃ Fin j` (so `pl ℓ D + b = j` is forced; `e` places the blocks
  `X_1, …, X_{d+1}` anywhere in `[j]`), generators `G t : Fin r → (Fin (pl ℓ t) → ι) → ℝ` (bond `≤ r`).
  `TFrame.Valid`: blocks `ℓ t ≥ 8` for `t ≤ D` and the nesting `W_{t+1} ⊆ W_t ⊗ H_{X_{t+1}}`.
  `TFrame.Mem F T`: `T ∈ V_F = W_D ⊗ H_{X_{D+1}}` (read through the placement).
  `TFrame.perm F π` = `π_* F` (placement composed with `π`): the `S_j`-action on frames.
* `NuDecomp P Fr N ε` (NORMN (N*) at one degree): `P = Sym(∑_{ρ, π} t_{ρ,π}) + E` with `t_{ρ,π} ∈ V_{π_* Fr ρ}`,
  `∑ ‖t_{ρ,π}‖ ≤ N`, `‖E‖ ≤ ε`. The family `{π_* Fr ρ}` is permutation-closed with at most `|Ω|` orbits; every
  permutation-closed family with `M` orbit representatives is of this form (unused frames get `t = 0`).
* Circuit's own spaces (NORMN sect. 1, MLS Lemma 3.1 (c)): `ownSpace C c T` iff
  `T ∈ W_{c,1} ⊗ H_{[j] \ S_1}` = `InSpan (bondGen C S_1 rest) s S_1`, `c = S_1 :: rest`.
  `shapes j d` = realised shapes (`(chains j d).image shapeOf`).
  `OwnDecomp C j d P N` (NORMN (N_opt), one chain per shape, prefix representatives):
  `P = Sym(∑_σ t_σ)` with `t_σ ∈ V_{canonChain σ}` and `∑ ‖t_σ‖ ≤ N`.
  `AllDecomp C j d P N` (NORMN Prop 2 `ν^all`, with `Sym` allowed): `P = Sym(∑_c t_c)`, `t_c ∈ V_c` for all chains.
* Prop 7: `NonCrossing S S'` (one of the four cells of the two cuts is empty).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section NuTensors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Degree-`j` polarised Walsh tensor: `f̂(image w)` on injective words, `0` otherwise. -/
noncomputable def walshT (f : (ι → Bool) → ℝ) (j : ℕ) (w : Fin j → ι) : ℝ :=
  if Function.Injective w then walsh f (univ.image w) else 0

/-- Row symmetrisation `Sym T = (1/j!) ∑_π π_* T`. -/
noncomputable def symT {j : ℕ} (T : (Fin j → ι) → ℝ) (w : Fin j → ι) : ℝ :=
  (∑ π : Equiv.Perm (Fin j), T (w ∘ π)) / (j.factorial : ℝ)

end NuTensors

/-- A train frame on `j` rows with bond `r` (data only; properties in `TFrame.Valid`). -/
structure TFrame (ι : Type*) (j r : ℕ) where
  /-- levels `0, …, D` -/
  D : ℕ
  /-- block lengths of the levels -/
  ℓ : ℕ → ℕ
  /-- length of the last (free) block -/
  b : ℕ
  /-- row placement -/
  e : Fin (pl ℓ D + b) ≃ Fin j
  /-- generators of the nested bond spaces -/
  G : (t : ℕ) → Fin r → (Fin (pl ℓ t) → ι) → ℝ

namespace TFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j r : ℕ}

/-- Blocks of at least 8 rows and nested bond spaces. -/
def Valid (F : TFrame ι j r) : Prop :=
  (∀ t ≤ F.D, 8 ≤ F.ℓ t) ∧
    ∀ t < F.D, ∀ g, ∃ R : Fin r → (Fin (F.ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, F.G (t + 1) g (Fin.append u v) = ∑ g', F.G t g' u * R g' v

/-- `T ∈ V_F = W_D ⊗ H_{last block}`, read through the placement `e`. -/
def Mem (F : TFrame ι j r) (T : (Fin j → ι) → ℝ) : Prop :=
  ∃ Q : Fin r → (Fin F.b → ι) → ℝ,
    ∀ u v, T (fun c => Fin.append u v (F.e.symm c)) = ∑ g, F.G F.D g u * Q g v

/-- The permuted frame `π_* F`. -/
def perm (F : TFrame ι j r) (π : Equiv.Perm (Fin j)) : TFrame ι j r :=
  { F with e := F.e.trans π }

end TFrame

section NuDecomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j r : ℕ} {Ω : Type*} [Fintype Ω]

/-- NORMN (N*) at one degree: `P = Sym(∑_{ρ,π} t_{ρ,π}) + E`, `t_{ρ,π} ∈ V_{π_* Fr ρ}`, costs `≤ N`, `‖E‖ ≤ ε`. -/
def NuDecomp (P : (Fin j → ι) → ℝ) (Fr : Ω → TFrame ι j r) (N ε : ℝ) : Prop :=
  ∃ (t : Ω → Equiv.Perm (Fin j) → (Fin j → ι) → ℝ) (Er : (Fin j → ι) → ℝ),
    (∀ ρ π, ((Fr ρ).perm π).Mem (t ρ π)) ∧
      (∀ w, P w = symT (fun w' => ∑ ρ, ∑ π, t ρ π w') w + Er w) ∧
        ∑ ρ, ∑ π, tNorm (t ρ π) ≤ N ∧ tNorm Er ≤ ε

end NuDecomp

section NuOwn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The circuit's own space `V_c = W_{c,1} ⊗ H_{[j] \ S_1}` of the chain `c = S_1 :: rest`. -/
def ownSpace (C : Circuit ι) (c : List (Finset (Fin j))) (T : (Fin j → ι) → ℝ) : Prop :=
  InSpan (fun h _ => bondGen C (c.headD ∅) c.tail h) C.size (c.headD ∅) T

/-- Realised shapes of depth `d` on `j` rows. -/
noncomputable def shapes (j d : ℕ) : Finset (List ℕ) := (chains j d).image (shapeOf (j := j))

/-- NORMN (N_opt): one prefix chain per shape, `P = Sym(∑_σ t_σ)`, `∑ ‖t_σ‖ ≤ N`. -/
def OwnDecomp (C : Circuit ι) (j d : ℕ) (P : (Fin j → ι) → ℝ) (N : ℝ) : Prop :=
  ∃ t : List ℕ → (Fin j → ι) → ℝ,
    (∀ σ ∈ shapes j d, ownSpace C (canonChain j σ) (t σ)) ∧
      (∀ w, P w = symT (fun w' => ∑ σ ∈ shapes j d, t σ w') w) ∧
        ∑ σ ∈ shapes j d, tNorm (t σ) ≤ N

/-- NORMN Prop 2 `ν^all` (with `Sym`): `P = Sym(∑_c t_c)`, `t_c ∈ V_c` for every chain. -/
def AllDecomp (C : Circuit ι) (j d : ℕ) (P : (Fin j → ι) → ℝ) (N : ℝ) : Prop :=
  ∃ t : List (Finset (Fin j)) → (Fin j → ι) → ℝ,
    (∀ c ∈ chains j d, ownSpace C c (t c)) ∧
      (∀ w, P w = symT (fun w' => ∑ c ∈ chains j d, t c w') w) ∧
        ∑ c ∈ chains j d, tNorm (t c) ≤ N

end NuOwn

/-- Two cuts `(S | Sᶜ)`, `(S' | S'ᶜ)` do not cross: one of the four cells is empty. -/
def NonCrossing {j : ℕ} (S S' : Finset (Fin j)) : Prop :=
  Disjoint S S' ∨ S ⊆ S' ∨ S' ⊆ S ∨ S ∪ S' = univ

end GwExponent.Algebra

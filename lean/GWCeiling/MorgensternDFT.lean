-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Algebra.Field.GeomSum

/-!
# Morgenstern (1973) & Bürgisser–Lotz (A1a / A1b) Linear-Circuit Lower Bounds

This file formalises:
1. **Linear-circuit model (`LinearCircuit`)** over a normed field `𝕜` (`ℝ` or `ℂ`) with
 `c`-bounded binary linear gates `g(u, v) = α • u + β • v` (`‖α‖ ≤ c`, `‖β‖ ≤ c`),
 together with its exact semantic correspondence to row vectors (`eval_eq_dotProduct`,
 `Computes.exists_wireVec_eq`).
2. **Generalized `r`-volume growth & Morgenstern determinant growth**
 (`LinearCircuit.rVol_le`, `LinearCircuit.norm_det_le`):
 any `r × n` submatrix of wires has `r`-volume `≤ (2 * c) ^ k`, and in particular any
 `n × n` matrix computed by a `c`-bounded circuit with `k` gates satisfies
 `‖A.det‖ ≤ (2 * c) ^ k`.
3. **Theorem A1a (Morgenstern 1973, exact unnormalized DFT):**
 - Complex unnormalized DFT `dftMatrix N`: `IsHadamard`, `‖(dftMatrix N).det‖ = N ^ (N / 2)`,
 and every `c`-bounded complex linear circuit (`1 / 2 < c`) computing `dftMatrix N`
 requires `k ≥ (N / 2) * log₂ N / log₂ (2 * c)` gates (specialised to `c = 1` and `c = 2`).
 - Real `2N × 2N` unnormalized DFT `dftRealMatrix N`: `|(dftRealMatrix N).det| = N ^ N`,
 and every `c`-bounded real linear circuit (`1 / 2 < c`) computing `dftRealMatrix N`
 requires `k ≥ N * log₂ N / log₂ (2 * c)` real gates, giving the Fig. 1 two-detector
 bound `C_ops ≥ 2 * N * (log₂ N / log₂ (2 * c) + 1)`.
4. **Theorem A1b (Approximate / mismatched frequency-covering banks, Bürgisser–Lotz +
 Mirsky/Hoffman–Wielandt):**
 - Cauchy–Binet formula (`det_mul_eq_sum_submatrix_det`, `re_det_mul_conjTranspose_eq_rVolSq`)
 and principal-minor / eigenvalue elementary symmetric identity.
 - Mirsky / Hoffman–Wielandt singular-value perturbation against `dftMatrix N`:
 `∑ i, (σ_i - √N)^2 ≤ ‖D B - F_N‖_F^2`.
 - Phase-aligned Frobenius error bound from mismatch `≤ μ` under unnormalized rows
 `‖b_k‖₂ = √N`, Markov counting of large singular values, and complete complex and
 real `2N × 2N` lower bounds matching `NOTES_v2.md` §3.1 Theorem A1b.

**Scope & normalisation note:** Both A1a and A1b require the unnormalized DFT / template-bank
scaling `‖b_k‖₂ = √N` (unitarily normalized scaling `‖b_k‖₂ = 1` collapses the determinant and
singular values to `1`) and apply to full-span coherent multi-output linear stages.
-/

open scoped Matrix ComplexConjugate BigOperators
open Matrix Finset

namespace GWCeiling.Morgenstern

/-! ## Section 1: Bounded-Coefficient Linear Circuits -/

/-- A binary linear gate over `𝕜` combining two earlier wires among `m` available wires:
`out = coeff₁ • wire[src₁] + coeff₂ • wire[src₂]`. -/
structure LinearGate (𝕜 : Type*) (m : ℕ) where
  src₁ : Fin m
  src₂ : Fin m
  coeff₁ : 𝕜
  coeff₂ : 𝕜

/-- A gate is `c`-bounded if both scalar coefficients have norm at most `c`. -/
def LinearGate.Bounded {𝕜 : Type*} [Norm 𝕜] (c : ℝ) {m : ℕ} (g : LinearGate 𝕜 m) : Prop :=
  ‖g.coeff₁‖ ≤ c ∧ ‖g.coeff₂‖ ≤ c

/-- A straight-line linear circuit on `n` input wires with `k` binary linear gates,
producing `n + k` total wires indexed by `Fin (n + k)`. -/
inductive LinearCircuit (𝕜 : Type*) (n : ℕ) : ℕ → Type _ where
  | nil : LinearCircuit 𝕜 n 0
  | snoc {k : ℕ} (C : LinearCircuit 𝕜 n k) (g : LinearGate 𝕜 (n + k)) :
      LinearCircuit 𝕜 n (k + 1)

namespace LinearCircuit

/-- Every gate in the circuit has coefficients of norm at most `c`. -/
def Bounded {𝕜 : Type*} [Norm 𝕜] (c : ℝ) {n : ℕ} :
    ∀ {k : ℕ}, LinearCircuit 𝕜 n k → Prop
  | _, .nil => True
  | _, .snoc C g => C.Bounded c ∧ g.Bounded c

/-- Semantic evaluation of all `n + k` wires of a linear circuit on an input vector `x`. -/
def eval {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} :
    ∀ {k : ℕ}, LinearCircuit 𝕜 n k → (Fin n → 𝕜) → (Fin (n + k) → 𝕜)
  | _, .nil, x => x
  | _, .snoc C g, x =>
      Fin.lastCases
        (g.coeff₁ * C.eval x g.src₁ + g.coeff₂ * C.eval x g.src₂)
        (C.eval x)

/-- Coefficient row vector in `𝕜^n` representing the linear functional computed at each wire. -/
def wireVec {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    ∀ {k : ℕ}, LinearCircuit 𝕜 n k → Fin (n + k) → (Fin n → 𝕜)
  | _, .nil, i => Pi.single i (1 : 𝕜)
  | _, .snoc C g, i =>
      Fin.lastCases
        (g.coeff₁ • C.wireVec g.src₁ + g.coeff₂ • C.wireVec g.src₂)
        C.wireVec i

@[simp]
lemma wireVec_nil {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} (i : Fin n) :
    (LinearCircuit.nil (𝕜 := 𝕜) (n := n)).wireVec i = Pi.single i (1 : 𝕜) := rfl

@[simp]
lemma wireVec_snoc_last {𝕜 : Type*} [CommRing 𝕜] {n k : ℕ}
    (C : LinearCircuit 𝕜 n k) (g : LinearGate 𝕜 (n + k)) :
    (C.snoc g).wireVec (Fin.last (n + k)) =
      g.coeff₁ • C.wireVec g.src₁ + g.coeff₂ • C.wireVec g.src₂ := by
  simp [wireVec]

@[simp]
lemma wireVec_snoc_castSucc {𝕜 : Type*} [CommRing 𝕜] {n k : ℕ}
    (C : LinearCircuit 𝕜 n k) (g : LinearGate 𝕜 (n + k)) (i : Fin (n + k)) :
    (C.snoc g).wireVec i.castSucc = C.wireVec i := by
  simp [wireVec]

/-- Exact semantic soundness: every wire evaluates to the dot product of its coefficient vector
with the input vector `x`. -/
theorem eval_eq_dotProduct {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    ∀ {k : ℕ} (C : LinearCircuit 𝕜 n k) (x : Fin n → 𝕜) (w : Fin (n + k)),
      C.eval x w = C.wireVec w ⬝ᵥ x
  | _, .nil, x, w => by
      simp [eval, wireVec, dotProduct, Pi.single_apply]
  | _, .snoc C g, x, w => by
      refine Fin.lastCases ?_ (fun i => ?_) w
      · simp [eval, wireVec, add_dotProduct, smul_dotProduct, eval_eq_dotProduct C x]
      · simp [eval, wireVec, eval_eq_dotProduct C x]

/-- A circuit `C` computes a linear map `A : Matrix (Fin m) (Fin n) 𝕜` if there is a choice
of output wires `out : Fin m → Fin (n + k)` whose semantic evaluations agree with `A *ᵥ x`
for every input vector `x : Fin n → 𝕜`. -/
def Computes {𝕜 : Type*} [CommRing 𝕜] {m n k : ℕ}
    (C : LinearCircuit 𝕜 n k) (A : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  ∃ out : Fin m → Fin (n + k), ∀ (x : Fin n → 𝕜) (i : Fin m), C.eval x (out i) = (A *ᵥ x) i

/-- Extensional soundness: if `C` computes `A`, then every row of `A` equals the coefficient
vector of the corresponding output wire. -/
theorem Computes.exists_wireVec_eq {𝕜 : Type*} [CommRing 𝕜] {m n k : ℕ}
    {C : LinearCircuit 𝕜 n k} {A : Matrix (Fin m) (Fin n) 𝕜} (h : C.Computes A) :
    ∃ out : Fin m → Fin (n + k), ∀ i : Fin m, A i = C.wireVec (out i) := by
  rcases h with ⟨out, hout⟩
  refine ⟨out, fun i => ?_⟩
  funext j
  have h1 := hout (Pi.single j (1 : 𝕜)) i
  rw [eval_eq_dotProduct] at h1
  simpa [mulVec_single_one, dotProduct, Pi.single_apply] using h1.symm

end LinearCircuit

/-! ## Section 2: `r`-Volume & Morgenstern Determinant-Growth Lemma -/

section VolumeGrowth

/-- The index type of `r`-element subsets of `Fin n`. -/
abbrev SubsetsOfCard (n r : ℕ) := {J : Finset (Fin n) // J.card = r}

/-- Squared `r`-dimensional volume of an `r × n` matrix `M`, defined as the sum of squared
norms of all `r × r` maximal minors `det(M[:, J])`. -/
noncomputable def rVolSq {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) : ℝ :=
  ∑ J : SubsetsOfCard n r, ‖(M.submatrix id (J.1.orderEmbOfFin J.2)).det‖ ^ 2

/-- The `r`-dimensional volume `√(rVolSq M)` of an `r × n` matrix `M`. -/
noncomputable def rVol {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) : ℝ :=
  Real.sqrt (rVolSq M)

lemma rVolSq_nonneg {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) : 0 ≤ rVolSq M :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rVol_nonneg {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) : 0 ≤ rVol M :=
  Real.sqrt_nonneg _

lemma rVol_sq {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) : (rVol M) ^ 2 = rVolSq M :=
  Real.sq_sqrt (rVolSq_nonneg M)

/-- When `r = n`, the `n`-volume of a square `n × n` matrix equals `‖M.det‖`. -/
lemma rVol_eq_norm_det {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) : rVol M = ‖M.det‖ := by
  have huniq : ∀ J : SubsetsOfCard n n, J = ⟨Finset.univ, Finset.card_fin n⟩ := by
    intro ⟨J, hJ⟩
    ext1
    exact Finset.eq_univ_of_card J (by simpa using hJ)
  have hsub : M.submatrix id ((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = M := by
    ext i j
    simp only [submatrix_apply, id_eq]
    have hmono : ∀ k : Fin n,
        ((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) k = k := by
      have huniqEmb :=
        Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (Finset.card_fin n)
          (f := (id : Fin n → Fin n)) (fun _ => Finset.mem_univ _) strictMono_id
      intro k
      exact (congrFun huniqEmb k).symm
    rw [hmono j]
  unfold rVol rVolSq
  rw [Finset.sum_eq_single ⟨Finset.univ, Finset.card_fin n⟩]
  · rw [hsub, Real.sqrt_sq (norm_nonneg _)]
  · intro J _ hne
    exact absurd (huniq J) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- If two rows of `M` coincide, then `rVol M = 0`. -/
lemma rVol_eq_zero_of_row_eq {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) 𝕜) {p q : Fin r} (hpq : p ≠ q) (hrow : M p = M q) :
    rVol M = 0 := by
  unfold rVol rVolSq
  have hzero : ∀ J : SubsetsOfCard n r,
      ‖(M.submatrix id (J.1.orderEmbOfFin J.2)).det‖ ^ 2 = 0 := by
    intro J
    have hd : (M.submatrix id (J.1.orderEmbOfFin J.2)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hpq
      funext j
      simp [submatrix_apply, congrFun hrow _]
    simp [hd]
  simp [hzero]

/-- Base case (`k = 0`): any `r`-row matrix of standard basis vectors has `rVol ≤ 1`. -/
lemma rVol_stdBasis_le_one {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (f : Fin r → Fin n) :
    rVol (Matrix.of fun p : Fin r => Pi.single (f p) (1 : 𝕜)) ≤ 1 := by
  by_cases hinj : Function.Injective f
  · let J₀ : Finset (Fin n) := Finset.univ.image f
    have hJ₀_card : J₀.card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let J₀' : SubsetsOfCard n r := ⟨J₀, hJ₀_card⟩
    have hsum : rVolSq (Matrix.of fun p : Fin r => Pi.single (f p) (1 : 𝕜)) = 1 := by
      unfold rVolSq
      rw [Finset.sum_eq_single J₀']
      · -- For J = J₀, the submatrix is a permutation matrix of the identity
        let e : Fin r ≃ Fin r :=
          Equiv.ofBijective
            (fun p => (J₀.orderIsoOfFin hJ₀_card).symm ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩)
            (by
              constructor
              · intro p q hpq
                have := (J₀.orderIsoOfFin hJ₀_card).symm.injective hpq
                exact hinj (congrArg Subtype.val this)
              · intro j
                have hjmem : (J₀.orderIsoOfFin hJ₀_card j).1 ∈ J₀ := (J₀.orderIsoOfFin hJ₀_card j).2
                rcases Finset.mem_image.mp hjmem with ⟨p, _, hp⟩
                refine ⟨p, ?_⟩
                apply (J₀.orderIsoOfFin hJ₀_card).injective
                apply Subtype.ext
                simpa [OrderIso.apply_symm_apply] using hp)
        have hmat :
            (Matrix.of fun p : Fin r => Pi.single (f p) (1 : 𝕜)).submatrix id
              (J₀.orderEmbOfFin hJ₀_card) =
            (1 : Matrix (Fin r) (Fin r) 𝕜).submatrix e id := by
          ext p j
          simp only [submatrix_apply, id_eq, Matrix.of_apply, Matrix.one_apply, Pi.single_apply]
          have hiff : (J₀.orderEmbOfFin hJ₀_card j = f p) ↔ (e p = j) := by
            constructor
            · intro h
              change (J₀.orderIsoOfFin hJ₀_card).symm ⟨f p, _⟩ = j
              apply (J₀.orderIsoOfFin hJ₀_card).injective
              apply Subtype.ext
              rw [OrderIso.apply_symm_apply]
              exact h.symm
            · intro h
              have h' : (J₀.orderIsoOfFin hJ₀_card) (e p) = J₀.orderIsoOfFin hJ₀_card j :=
                congrArg (J₀.orderIsoOfFin hJ₀_card) h
              have hval : ((J₀.orderIsoOfFin hJ₀_card) (e p)).1 = f p := by
                have happ := (J₀.orderIsoOfFin hJ₀_card).apply_symm_apply
                  ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩
                exact congrArg Subtype.val happ
              have hval2 : ((J₀.orderIsoOfFin hJ₀_card) j).1 = J₀.orderEmbOfFin hJ₀_card j := rfl
              rw [← hval2, ← h', hval]
          by_cases h : e p = j
          · simp [hiff.mpr h, h]
          · simp [mt hiff.mp h, h]
        rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
        have hsign : ‖((Equiv.Perm.sign e : ℤ) : 𝕜)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
        simp [hsign]
      · intro J _ hne
        have hnot : ¬ J₀ ⊆ J.1 := by
          intro hsub
          apply hne
          ext1
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [J.2, hJ₀_card])).symm
        rcases Finset.not_subset.mp hnot with ⟨x, hxJ₀, hxnot⟩
        rcases Finset.mem_image.mp hxJ₀ with ⟨p, _, rfl⟩
        have hzero : ((Matrix.of fun q : Fin r => Pi.single (f q) (1 : 𝕜)).submatrix id
            (J.1.orderEmbOfFin J.2)).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero p
          intro j
          simp only [submatrix_apply, id_eq, Matrix.of_apply, Pi.single_apply]
          have hmem : J.1.orderEmbOfFin J.2 j ∈ J.1 := Finset.orderEmbOfFin_mem J.1 J.2 j
          have hneq : J.1.orderEmbOfFin J.2 j ≠ f p := fun heq => hxnot (heq ▸ hmem)
          simp [hneq]
        simp [hzero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    unfold rVol
    rw [hsum, Real.sqrt_one]
  · unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨p, q, hfpq, hpq⟩
    have h0 := rVol_eq_zero_of_row_eq (Matrix.of fun i : Fin r => Pi.single (f i) (1 : 𝕜)) hpq
      (by funext j; simp [hfpq])
    rw [h0]
    exact zero_le_one

/-- `L²` triangle inequality for sums of squares of norms in a normed field. -/
private lemma sqrt_sum_sq_add_smul_le {ι 𝕜 : Type*} [NormedField 𝕜]
    (s : Finset ι) (α β : 𝕜) (u v : ι → 𝕜) :
    Real.sqrt (∑ i ∈ s, ‖α * u i + β * v i‖ ^ 2) ≤
      ‖α‖ * Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + ‖β‖ * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have h1 : ∀ i ∈ s, ‖α * u i + β * v i‖ ^ 2 ≤ (‖α‖ * ‖u i‖ + ‖β‖ * ‖v i‖) ^ 2 := by
    intro i _
    have htri : ‖α * u i + β * v i‖ ≤ ‖α‖ * ‖u i‖ + ‖β‖ * ‖v i‖ := by
      calc ‖α * u i + β * v i‖
          ≤ ‖α * u i‖ + ‖β * v i‖ := norm_add_le _ _
        _ = ‖α‖ * ‖u i‖ + ‖β‖ * ‖v i‖ := by simp [norm_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : ∑ i ∈ s, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun i : ι => ‖u i‖) (fun i : ι => ‖v i‖)
    have hnonneg : 0 ≤ ∑ i ∈ s, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hA : 0 ≤ ‖α‖ * Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + ‖β‖ * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
    positivity
  refine Real.sqrt_le_iff.mpr ⟨hA, ?_⟩
  calc ∑ i ∈ s, ‖α * u i + β * v i‖ ^ 2
      ≤ ∑ i ∈ s, (‖α‖ * ‖u i‖ + ‖β‖ * ‖v i‖) ^ 2 := Finset.sum_le_sum fun i hi => h1 i hi
    _ = ‖α‖ ^ 2 * (∑ i ∈ s, ‖u i‖ ^ 2) + 2 * ‖α‖ * ‖β‖ * (∑ i ∈ s, ‖u i‖ * ‖v i‖) +
          ‖β‖ ^ 2 * (∑ i ∈ s, ‖v i‖ ^ 2) := by
        simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ‖α‖ ^ 2 * (∑ i ∈ s, ‖u i‖ ^ 2) +
          2 * ‖α‖ * ‖β‖ * (Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) +
          ‖β‖ ^ 2 * (∑ i ∈ s, ‖v i‖ ^ 2) := by
        gcongr
    _ = (‖α‖ * Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + ‖β‖ * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ 2 := by
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        ring

/-- Determinant linearity along a single row for arbitrary column submatrices. -/
private lemma det_submatrix_linear_comb_row {𝕜 : Type*} [CommRing 𝕜] {r n : ℕ}
    (M M₁ M₂ : Matrix (Fin r) (Fin n) 𝕜) (e : Fin r → Fin n) (p₀ : Fin r) (α β : 𝕜)
    (hrow : M p₀ = α • M₁ p₀ + β • M₂ p₀)
    (h1 : ∀ p, p ≠ p₀ → M p = M₁ p)
    (h2 : ∀ p, p ≠ p₀ → M p = M₂ p) :
    (M.submatrix id e).det =
      α * (M₁.submatrix id e).det + β * (M₂.submatrix id e).det := by
  let A₁ := M₁.submatrix id e
  let A₂ := M₂.submatrix id e
  have hupd : M.submatrix id e = A₁.updateRow p₀ (α • A₁ p₀ + β • A₂ p₀) := by
    ext p j
    by_cases hp : p = p₀
    · subst hp
      rw [Matrix.updateRow_self]
      have := congrFun hrow (e j)
      simpa [A₁, A₂, submatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    · change M p (e j) = (A₁.updateRow p₀ (α • A₁ p₀ + β • A₂ p₀)) p j
      rw [Matrix.updateRow_ne hp]
      exact congrFun (h1 p hp) (e j)
  have hA2 : A₁.updateRow p₀ (A₂ p₀) = A₂ := by
    ext p j
    by_cases hp : p = p₀
    · subst hp; simp
    · rw [Matrix.updateRow_ne hp]
      exact congrFun ((h1 p hp).symm.trans (h2 p hp)) (e j)
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, hA2]

/-- If `M` agrees with `M₁` and `M₂` on all rows `p ≠ p₀` and row `p₀` of `M` is
`α • M₁ p₀ + β • M₂ p₀`, then `rVol M ≤ ‖α‖ * rVol M₁ + ‖β‖ * rVol M₂`. -/
lemma rVol_linear_comb_row_le {𝕜 : Type*} [NormedField 𝕜] {r n : ℕ}
    (M M₁ M₂ : Matrix (Fin r) (Fin n) 𝕜) (p₀ : Fin r) (α β : 𝕜)
    (hrow : M p₀ = α • M₁ p₀ + β • M₂ p₀)
    (h1 : ∀ p, p ≠ p₀ → M p = M₁ p)
    (h2 : ∀ p, p ≠ p₀ → M p = M₂ p) :
    rVol M ≤ ‖α‖ * rVol M₁ + ‖β‖ * rVol M₂ := by
  have hdet : ∀ J : SubsetsOfCard n r,
      (M.submatrix id (J.1.orderEmbOfFin J.2)).det =
        α * (M₁.submatrix id (J.1.orderEmbOfFin J.2)).det +
        β * (M₂.submatrix id (J.1.orderEmbOfFin J.2)).det :=
    fun J => det_submatrix_linear_comb_row M M₁ M₂ (J.1.orderEmbOfFin J.2) p₀ α β hrow h1 h2
  unfold rVol rVolSq
  have hsum :
      (∑ J : SubsetsOfCard n r, ‖(M.submatrix id (J.1.orderEmbOfFin J.2)).det‖ ^ 2) =
      ∑ J : SubsetsOfCard n r,
        ‖α * (M₁.submatrix id (J.1.orderEmbOfFin J.2)).det +
         β * (M₂.submatrix id (J.1.orderEmbOfFin J.2)).det‖ ^ 2 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hdet J]
  rw [hsum]
  exact sqrt_sum_sq_add_smul_le Finset.univ α β
    (fun J : SubsetsOfCard n r => (M₁.submatrix id (J.1.orderEmbOfFin J.2)).det)
    (fun J : SubsetsOfCard n r => (M₂.submatrix id (J.1.orderEmbOfFin J.2)).det)

/-- **Bürgisser–Lotz / Morgenstern volume-growth lemma:**
For any `c`-bounded linear circuit `C` with `k` gates (`1 ≤ 2 * c`) and any choice of `r` wires
`f : Fin r → Fin (n + k)`, the `r`-volume of the resulting `r × n` wire matrix is at most
`(2 * c) ^ k`. -/
theorem LinearCircuit.rVol_le {𝕜 : Type*} [NormedField 𝕜] {n r : ℕ} {c : ℝ}
    (hc : 1 ≤ 2 * c) :
    ∀ {k : ℕ} (C : LinearCircuit 𝕜 n k), C.Bounded c →
      ∀ f : Fin r → Fin (n + k),
        rVol (Matrix.of fun p : Fin r => C.wireVec (f p)) ≤ (2 * c) ^ k
  | 0, .nil, _, f => by
      simpa using rVol_stdBasis_le_one (𝕜 := 𝕜) f
  | k + 1, .snoc C g, ⟨hC, hg⟩, f => by
      have h2c_nonneg : 0 ≤ 2 * c := by linarith
      let lastIdx : Fin (n + k + 1) := Fin.last (n + k)
      let S : Finset (Fin r) := Finset.univ.filter fun p => f p = lastIdx
      by_cases hS0 : S.card = 0
      · -- Case 1: the new wire is not used among the r rows
        have hne : ∀ p : Fin r, f p ≠ lastIdx := by
          intro p hp
          have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
          have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
          omega
        let f' : Fin r → Fin (n + k) := fun p => (f p).castPred (hne p)
        have hmat :
            (Matrix.of fun p : Fin r => (C.snoc g).wireVec (f p)) =
            (Matrix.of fun p : Fin r => C.wireVec (f' p)) := by
          ext p j
          simp only [Matrix.of_apply, f']
          have hcast : ((f p).castPred (hne p)).castSucc = f p := Fin.castSucc_castPred (f p) (hne p)
          conv_lhs => rw [← hcast]
          rw [LinearCircuit.wireVec_snoc_castSucc]
        rw [hmat]
        calc rVol (Matrix.of fun p : Fin r => C.wireVec (f' p))
            ≤ (2 * c) ^ k := LinearCircuit.rVol_le hc C hC f'
          _ = (2 * c) ^ k * 1 := (mul_one _).symm
          _ ≤ (2 * c) ^ k * (2 * c) := by gcongr
          _ = (2 * c) ^ (k + 1) := by rw [pow_succ]
      · by_cases hS1 : S.card = 1
        · -- Case 2: the new wire appears exactly once, at row p₀
          rcases Finset.card_eq_one.mp hS1 with ⟨p₀, hp₀S⟩
          have hp₀_mem : p₀ ∈ S := hp₀S ▸ Finset.mem_singleton_self p₀
          have hp₀ : f p₀ = lastIdx := (Finset.mem_filter.mp hp₀_mem).2
          have hne : ∀ p : Fin r, p ≠ p₀ → f p ≠ lastIdx := by
            intro p hp hfp
            have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩
            rw [hp₀S, Finset.mem_singleton] at hmem
            exact hp hmem
          let f₁ : Fin r → Fin (n + k) := fun p =>
            if h : p = p₀ then g.src₁ else (f p).castPred (hne p h)
          let f₂ : Fin r → Fin (n + k) := fun p =>
            if h : p = p₀ then g.src₂ else (f p).castPred (hne p h)
          have htri :
              rVol (Matrix.of fun p : Fin r => (C.snoc g).wireVec (f p)) ≤
                ‖g.coeff₁‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₁ p)) +
                ‖g.coeff₂‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₂ p)) := by
            refine rVol_linear_comb_row_le _ _ _ p₀ g.coeff₁ g.coeff₂ ?_ ?_ ?_
            · funext j
              simp [f₁, f₂, hp₀, lastIdx]
            · intro p hp
              funext j
              simp only [Matrix.of_apply, f₁, hp, ↓reduceDIte]
              have hcast : ((f p).castPred (hne p hp)).castSucc = f p :=
                Fin.castSucc_castPred (f p) (hne p hp)
              conv_lhs => rw [← hcast]
              rw [LinearCircuit.wireVec_snoc_castSucc]
            · intro p hp
              funext j
              simp only [Matrix.of_apply, f₂, hp, ↓reduceDIte]
              have hcast : ((f p).castPred (hne p hp)).castSucc = f p :=
                Fin.castSucc_castPred (f p) (hne p hp)
              conv_lhs => rw [← hcast]
              rw [LinearCircuit.wireVec_snoc_castSucc]
          have h1 := LinearCircuit.rVol_le hc C hC f₁
          have h2 := LinearCircuit.rVol_le hc C hC f₂
          have hnn1 : 0 ≤ rVol (Matrix.of fun p : Fin r => C.wireVec (f₁ p)) := rVol_nonneg _
          have hnn2 : 0 ≤ rVol (Matrix.of fun p : Fin r => C.wireVec (f₂ p)) := rVol_nonneg _
          have hc1 : ‖g.coeff₁‖ ≤ c := hg.1
          have hc2 : ‖g.coeff₂‖ ≤ c := hg.2
          have hcn : 0 ≤ c := by linarith
          calc rVol (Matrix.of fun p : Fin r => (C.snoc g).wireVec (f p))
              ≤ ‖g.coeff₁‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₁ p)) +
                ‖g.coeff₂‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₂ p)) := htri
            _ ≤ c * (2 * c) ^ k + c * (2 * c) ^ k := by
                have ha : ‖g.coeff₁‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₁ p)) ≤
                    c * (2 * c) ^ k := mul_le_mul hc1 h1 hnn1 hcn
                have hb : ‖g.coeff₂‖ * rVol (Matrix.of fun p : Fin r => C.wireVec (f₂ p)) ≤
                    c * (2 * c) ^ k := mul_le_mul hc2 h2 hnn2 hcn
                linarith
            _ = (2 * c) ^ (k + 1) := by rw [pow_succ]; ring
        · -- Case 3: the new wire appears at least twice -> repeated rows -> volume is 0
          have hgt : 1 < S.card := by omega
          rcases Finset.one_lt_card.mp hgt with ⟨p, hpS, q, hqS, hpq⟩
          have hfp : f p = lastIdx := (Finset.mem_filter.mp hpS).2
          have hfq : f q = lastIdx := (Finset.mem_filter.mp hqS).2
          have h0 := rVol_eq_zero_of_row_eq
            (Matrix.of fun i : Fin r => (C.snoc g).wireVec (f i)) hpq
            (by funext j; simp [hfp, hfq])
          rw [h0]
          exact pow_nonneg h2c_nonneg _

/-- **Morgenstern (1973) determinant-growth lemma:**
If a `c`-bounded linear circuit `C` with `k` gates (`1 ≤ 2 * c`) computes a square `n × n`
matrix `A`, then `‖A.det‖ ≤ (2 * c) ^ k`. -/
theorem LinearCircuit.norm_det_le {𝕜 : Type*} [NormedField 𝕜] {n k : ℕ} {c : ℝ}
    (hc : 1 ≤ 2 * c) {C : LinearCircuit 𝕜 n k} (hC : C.Bounded c)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hcomp : C.Computes A) :
    ‖A.det‖ ≤ (2 * c) ^ k := by
  rcases hcomp.exists_wireVec_eq with ⟨out, hout⟩
  have hA : A = Matrix.of fun i : Fin n => C.wireVec (out i) := by
    ext i j
    exact congrFun (hout i) j
  rw [hA, ← rVol_eq_norm_det]
  exact LinearCircuit.rVol_le hc C hC out

/-- Variant of Morgenstern's determinant-growth lemma for an `n × n` row-submatrix of any
`m × n` matrix `A` computed by `C`. -/
theorem LinearCircuit.norm_det_submatrix_le {𝕜 : Type*} [NormedField 𝕜] {m n k : ℕ} {c : ℝ}
    (hc : 1 ≤ 2 * c) {C : LinearCircuit 𝕜 n k} (hC : C.Bounded c)
    {A : Matrix (Fin m) (Fin n) 𝕜} (hcomp : C.Computes A)
    (rows : Fin n → Fin m) :
    ‖(A.submatrix rows id).det‖ ≤ (2 * c) ^ k := by
  rcases hcomp.exists_wireVec_eq with ⟨out, hout⟩
  have hsub : A.submatrix rows id = Matrix.of fun i : Fin n => C.wireVec (out (rows i)) := by
    ext i j
    exact congrFun (hout (rows i)) j
  rw [hsub, ← rVol_eq_norm_det]
  exact LinearCircuit.rVol_le hc C hC (fun i => out (rows i))

/-- Variant of the Bürgisser–Lotz `r`-volume growth lemma for any `r`-row submatrix of a
`m × n` matrix `A` computed by `C`. -/
theorem LinearCircuit.rVol_submatrix_le {𝕜 : Type*} [NormedField 𝕜] {m n r k : ℕ} {c : ℝ}
    (hc : 1 ≤ 2 * c) {C : LinearCircuit 𝕜 n k} (hC : C.Bounded c)
    {A : Matrix (Fin m) (Fin n) 𝕜} (hcomp : C.Computes A)
    (rows : Fin r → Fin m) :
    rVol (A.submatrix rows id) ≤ (2 * c) ^ k := by
  rcases hcomp.exists_wireVec_eq with ⟨out, hout⟩
  have hsub : A.submatrix rows id = Matrix.of fun i : Fin r => C.wireVec (out (rows i)) := by
    ext i j
    exact congrFun (hout (rows i)) j
  rw [hsub]
  exact LinearCircuit.rVol_le hc C hC (fun i => out (rows i))

end VolumeGrowth

/-! ## Section 3: Complex & Real DFT Matrices and Theorem A1a (Morgenstern 1973) -/

section ExactDFT

/-- The unnormalized `N × N` complex Discrete Fourier Transform matrix:
`(dftMatrix N) j k = exp (-2π i j k / N)`. Every row has Euclidean norm `√N`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))

lemma dftMatrix_apply (N : ℕ) (j k : Fin N) :
    dftMatrix N j k =
      Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := rfl

/-- Every entry of `dftMatrix N` has complex modulus `1`. -/
lemma dftMatrix_apply_norm (N : ℕ) (j k : Fin N) : ‖dftMatrix N j k‖ = 1 := by
  rw [dftMatrix_apply]
  have harg :
      (-2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) =
        (((-2 * Real.pi * (j.1 : ℝ) * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of `dftMatrix N` lies in `unitary ℂ`. -/
lemma dftMatrix_apply_mem_unitary (N : ℕ) (j k : Fin N) :
    dftMatrix N j k ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hn : ‖dftMatrix N j k‖ = 1 := dftMatrix_apply_norm N j k
  have hmul : dftMatrix N j k * star (dftMatrix N j k) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  exact ⟨by rw [mul_comm, hmul], hmul⟩

/-- Row-orthogonality of the unnormalized DFT: `F_N * F_Nᴴ = N • 1`. -/
theorem dftMatrix_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((j.1 : ℤ) - (k.1 : ℤ)) / (N : ℂ))
  have hterm : ∀ l : Fin N, dftMatrix N j l * (dftMatrix N)ᴴ l k = ζ ^ l.1 := by
    intro l
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, RCLike.star_def,
      ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun l => ζ ^ l) N]
  by_cases hjk : j = k
  · subst hjk
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hjk, ↓reduceIte, mul_zero]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hmul : -2 * Real.pi * Complex.I * ((j.1 : ℤ) - (k.1 : ℤ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
        have := (div_eq_iff hN_ne).mp hm
        exact this
      have hcast : -((j.1 : ℤ) - (k.1 : ℤ) : ℂ) = (m : ℂ) * (N : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * -((j.1 : ℤ) - (k.1 : ℤ) : ℂ)
            = -2 * Real.pi * Complex.I * ((j.1 : ℤ) - (k.1 : ℤ)) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := hmul
          _ = (2 * Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
      have hint : -((j.1 : ℤ) - (k.1 : ℤ)) = m * (N : ℤ) := by
        exact_mod_cast hcast
      have hval_ne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      have hjlt : (j.1 : ℤ) < N := Int.ofNat_lt.mpr j.2
      have hklt : (k.1 : ℤ) < N := Int.ofNat_lt.mpr k.2
      have hdiff_ne : (j.1 : ℤ) - (k.1 : ℤ) ≠ 0 := by omega
      have hlt_abs : |(j.1 : ℤ) - (k.1 : ℤ)| < (N : ℤ) := by
        rw [abs_lt]
        omega
      have hdvd : (N : ℤ) ∣ |(j.1 : ℤ) - (k.1 : ℤ)| := by
        have h1' : (N : ℤ) ∣ -((j.1 : ℤ) - (k.1 : ℤ)) := ⟨m, by linarith⟩
        have h2' : (N : ℤ) ∣ ((j.1 : ℤ) - (k.1 : ℤ)) := Int.dvd_neg.mp h1'
        rcases le_or_gt 0 ((j.1 : ℤ) - (k.1 : ℤ)) with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_neg h]
      have hpos_abs : 0 < |(j.1 : ℤ) - (k.1 : ℤ)| := abs_pos.mpr hdiff_ne
      have hle_abs : (N : ℤ) ≤ |(j.1 : ℤ) - (k.1 : ℤ)| := Int.le_of_dvd hpos_abs hdvd
      omega
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_natCast_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨-((j.1 : ℤ) - (k.1 : ℤ)), ?_⟩
      push_cast
      field_simp [hN_ne]
    rw [geom_sum_eq hζ_ne N, hζN, sub_self, zero_div]

/-- The unnormalized complex DFT matrix is a complex Hadamard matrix (`Matrix.IsHadamard`). -/
theorem dftMatrix_isHadamard {N : ℕ} (hN : 0 < N) : (dftMatrix N).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose
    (dftMatrix_apply_mem_unitary N) ?_ ?_
  · simpa [Fintype.card_fin] using dftMatrix_mul_conjTranspose hN
  · rw [Fintype.card_fin]
    exact isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))

/-- Column-orthogonality of the unnormalized DFT: `F_Nᴴ * F_N = N • 1`. -/
theorem dftMatrix_conjTranspose_mul {N : ℕ} (hN : 0 < N) :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simpa [Fintype.card_fin] using (dftMatrix_isHadamard hN).conjTranspose_mul

/-- `‖det(DFT_N)‖² = N ^ N`. -/
theorem norm_det_dftMatrix_sq {N : ℕ} (hN : 0 < N) :
    ‖(dftMatrix N).det‖ ^ 2 = (N : ℝ) ^ N := by
  have hhad := (dftMatrix_isHadamard hN).det_mul_star_det
  rw [Fintype.card_fin] at hhad
  have h1 : (dftMatrix N).det * star (dftMatrix N).det = ((‖(dftMatrix N).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1] at hhad
  exact_mod_cast hhad

/-- `‖det(DFT_N)‖ = N ^ (N / 2)`. -/
theorem norm_det_dftMatrix {N : ℕ} (hN : 0 < N) :
    ‖(dftMatrix N).det‖ = (N : ℝ) ^ ((N : ℝ) / 2) := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : ‖(dftMatrix N).det‖ ^ 2 = ((N : ℝ) ^ ((N : ℝ) / 2)) ^ 2 := by
    rw [norm_det_dftMatrix_sq hN, ← Real.rpow_natCast (N : ℝ) N,
      ← Real.rpow_natCast ((N : ℝ) ^ ((N : ℝ) / 2)) 2, ← Real.rpow_mul hN_nonneg]
    congr 1
    ring
  have hnonneg1 : 0 ≤ ‖(dftMatrix N).det‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ (N : ℝ) ^ ((N : ℝ) / 2) := Real.rpow_nonneg hN_nonneg _
  nlinarith [sq_abs (‖(dftMatrix N).det‖ - (N : ℝ) ^ ((N : ℝ) / 2))]

/-- **Theorem A1a (Morgenstern 1973, complex bounded-coefficient linear circuits):**
Any `c`-bounded complex linear circuit (`1 / 2 < c`) computing the unnormalized `N`-point DFT
`dftMatrix N` (`N ≥ 1`) requires at least `(N / 2) * log₂ N / log₂ (2 * c)` gates. -/
theorem morgenstern_dft_complex {N k : ℕ} {c : ℝ}
    (hN : 0 < N) (hc : 1 / 2 < c)
    {C : LinearCircuit ℂ N k} (hC : C.Bounded c) (hcomp : C.Computes (dftMatrix N)) :
    ((N : ℝ) / 2) * Real.logb 2 N / Real.logb 2 (2 * c) ≤ (k : ℝ) := by
  have h2c_gt1 : 1 < 2 * c := by linarith
  have h2c_pos : 0 < 2 * c := by linarith
  have hlog2c_pos : 0 < Real.logb 2 (2 * c) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) h2c_gt1
  have hdet_le : ‖(dftMatrix N).det‖ ≤ (2 * c) ^ k :=
    C.norm_det_le (by linarith) hC hcomp
  have hsq_le : (N : ℝ) ^ N ≤ (2 * c) ^ (2 * k) := by
    calc (N : ℝ) ^ N
        = ‖(dftMatrix N).det‖ ^ 2 := (norm_det_dftMatrix_sq hN).symm
      _ ≤ ((2 * c) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdet_le 2
      _ = (2 * c) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : Real.logb 2 ((N : ℝ) ^ N) ≤ Real.logb 2 ((2 * c) ^ (2 * k)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hN_pos N) hsq_le
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  rw [div_le_iff₀ hlog2c_pos]
  linarith

/-- Specialisation of Theorem A1a (complex) to `c = 1`: `#gates ≥ (N / 2) * log₂ N`. -/
theorem morgenstern_dft_complex_c1 {N k : ℕ}
    (hN : 0 < N)
    {C : LinearCircuit ℂ N k} (hC : C.Bounded 1) (hcomp : C.Computes (dftMatrix N)) :
    ((N : ℝ) / 2) * Real.logb 2 N ≤ (k : ℝ) := by
  have h := morgenstern_dft_complex hN (by norm_num : (1 : ℝ) / 2 < 1) hC hcomp
  have hlog2 : Real.logb 2 (2 * (1 : ℝ)) = 1 := by
    rw [mul_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rwa [hlog2, div_one] at h

/-- Specialisation of Theorem A1a (complex) to `c = 2`: `#gates ≥ (N / 4) * log₂ N`. -/
theorem morgenstern_dft_complex_c2 {N k : ℕ}
    (hN : 0 < N)
    {C : LinearCircuit ℂ N k} (hC : C.Bounded 2) (hcomp : C.Computes (dftMatrix N)) :
    ((N : ℝ) / 4) * Real.logb 2 N ≤ (k : ℝ) := by
  have h := morgenstern_dft_complex hN (by norm_num : (1 : ℝ) / 2 < 2) hC hcomp
  have hlog4 : Real.logb 2 (2 * (2 : ℝ)) = 2 := by
    have h4 : (2 * (2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hlog4] at h
  linarith

/-! ### Real `2N × 2N` Representation and Theorem A1a over `ℝ` -/

/-- Equivalence `Fin N ⊕ Fin N ≃ Fin (2 * N)`. -/
def sumFinEquivTwoMul (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (two_mul N).symm)

/-- Real `2m × 2n` block representation of a complex `m × n` matrix `A`:
`[[Re A, -Im A], [Im A, Re A]]`. -/
def complexToRealBlocks {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

/-- Real `2m × 2n` matrix representation of a complex `m × n` matrix `A`, indexed by
`Fin (2 * m)` and `Fin (2 * n)`. -/
def complexToRealMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) ℝ :=
  (complexToRealBlocks A).submatrix (sumFinEquivTwoMul m).symm (sumFinEquivTwoMul n).symm

lemma complexToRealBlocks_mul {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealBlocks (A * B) = complexToRealBlocks A * complexToRealBlocks B := by
  unfold complexToRealBlocks
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm]

lemma complexToRealBlocks_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealBlocks (Aᴴ) = (complexToRealBlocks A)ᵀ := by
  ext (i | i) (j | j) <;>
    simp [complexToRealBlocks, Matrix.conjTranspose_apply, RCLike.star_def]

lemma complexToRealBlocks_one (n : ℕ) :
    complexToRealBlocks (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold complexToRealBlocks
  rw [← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma complexToRealBlocks_smul_real {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealBlocks ((r : ℂ) • A) = r • complexToRealBlocks A := by
  unfold complexToRealBlocks
  rw [Matrix.fromBlocks_smul]
  congr 1 <;> ext i j <;> simp

lemma complexToRealMatrix_mul {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealMatrix (A * B) = complexToRealMatrix A * complexToRealMatrix B := by
  unfold complexToRealMatrix
  rw [complexToRealBlocks_mul, Matrix.submatrix_mul_equiv]

lemma complexToRealMatrix_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealMatrix (Aᴴ) = (complexToRealMatrix A)ᵀ := by
  unfold complexToRealMatrix
  rw [complexToRealBlocks_conjTranspose, Matrix.transpose_submatrix]

lemma complexToRealMatrix_one (n : ℕ) :
    complexToRealMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold complexToRealMatrix
  rw [complexToRealBlocks_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply]

lemma complexToRealMatrix_smul_real {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealMatrix ((r : ℂ) • A) = r • complexToRealMatrix A := by
  ext i j
  change complexToRealBlocks ((r : ℂ) • A) ((sumFinEquivTwoMul m).symm i)
      ((sumFinEquivTwoMul n).symm j) =
    r * complexToRealBlocks A ((sumFinEquivTwoMul m).symm i) ((sumFinEquivTwoMul n).symm j)
  rw [complexToRealBlocks_smul_real]
  rfl

/-- The unnormalized real `2N × 2N` DFT matrix `F_N^ℝ`. -/
noncomputable def dftRealMatrix (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  complexToRealMatrix (dftMatrix N)

theorem dftRealMatrix_mul_transpose {N : ℕ} (hN : 0 < N) :
    dftRealMatrix N * (dftRealMatrix N)ᵀ = (N : ℝ) • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) := by
  unfold dftRealMatrix
  rw [← complexToRealMatrix_conjTranspose, ← complexToRealMatrix_mul,
    dftMatrix_mul_conjTranspose hN]
  have hcast : ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = (((N : ℝ) : ℂ) • 1) := by simp
  rw [hcast, complexToRealMatrix_smul_real, complexToRealMatrix_one]

/-- `|det(F_N^ℝ)| = N ^ N`. -/
theorem abs_det_dftRealMatrix {N : ℕ} (hN : 0 < N) :
    |(dftRealMatrix N).det| = (N : ℝ) ^ N := by
  have hsq : ((dftRealMatrix N).det) ^ 2 = ((N : ℝ) ^ N) ^ 2 := by
    have hdet := congrArg Matrix.det (dftRealMatrix_mul_transpose hN)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hdet
    calc ((dftRealMatrix N).det) ^ 2
        = (dftRealMatrix N).det * (dftRealMatrix N).det := sq _
      _ = (N : ℝ) ^ (2 * N) := hdet
      _ = ((N : ℝ) ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
  have hnonneg : 0 ≤ (N : ℝ) ^ N := pow_nonneg (Nat.cast_nonneg N) N
  have habs : |(dftRealMatrix N).det| ^ 2 = ((N : ℝ) ^ N) ^ 2 := by
    rw [sq_abs, hsq]
  nlinarith [sq_abs (|(dftRealMatrix N).det| - (N : ℝ) ^ N), abs_nonneg (dftRealMatrix N).det]

/-- **Theorem A1a (Morgenstern 1973, real `2N × 2N` bounded-coefficient linear circuits):**
Any `c`-bounded real linear circuit (`1 / 2 < c`) computing the unnormalized real `2N × 2N`
DFT `dftRealMatrix N` (`N ≥ 1`) requires at least `N * log₂ N / log₂ (2 * c)` real gates. -/
theorem morgenstern_dft_real {N k : ℕ} {c : ℝ}
    (hN : 0 < N) (hc : 1 / 2 < c)
    {C : LinearCircuit ℝ (2 * N) k} (hC : C.Bounded c) (hcomp : C.Computes (dftRealMatrix N)) :
    (N : ℝ) * Real.logb 2 N / Real.logb 2 (2 * c) ≤ (k : ℝ) := by
  have h2c_gt1 : 1 < 2 * c := by linarith
  have hlog2c_pos : 0 < Real.logb 2 (2 * c) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) h2c_gt1
  have hdet_le : |(dftRealMatrix N).det| ≤ (2 * c) ^ k := by
    simpa [Real.norm_eq_abs] using C.norm_det_le (by linarith) hC hcomp
  rw [abs_det_dftRealMatrix hN] at hdet_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : Real.logb 2 ((N : ℝ) ^ N) ≤ Real.logb 2 ((2 * c) ^ k) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hN_pos N) hdet_le
  rw [Real.logb_pow, Real.logb_pow] at hlog
  rw [div_le_iff₀ hlog2c_pos]
  exact hlog

/-- Specialisation of Theorem A1a (real `2N × 2N`) to `c = 1`: `#gates ≥ N * log₂ N`. -/
theorem morgenstern_dft_real_c1 {N k : ℕ}
    (hN : 0 < N)
    {C : LinearCircuit ℝ (2 * N) k} (hC : C.Bounded 1) (hcomp : C.Computes (dftRealMatrix N)) :
    (N : ℝ) * Real.logb 2 N ≤ (k : ℝ) := by
  have h := morgenstern_dft_real hN (by norm_num : (1 : ℝ) / 2 < 1) hC hcomp
  have hlog2 : Real.logb 2 (2 * (1 : ℝ)) = 1 := by
    rw [mul_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rwa [hlog2, div_one] at h

/-- Specialisation of Theorem A1a (real `2N × 2N`) to `c = 2`: `#gates ≥ (N / 2) * log₂ N`. -/
theorem morgenstern_dft_real_c2 {N k : ℕ}
    (hN : 0 < N)
    {C : LinearCircuit ℝ (2 * N) k} (hC : C.Bounded 2) (hcomp : C.Computes (dftRealMatrix N)) :
    ((N : ℝ) / 2) * Real.logb 2 N ≤ (k : ℝ) := by
  have h := morgenstern_dft_real hN (by norm_num : (1 : ℝ) / 2 < 2) hC hcomp
  have hlog4 : Real.logb 2 (2 * (2 : ℝ)) = 2 := by
    have h4 : (2 * (2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hlog4] at h
  linarith

/-- **Fig. 1 Two-Detector Total-Operations Corollary (Theorem A1a):**
When two detectors each process `N` live complex samples (`N = 0.375 * m` in `NOTES_v2.md` §3.1)
using a `c`-bounded real linear circuit computing `dftRealMatrix N` (with `k₁`, `k₂` real gates)
plus `2 * N` live complex sample loads (`0.75 * m`), the total operation count satisfies
`C_ops = k₁ + k₂ + 2 * N ≥ 2 * N * (log₂ N / log₂ (2 * c) + 1)`. -/
theorem morgenstern_two_detector_fig1 {N k₁ k₂ : ℕ} {c : ℝ}
    (hN : 0 < N) (hc : 1 / 2 < c)
    {C₁ : LinearCircuit ℝ (2 * N) k₁} (hC₁ : C₁.Bounded c) (hcomp₁ : C₁.Computes (dftRealMatrix N))
    {C₂ : LinearCircuit ℝ (2 * N) k₂} (hC₂ : C₂.Bounded c) (hcomp₂ : C₂.Computes (dftRealMatrix N)) :
    2 * (N : ℝ) * (Real.logb 2 N / Real.logb 2 (2 * c) + 1) ≤ (k₁ : ℝ) + (k₂ : ℝ) + 2 * (N : ℝ) := by
  have h1 := morgenstern_dft_real hN hc hC₁ hcomp₁
  have h2 := morgenstern_dft_real hN hc hC₂ hcomp₂
  have hring :
      2 * (N : ℝ) * (Real.logb 2 N / Real.logb 2 (2 * c) + 1) =
        (N : ℝ) * Real.logb 2 N / Real.logb 2 (2 * c) +
        (N : ℝ) * Real.logb 2 N / Real.logb 2 (2 * c) + 2 * (N : ℝ) := by ring
  linarith

end ExactDFT

/-! ## Section 4: Theorem A1b (Approximate Frequency-Covering Banks via Mirsky & Bürgisser–Lotz) -/

section CauchyBinetAndMinors

/-- Bijection between injective maps `Fin r → Fin n` and pairs `(J, σ)` where `J` is an
`r`-element subset of `Fin n` and `σ : Equiv.Perm (Fin r)`. -/
private noncomputable def injFinEquivSubsetsPerm (n r : ℕ) :
    {f : Fin r → Fin n // Function.Injective f} ≃ SubsetsOfCard n r × Equiv.Perm (Fin r) where
  toFun := fun ⟨f, hf⟩ =>
    let J : Finset (Fin n) := Finset.univ.image f
    have hJ : J.card = r := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let eJ := J.orderIsoOfFin hJ
    let σ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective
        (fun i => eJ.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        (by
          constructor
          · intro a b hab
            have h1 := eJ.symm.injective hab
            exact hf (congrArg Subtype.val h1)
          · intro j
            rcases Finset.mem_image.mp (eJ j).2 with ⟨i, _, hi⟩
            refine ⟨i, ?_⟩
            apply eJ.injective
            apply Subtype.ext
            rw [OrderIso.apply_symm_apply]
            exact hi)
    (⟨J, hJ⟩, σ)
  invFun := fun ⟨⟨J, hJ⟩, σ⟩ =>
    ⟨fun i => J.orderEmbOfFin hJ (σ i),
      (J.orderEmbOfFin hJ).injective.comp σ.injective⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    funext i
    dsimp only
    let J : Finset (Fin n) := Finset.univ.image f
    have hJ : J.card = r := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have happ := (J.orderIsoOfFin hJ).apply_symm_apply
      ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    exact congrArg Subtype.val happ
  right_inv := fun ⟨⟨J, hJ⟩, σ⟩ => by
    have himg : Finset.univ.image (fun i => J.orderEmbOfFin hJ (σ i)) = J := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem J hJ (σ i)
      · intro hx
        refine ⟨σ.symm ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩), ?_⟩
        simp only [Equiv.apply_symm_apply]
        have happ := (J.orderIsoOfFin hJ).apply_symm_apply ⟨x, hx⟩
        exact congrArg Subtype.val happ
    apply Prod.ext
    · apply Subtype.ext
      exact himg
    · apply Equiv.ext
      intro i
      have hsub : ∀ (J' : Finset (Fin n)) (hJ' : J'.card = r) (heq : J' = J),
          ((J'.orderIsoOfFin hJ').symm ⟨J.orderEmbOfFin hJ (σ i),
            heq ▸ Finset.orderEmbOfFin_mem J hJ (σ i)⟩) = σ i := by
        intro J' hJ' heq
        subst heq
        apply (J'.orderIsoOfFin hJ').injective
        apply Subtype.ext
        rw [OrderIso.apply_symm_apply]
        rfl
      exact hsub _ (by rw [himg, hJ]) himg

/-- **Cauchy–Binet formula:**
For `A : Matrix (Fin r) (Fin n) R` and `B : Matrix (Fin n) (Fin r) R`,
`det (A * B) = ∑_{|J| = r} det (A[:, J]) * det (B[J, :])`. -/
theorem det_mul_eq_sum_submatrix_det {R : Type*} [CommRing R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R) (B : Matrix (Fin n) (Fin r) R) :
    (A * B).det =
      ∑ J : SubsetsOfCard n r,
        (A.submatrix id (J.1.orderEmbOfFin J.2)).det *
        (B.submatrix (J.1.orderEmbOfFin J.2) id).det := by
  let D : (Fin r → R) [⋀^Fin r]→ₗ[R] R := Matrix.detRowAlternating
  have hrow : (A * B) = Matrix.of (fun i => ∑ j : Fin n, A i j • B j) := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hexp :
      (A * B).det =
        ∑ f : Fin r → Fin n, (∏ i : Fin r, A i (f i)) * (Matrix.of fun i => B (f i)).det := by
    change D.toMultilinearMap (A * B) = _
    rw [hrow]
    change D.toMultilinearMap (fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), A i j • B j) = _
    rw [D.toMultilinearMap.map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Fin n))) = Finset.univ := by
      ext f; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun f _ => ?_
    change D (fun i => A i (f i) • B (f i)) = _
    rw [D.map_smul_univ]
    rfl
  rw [hexp]
  have hfilter :
      (∑ f : Fin r → Fin n, (∏ i : Fin r, A i (f i)) * (Matrix.of fun i => B (f i)).det) =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop),
        (∏ i : Fin r, A i (f i)) * (Matrix.of fun i => B (f i)).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have hnot : ¬ Function.Injective f := by
      intro hinj
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hinj⟩)
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨p, q, hfpq, hpq⟩
    have h0 : (Matrix.of fun i : Fin r => B (f i)).det = 0 :=
      Matrix.det_zero_of_row_eq hpq (by funext j; simp [hfpq])
    rw [h0, mul_zero]
  rw [hfilter]
  -- Reindex sum over injective functions via `injFinEquivSubsetsPerm`
  have hsub :
      (∑ f ∈ Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop),
        (∏ i : Fin r, A i (f i)) * (Matrix.of fun i => B (f i)).det) =
      ∑ f : {f : Fin r → Fin n // Function.Injective f},
        (∏ i : Fin r, A i (f.1 i)) * (Matrix.of fun i => B (f.1 i)).det :=
    Finset.sum_subtype (Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop))
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun f => (∏ i : Fin r, A i (f i)) * (Matrix.of fun i => B (f i)).det)
  rw [hsub]
  rw [Fintype.sum_equiv (injFinEquivSubsetsPerm n r)
    (fun f => (∏ i : Fin r, A i (f.1 i)) * (Matrix.of fun i => B (f.1 i)).det)
    (fun p =>
      (∏ i : Fin r, A i (p.1.1.orderEmbOfFin p.1.2 (p.2 i))) *
        (Matrix.of fun i => B (p.1.1.orderEmbOfFin p.1.2 (p.2 i))).det)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hperm : ∀ σ : Equiv.Perm (Fin r),
        (Matrix.of fun i => B (J.1.orderEmbOfFin J.2 (σ i))).det =
          (Equiv.Perm.sign σ : ℤ) • (B.submatrix (J.1.orderEmbOfFin J.2) id).det := by
      intro σ
      have heq :
          (Matrix.of fun i => B (J.1.orderEmbOfFin J.2 (σ i))) =
            (B.submatrix (J.1.orderEmbOfFin J.2) id).submatrix σ id := by
        ext i j; rfl
      rw [heq, Matrix.det_permute, zsmul_eq_mul]
    simp_rw [hperm, zsmul_eq_mul]
    have hfactor :
        (∑ σ : Equiv.Perm (Fin r),
          (∏ i : Fin r, A i (J.1.orderEmbOfFin J.2 (σ i))) *
            ((Equiv.Perm.sign σ : R) * (B.submatrix (J.1.orderEmbOfFin J.2) id).det)) =
        (∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ : R) * ∏ i : Fin r, A i (J.1.orderEmbOfFin J.2 (σ i))) *
          (B.submatrix (J.1.orderEmbOfFin J.2) id).det := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hfactor]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rfl
  · intro f
    have hleft := (injFinEquivSubsetsPerm n r).left_inv f
    have hval : ∀ i,
        ((injFinEquivSubsetsPerm n r f).1.1.orderEmbOfFin (injFinEquivSubsetsPerm n r f).1.2)
          ((injFinEquivSubsetsPerm n r f).2 i) = f.1 i := fun i => by
      simpa [injFinEquivSubsetsPerm] using congrFun (congrArg Subtype.val hleft) i
    simp_rw [hval]

/-- Over `ℝ` or `ℂ`, `det (A * Aᴴ)` equals the squared `r`-volume `rVolSq A` (cast to `𝕜`). -/
theorem det_mul_conjTranspose_eq_rVolSq {𝕜 : Type*} [RCLike 𝕜] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) 𝕜) :
    (A * Aᴴ).det = ((rVolSq A : ℝ) : 𝕜) := by
  rw [det_mul_eq_sum_submatrix_det A Aᴴ]
  unfold rVolSq
  push_cast
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsub : Aᴴ.submatrix (J.1.orderEmbOfFin J.2) id = (A.submatrix id (J.1.orderEmbOfFin J.2))ᴴ := by
    ext i j; rfl
  rw [hsub, Matrix.det_conjTranspose, RCLike.star_def, RCLike.mul_conj]

/-- Elementary symmetric polynomial identity for coefficients of `∏ i ∈ s, (X - C (f i))`. -/
lemma prod_X_sub_C_coeff_esymm {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) :
    ∀ r ≤ s.card,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff (s.card - r) =
        (-1 : R) ^ r * ∑ T ∈ s.powersetCard r, ∏ i ∈ T, f i := by
  induction s using Finset.induction_on with
  | empty =>
      intro r hr
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      simp
  | @insert a s ha ih =>
      intro r hr
      rw [Finset.card_insert_of_notMem ha] at hr ⊢
      rw [Finset.prod_insert ha]
      set P : Polynomial R := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
      have hdegP : P.natDegree ≤ s.card := by
        have hle1 : ∀ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree ≤ 1 := by
          intro i _
          nontriviality R
          rw [Polynomial.natDegree_X_sub_C]
        have hsum_le : (∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree) ≤ ∑ _i ∈ s, 1 :=
          Finset.sum_le_sum hle1
        have hprod_le : P.natDegree ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree :=
          Polynomial.natDegree_prod_le s (fun i => Polynomial.X - Polynomial.C (f i))
        simpa using hprod_le.trans hsum_le
      cases r with
      | zero =>
          simp only [Nat.sub_zero, pow_zero, one_mul, Finset.powersetCard_zero,
            Finset.sum_singleton, Finset.prod_empty]
          have hmonic : (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (f i))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
          rw [Finset.prod_insert ha] at hmonic
          have hPmonic : P.Monic :=
            Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
          have hsub : ((Polynomial.X - Polynomial.C (f a)) * P).coeff (s.card + 1) =
              P.coeff s.card - f a * P.coeff (s.card + 1) := by
            rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          rw [hsub]
          have hhi : P.coeff (s.card + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegP)
          have htop : P.coeff s.card = 1 := by
            simpa using ih 0 (Nat.zero_le _)
          rw [hhi, htop, mul_zero, sub_zero]
      | succ r' =>
          have hsub_idx : s.card + 1 - (r' + 1) = s.card - r' := by omega
          rw [hsub_idx, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
          · rw [Finset.sum_image (by
              intro T₁ hT₁ T₂ hT₂ heq
              have h1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
              have h2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
              have := congrArg (fun u => u.erase a) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
            have hsum_ins :
                (∑ T ∈ s.powersetCard r', ∏ i ∈ insert a T, f i) =
                  f a * ∑ T ∈ s.powersetCard r', ∏ i ∈ T, f i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T hT => ?_
              have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
              rw [Finset.prod_insert haT]
            rw [hsum_ins, mul_add]
            have hterm2 :
                -(f a * P.coeff (s.card - r')) =
                  (-1 : R) ^ (r' + 1) * (f a * ∑ T ∈ s.powersetCard r', ∏ i ∈ T, f i) := by
              rw [ih r' (by omega), pow_succ]
              ring
            by_cases hlt : r' + 1 ≤ s.card
            · have hpos : s.card - r' = (s.card - (r' + 1)) + 1 := by omega
              rw [hpos, Polynomial.coeff_X_mul, ih (r' + 1) hlt, ← hpos]
              rw [sub_eq_add_neg, hterm2]
            · have heq : r' = s.card := by omega
              subst heq
              simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub]
              have hempty : s.powersetCard (s.card + 1) = ∅ :=
                Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)
              rw [hempty, Finset.sum_empty, mul_zero, zero_add]
              simpa [Nat.sub_self] using hterm2
          · rw [Finset.disjoint_left]
            intro T hT1 hT2
            have haT1 : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
            rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
            exact haT1 (Finset.mem_insert_self a T')

/-- If a matrix `M : Matrix (Fin n) (Fin n) R` has characteristic polynomial
`∏ i : Fin n, (X - C (λ i))`, then the sum of all `r × r` principal minors of `M`
equals the `r`-th elementary symmetric polynomial in `λ`. -/
lemma sum_principal_minors_eq_esymm_of_charpoly {R : Type*} [CommRing R] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (lam : Fin n → R)
    (hcp : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) (hr : r ≤ n) :
    ∑ I : SubsetsOfCard n r,
      (M.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det =
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ T, lam i := by
  have h1 := Matrix.charpoly_coeff_eq_sum_minors M r (by simpa using hr)
  have h2 := prod_X_sub_C_coeff_esymm (Finset.univ : Finset (Fin n)) lam r (by simpa using hr)
  rw [Fintype.card_fin] at h1
  rw [Finset.card_fin] at h2
  rw [hcp] at h1
  have heq :
      (-1 : R) ^ r * ∑ s ∈ Finset.univ.powersetCard r,
        (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
      (-1 : R) ^ r * ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, lam i := h1.symm.trans h2
  have hcancel :
      ∑ s ∈ Finset.univ.powersetCard r,
        (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
      ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, lam i := by
    have hmul := congrArg (fun x => (-1 : R) ^ r * x) heq
    have hpow : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by
      rw [← mul_pow]
      norm_num
    simpa [← mul_assoc, hpow] using hmul
  rw [← hcancel]
  -- Match the sum over `SubsetsOfCard n r` with the sum over `powersetCard r`
  have hsub :
      (∑ I : SubsetsOfCard n r,
        (M.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det) =
      ∑ s ∈ Finset.univ.powersetCard r,
        (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
    let e : SubsetsOfCard n r ≃ {s : Finset (Fin n) // s ∈ Finset.univ.powersetCard r} :=
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.powersetCard r)]
    refine Fintype.sum_equiv e _ _ fun I => ?_
    have hmat :
        M.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
          (M.submatrix (Subtype.val : I.1 → Fin n) (Subtype.val : I.1 → Fin n)).submatrix
            (I.1.orderIsoOfFin I.2).toEquiv (I.1.orderIsoOfFin I.2).toEquiv := by
      ext i j; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self]
    rfl
  exact hsub

/-- Cardinality of `SubsetsOfCard n r` is at most `2 ^ n`. -/
lemma card_subsetsOfCard_le_two_pow (n r : ℕ) :
    Fintype.card (SubsetsOfCard n r) ≤ 2 ^ n := by
  let e : SubsetsOfCard n r ≃ {s : Finset (Fin n) // s ∈ Finset.univ.powersetCard r} :=
    { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
      invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  calc Nat.choose n r
      ≤ ∑ k ∈ Finset.range (n + 1), Nat.choose n k := by
        by_cases hr : r ≤ n
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
          exact Nat.zero_le _
    _ = 2 ^ n := Nat.sum_range_choose n

/-- **Complex Bürgisser–Lotz averaging lemma (`avol_r ≤ 2^{N/2} vol_r`):**
For any `B : Matrix (Fin N) (Fin N) ℂ` and any subset `S : Finset (Fin N)` of eigenvalue indices,
there exists an `|S|`-row submatrix `B[I, :]` whose squared `|S|`-volume satisfies
`∏ i ∈ S, λ_i(B Bᴴ) ≤ 2 ^ N * rVolSq (B[I, :])`. -/
theorem exists_row_submatrix_rVolSq_ge_prod_eigenvalues {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :
    ∃ I : SubsetsOfCard N S.card,
      (∏ i ∈ S, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i) ≤
        (2 : ℝ) ^ N * rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id) := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self B
  have hnonneg : ∀ i : Fin N, 0 ≤ hH.eigenvalues i :=
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg B
  have hcard_le : S.card ≤ N := by simpa using Finset.card_le_univ S
  have hsum_complex :=
    sum_principal_minors_eq_esymm_of_charpoly (B * Bᴴ) (fun i => (hH.eigenvalues i : ℂ))
      hH.charpoly_eq hcard_le
  have hsum_real :
      ∑ I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard S.card, ∏ i ∈ T, hH.eigenvalues i := by
    have hL :
        (∑ I : SubsetsOfCard N S.card,
          ((B * Bᴴ).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det) =
        (((∑ I : SubsetsOfCard N S.card,
            rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      have hmul :
          (B * Bᴴ).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
            (B.submatrix (I.1.orderEmbOfFin I.2) id) * (B.submatrix (I.1.orderEmbOfFin I.2) id)ᴴ := by
        ext p q
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simpa [hmul] using det_mul_conjTranspose_eq_rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id)
    have hR :
        (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard S.card,
          ∏ i ∈ T, (hH.eigenvalues i : ℂ)) =
        (((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard S.card,
            ∏ i ∈ T, hH.eigenvalues i) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hL, hR] at hsum_complex
    exact_mod_cast hsum_complex
  have hprod_le_sum :
      (∏ i ∈ S, hH.eigenvalues i) ≤
      ∑ I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id) := by
    rw [hsum_real]
    exact Finset.single_le_sum
      (fun T _ => Finset.prod_nonneg fun i _ => hnonneg i)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)
  have hnonempty : (Finset.univ : Finset (SubsetsOfCard N S.card)).Nonempty :=
    ⟨⟨S, rfl⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ
      (fun I : SubsetsOfCard N S.card => rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id))
      hnonempty with ⟨I₀, _, hI₀⟩
  refine ⟨I₀, ?_⟩
  have hbound :
      (∑ I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id)) ≤
        (Fintype.card (SubsetsOfCard N S.card) : ℝ) *
          rVolSq (B.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := by
    calc (∑ I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id))
        ≤ ∑ _I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I₀.1.orderEmbOfFin I₀.2) id) :=
          Finset.sum_le_sum fun I _ => hI₀ I (Finset.mem_univ I)
      _ = (Fintype.card (SubsetsOfCard N S.card) : ℝ) *
            rVolSq (B.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := by
          simp
  have hcard : (Fintype.card (SubsetsOfCard N S.card) : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast card_subsetsOfCard_le_two_pow N S.card
  calc (∏ i ∈ S, hH.eigenvalues i)
      ≤ ∑ I : SubsetsOfCard N S.card, rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id) := hprod_le_sum
    _ ≤ (Fintype.card (SubsetsOfCard N S.card) : ℝ) *
          rVolSq (B.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := hbound
    _ ≤ (2 : ℝ) ^ N * rVolSq (B.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := by
        exact mul_le_mul_of_nonneg_right hcard (rVolSq_nonneg _)

/-- Characteristic polynomial of the realification of `(B * Bᴴ)`: each eigenvalue of `B * Bᴴ`
appears with doubled multiplicity. -/
lemma charpoly_complexToRealMatrix_mul_conjTranspose {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℂ) :
    (complexToRealMatrix B * (complexToRealMatrix B)ᵀ).charpoly =
      ∏ idx : Fin (2 * N),
        (Polynomial.X - Polynomial.C
          ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues
            (Sum.elim id id ((sumFinEquivTwoMul N).symm idx)))) := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hspec : B * Bᴴ = U * D * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, D, Function.comp_def, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  let U_R := complexToRealMatrix U
  let D_R := complexToRealMatrix D
  have hreal_mul : complexToRealMatrix B * (complexToRealMatrix B)ᵀ = U_R * D_R * U_Rᵀ := by
    rw [← complexToRealMatrix_conjTranspose, ← complexToRealMatrix_mul, hspec,
      complexToRealMatrix_mul, complexToRealMatrix_mul, complexToRealMatrix_conjTranspose]
  have hU_orth : U_Rᵀ * U_R = 1 := by
    rw [← complexToRealMatrix_conjTranspose, ← complexToRealMatrix_mul, hUU, complexToRealMatrix_one]
  have hD_diag :
      D_R = Matrix.diagonal (fun idx : Fin (2 * N) =>
        hH.eigenvalues (Sum.elim id id ((sumFinEquivTwoMul N).symm idx))) := by
    ext i j
    simp only [D_R, complexToRealMatrix, submatrix_apply, Matrix.diagonal_apply]
    cases hi : (sumFinEquivTwoMul N).symm i with
    | inl a =>
        cases hj : (sumFinEquivTwoMul N).symm j with
        | inl b =>
            have hiff : i = j ↔ a = b := by
              constructor
              · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
              · intro h; subst h
                exact (sumFinEquivTwoMul N).symm.injective (hi.trans hj.symm)
            by_cases h : a = b
            · subst h; simp [complexToRealBlocks, D, hiff.mpr rfl]
            · simp [complexToRealBlocks, D, h, mt hiff.mp h]
        | inr b =>
            have hne : i ≠ j := by
              intro h; subst h; rw [hi] at hj; cases hj
            simp [complexToRealBlocks, D, hne]
    | inr a =>
        cases hj : (sumFinEquivTwoMul N).symm j with
        | inl b =>
            have hne : i ≠ j := by
              intro h; subst h; rw [hi] at hj; cases hj
            simp [complexToRealBlocks, D, hne]
        | inr b =>
            have hiff : i = j ↔ a = b := by
              constructor
              · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
              · intro h; subst h
                exact (sumFinEquivTwoMul N).symm.injective (hi.trans hj.symm)
            by_cases h : a = b
            · subst h; simp [complexToRealBlocks, D, hiff.mpr rfl]
            · simp [complexToRealBlocks, D, h, mt hiff.mp h]
  rw [hreal_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul,
    hD_diag, Matrix.charpoly_diagonal]

/-- **Real `2N × 2N` Bürgisser–Lotz averaging lemma (`avol_{2r}(B^ℝ) ≤ 2^N vol_{2r}(B^ℝ)`):**
For any `B : Matrix (Fin N) (Fin N) ℂ` and any subset `S : Finset (Fin N)` of eigenvalue indices,
there exists a `2 * |S|`-row submatrix of `complexToRealMatrix B` whose `2 * |S|`-volume satisfies
`∏ i ∈ S, λ_i(B Bᴴ) ≤ 2 ^ N * rVol (B^ℝ[I, :])`. -/
theorem exists_real_row_submatrix_rVol_ge_prod_eigenvalues {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :
    ∃ I : SubsetsOfCard (2 * N) (2 * S.card),
      (∏ i ∈ S, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i) ≤
        (2 : ℝ) ^ N * rVol ((complexToRealMatrix B).submatrix (I.1.orderEmbOfFin I.2) id) := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self B
  let B_R := complexToRealMatrix B
  let lam : Fin (2 * N) → ℝ := fun idx =>
    hH.eigenvalues (Sum.elim id id ((sumFinEquivTwoMul N).symm idx))
  have hnonneg : ∀ idx : Fin (2 * N), 0 ≤ lam idx := fun idx =>
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg B _
  have hcard_le : 2 * S.card ≤ 2 * N := by
    have : S.card ≤ N := by simpa using Finset.card_le_univ S
    omega
  have hsum :=
    sum_principal_minors_eq_esymm_of_charpoly (B_R * B_Rᵀ) lam
      (charpoly_complexToRealMatrix_mul_conjTranspose B) hcard_le
  have hL :
      (∑ I : SubsetsOfCard (2 * N) (2 * S.card),
        ((B_R * B_Rᵀ).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det) =
      ∑ I : SubsetsOfCard (2 * N) (2 * S.card),
        rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    have hmul :
        (B_R * B_Rᵀ).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
          (B_R.submatrix (I.1.orderEmbOfFin I.2) id) * (B_R.submatrix (I.1.orderEmbOfFin I.2) id)ᴴ := by
      ext p q
      simp [Matrix.mul_apply]
    simpa [hmul] using det_mul_conjTranspose_eq_rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id)
  rw [hL] at hsum
  -- Build the doubled subset S₂ ⊆ Fin (2 * N) of cardinality 2 * S.card
  let embL : Fin N ↪ Fin (2 * N) :=
    ⟨fun i => sumFinEquivTwoMul N (Sum.inl i),
      (sumFinEquivTwoMul N).injective.comp Sum.inl_injective⟩
  let embR : Fin N ↪ Fin (2 * N) :=
    ⟨fun i => sumFinEquivTwoMul N (Sum.inr i),
      (sumFinEquivTwoMul N).injective.comp Sum.inr_injective⟩
  have hdisj : Disjoint (S.map embL) (S.map embR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_map.mp hxL with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hxR with ⟨b, _, hab⟩
    have := (sumFinEquivTwoMul N).injective hab
    cases this
  let S₂ : Finset (Fin (2 * N)) := S.map embL ∪ S.map embR
  have hS₂_card : S₂.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    omega
  have hprod_S₂ : ∏ idx ∈ S₂, lam idx = (∏ i ∈ S, hH.eigenvalues i) ^ 2 := by
    rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    have h1 : (∏ i ∈ S, lam (embL i)) = ∏ i ∈ S, hH.eigenvalues i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [lam, embL]
    have h2 : (∏ i ∈ S, lam (embR i)) = ∏ i ∈ S, hH.eigenvalues i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [lam, embR]
    rw [h1, h2, sq]
  have hsq_le_sum :
      (∏ i ∈ S, hH.eigenvalues i) ^ 2 ≤
      ∑ I : SubsetsOfCard (2 * N) (2 * S.card),
        rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id) := by
    rw [hsum, ← hprod_S₂]
    exact Finset.single_le_sum
      (fun T _ => Finset.prod_nonneg fun idx _ => hnonneg idx)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₂, hS₂_card⟩)
  have hnonempty : (Finset.univ : Finset (SubsetsOfCard (2 * N) (2 * S.card))).Nonempty :=
    ⟨⟨S₂, hS₂_card⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ
      (fun I : SubsetsOfCard (2 * N) (2 * S.card) =>
        rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id))
      hnonempty with ⟨I₀, _, hI₀⟩
  refine ⟨I₀, ?_⟩
  have hsq_le :
      (∏ i ∈ S, hH.eigenvalues i) ^ 2 ≤
        ((2 : ℝ) ^ N * rVol (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id)) ^ 2 := by
    have hcard : (Fintype.card (SubsetsOfCard (2 * N) (2 * S.card)) : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
      exact_mod_cast card_subsetsOfCard_le_two_pow (2 * N) (2 * S.card)
    have hbound :
        (∑ I : SubsetsOfCard (2 * N) (2 * S.card),
          rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id)) ≤
        (2 : ℝ) ^ (2 * N) * rVolSq (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := by
      calc (∑ I : SubsetsOfCard (2 * N) (2 * S.card),
              rVolSq (B_R.submatrix (I.1.orderEmbOfFin I.2) id))
          ≤ ∑ _I : SubsetsOfCard (2 * N) (2 * S.card),
              rVolSq (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) :=
            Finset.sum_le_sum fun I _ => hI₀ I (Finset.mem_univ I)
        _ = (Fintype.card (SubsetsOfCard (2 * N) (2 * S.card)) : ℝ) *
              rVolSq (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) := by simp
        _ ≤ (2 : ℝ) ^ (2 * N) * rVolSq (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) :=
            mul_le_mul_of_nonneg_right hcard (rVolSq_nonneg _)
    calc (∏ i ∈ S, hH.eigenvalues i) ^ 2
        ≤ (2 : ℝ) ^ (2 * N) * rVolSq (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) :=
          hsq_le_sum.trans hbound
      _ = ((2 : ℝ) ^ N) ^ 2 * (rVol (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id)) ^ 2 := by
          rw [← pow_mul, mul_comm N 2, rVol_sq]
      _ = ((2 : ℝ) ^ N * rVol (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id)) ^ 2 := by
          rw [mul_pow]
  have hnnL : 0 ≤ ∏ i ∈ S, hH.eigenvalues i :=
    Finset.prod_nonneg fun i _ => Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
  have hnnR : 0 ≤ (2 : ℝ) ^ N * rVol (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id) :=
    mul_nonneg (pow_nonneg (by norm_num) N) (rVol_nonneg _)
  nlinarith [sq_abs ((∏ i ∈ S, hH.eigenvalues i) -
    (2 : ℝ) ^ N * rVol (B_R.submatrix (I₀.1.orderEmbOfFin I₀.2) id))]

end CauchyBinetAndMinors

section MirskyAndApproxBank

/-- Squared Frobenius norm of a complex `m × n` matrix: `‖M‖_F² = ∑ i, ∑ j, ‖M i j‖²`. -/
noncomputable def frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2

lemma frobNormSq_eq_re_trace_mul_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq M = (Matrix.trace (M * Mᴴ)).re := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Right-multiplication by a unitary matrix preserves the squared Frobenius norm. -/
lemma frobNormSq_mul_unitary {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : V * Vᴴ = 1) :
    frobNormSq (M * V) = frobNormSq M := by
  rw [frobNormSq_eq_re_trace_mul_conjTranspose, frobNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc M V (Vᴴ * Mᴴ), ← Matrix.mul_assoc V Vᴴ Mᴴ,
    hV, Matrix.one_mul]

/-- **Mirsky / Hoffman–Wielandt singular-value perturbation against `dftMatrix N`:**
For any `B : Matrix (Fin N) (Fin N) ℂ` (`N ≥ 1`) and any diagonal unitary phase alignment
`D : Fin N → ℂ` (`∀ k, ‖D k‖ = 1`), the singular values `σ_i = √(λ_i(B Bᴴ))` satisfy
`∑ i, (σ_i - √N)² ≤ ‖diag(D) * B - F_N‖_F²`. -/
theorem mirsky_dft_singular_values {N : ℕ} (hN : 0 < N)
    (B : Matrix (Fin N) (Fin N) ℂ) (D : Fin N → ℂ) (hD : ∀ k : Fin N, ‖D k‖ = 1) :
    ∑ i : Fin N,
      (Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i) -
        Real.sqrt N) ^ 2 ≤
      frobNormSq (Matrix.diagonal D * B - dftMatrix N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ne : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrtN_pos)
  let sN : ℂ := ((Real.sqrt (N : ℝ) : ℝ) : ℂ)
  have hsN_ne : sN ≠ 0 := hsqrtN_ne
  have hsN_sq : sN * sN = (N : ℂ) := by
    change ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) = (N : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hN_pos)]
    simp
  have hsN_conj : star sN = sN := by simp [sN, RCLike.star_def]
  -- Unitary scaled DFT U = (1 / √N) • F_N
  let U : Matrix (Fin N) (Fin N) ℂ := sN⁻¹ • dftMatrix N
  have hU_mul : U * Uᴴ = 1 := by
    have h1 : U * Uᴴ = (sN⁻¹ * star sN⁻¹) • (dftMatrix N * (dftMatrix N)ᴴ) := by
      simp [U, Matrix.conjTranspose_smul, smul_smul, mul_comm]
    rw [h1, dftMatrix_mul_conjTranspose hN, smul_smul, star_inv₀, hsN_conj]
    have hcoef : sN⁻¹ * sN⁻¹ * (N : ℂ) = 1 := by
      rw [← hsN_sq]
      field_simp [hsN_ne]
    rw [hcoef, one_smul]
  have hU_mul' : Uᴴ * U = 1 := by
    have h1 : Uᴴ * U = (star sN⁻¹ * sN⁻¹) • ((dftMatrix N)ᴴ * dftMatrix N) := by
      simp [U, Matrix.conjTranspose_smul, smul_smul, mul_comm]
    rw [h1, dftMatrix_conjTranspose_mul hN, smul_smul, star_inv₀, hsN_conj]
    have hcoef : sN⁻¹ * sN⁻¹ * (N : ℂ) = 1 := by
      rw [← hsN_sq]
      field_simp [hsN_ne]
    rw [hcoef, one_smul]
  have hF_eq : dftMatrix N = sN • U := by
    simp only [U, smul_smul, mul_inv_cancel₀ hsN_ne, one_smul]
  -- Rotated matrix C = diag(D) * B * Uᴴ
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal D * B * Uᴴ
  have hDD : (Matrix.diagonal D)ᴴ * Matrix.diagonal D = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, RCLike.star_def]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD j]
        norm_num
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply_ne hjk]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hjb : b = j
      · subst hjb; simp [hjk]
      · simp [hjb]
  have hCHC_eq : Cᴴ * C = U * (Bᴴ * B) * Uᴴ := by
    have h1 : Cᴴ * C = (U * Bᴴ * (Matrix.diagonal D)ᴴ) * (Matrix.diagonal D * B * Uᴴ) := by
      simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1]
    calc (U * Bᴴ * (Matrix.diagonal D)ᴴ) * (Matrix.diagonal D * B * Uᴴ)
        = U * (Bᴴ * (((Matrix.diagonal D)ᴴ * Matrix.diagonal D) * (B * Uᴴ))) := by
            simp only [Matrix.mul_assoc]
      _ = U * (Bᴴ * (1 * (B * Uᴴ))) := by rw [hDD]
      _ = U * (Bᴴ * B) * Uᴴ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
  -- Eigenvalues of Cᴴ * C equal eigenvalues of B * Bᴴ
  set hCHC := Matrix.isHermitian_conjTranspose_mul_self C
  set hBBH := Matrix.isHermitian_mul_conjTranspose_self B
  have heig_eq : hCHC.eigenvalues = hBBH.eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
    rw [hCHC_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
      Matrix.charpoly_mul_comm]
  -- Let M = C - √N • 1 and V = hCHC.eigenvectorUnitary
  let M : Matrix (Fin N) (Fin N) ℂ := C - sN • (1 : Matrix (Fin N) (Fin N) ℂ)
  let V : Matrix (Fin N) (Fin N) ℂ := hCHC.eigenvectorUnitary
  have hV_unit : V * Vᴴ = 1 := by
    have := Unitary.coe_mul_star_self hCHC.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using this
  have hM_eq : M = (Matrix.diagonal D * B - dftMatrix N) * Uᴴ := by
    rw [Matrix.sub_mul, hF_eq, Matrix.smul_mul, hU_mul]
  have hfrob_eq : frobNormSq (M * V) = frobNormSq (Matrix.diagonal D * B - dftMatrix N) := by
    rw [frobNormSq_mul_unitary M V hV_unit, hM_eq, frobNormSq_mul_unitary _ Uᴴ
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_mul')]
  rw [← hfrob_eq]
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Column i of M * V is C *ᵥ v_i - sN • v_i where v_i = hCHC.eigenvectorBasis i
  let v : EuclideanSpace ℂ (Fin N) := hCHC.eigenvectorBasis i
  let cv : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (C *ᵥ ⇑v)
  let sv : EuclideanSpace ℂ (Fin N) := sN • v
  have hcol_eq : ∀ j : Fin N, (M * V) j i = (cv - sv) j := by
    intro j
    have hVcol : ∀ k : Fin N, V k i = v k := fun k => rfl
    have hMv : (M * V) j i = (M *ᵥ ⇑v) j := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hVcol]
    rw [hMv]
    change ((C - sN • 1) *ᵥ ⇑v) j = (C *ᵥ ⇑v) j - sN * v j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hnorm_v : ‖v‖ = 1 := hCHC.eigenvectorBasis.orthonormal.1 i
  have hnorm_sv : ‖sv‖ = Real.sqrt (N : ℝ) := by
    rw [norm_smul, hnorm_v, mul_one]
    change ‖((Real.sqrt (N : ℝ) : ℝ) : ℂ)‖ = Real.sqrt (N : ℝ)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_cv_sq : ‖cv‖ ^ 2 = hBBH.eigenvalues i := by
    have hnorm2 : ‖cv‖ ^ 2 = ∑ j : Fin N, ‖(C *ᵥ ⇑v) j‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq cv
    have hre_dot : (∑ j : Fin N, ‖(C *ᵥ ⇑v) j‖ ^ 2) = (star (C *ᵥ ⇑v) ⬝ᵥ (C *ᵥ ⇑v)).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hdot_eq : star (C *ᵥ ⇑v) ⬝ᵥ (C *ᵥ ⇑v) = ((hCHC.eigenvalues i : ℝ) : ℂ) := by
      have hstar : star (C *ᵥ ⇑v) = star (⇑v) ᵥ* Cᴴ := by
        rw [Matrix.star_mulVec]
      rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
        hCHC.mulVec_eigenvectorBasis i]
      have hsmul : star (⇑v) ⬝ᵥ ((hCHC.eigenvalues i) • (⇑v)) =
          ((hCHC.eigenvalues i : ℝ) : ℂ) * (star (⇑v) ⬝ᵥ (⇑v)) := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul]
        rfl
      rw [hsmul]
      have hv1 : star (⇑v) ⬝ᵥ (⇑v) = 1 := by
        have hinner : @inner ℂ (EuclideanSpace ℂ (Fin N)) _ v v = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hnorm_v]
          norm_num
        rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hv1, mul_one]
    rw [hnorm2, hre_dot, hdot_eq, Complex.ofReal_re, heig_eq]
  have hnorm_cv : ‖cv‖ = Real.sqrt (hBBH.eigenvalues i) := by
    rw [← hnorm_cv_sq, Real.sqrt_sq (norm_nonneg _)]
  have hrev : |Real.sqrt (hBBH.eigenvalues i) - Real.sqrt (N : ℝ)| ≤ ‖cv - sv‖ := by
    rw [← hnorm_cv, ← hnorm_sv]
    exact abs_norm_sub_norm_le cv sv
  have hsq_le : (Real.sqrt (hBBH.eigenvalues i) - Real.sqrt (N : ℝ)) ^ 2 ≤ ‖cv - sv‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hrev 2
  calc (Real.sqrt (hBBH.eigenvalues i) - Real.sqrt (N : ℝ)) ^ 2
      ≤ ‖cv - sv‖ ^ 2 := hsq_le
    _ = ∑ j : Fin N, ‖(cv - sv) j‖ ^ 2 := EuclideanSpace.norm_sq_eq (cv - sv)
    _ = ∑ j : Fin N, ‖(M * V) j i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcol_eq j]

/-- **Phase alignment from mismatch `≤ μ`:**
If every row `b_k` of `B : Matrix (Fin N) (Fin N) ℂ` has unnormalized norm `‖b_k‖₂² = N` and
achieves correlation `|⟨b_k, e_k⟩| ≥ √(1 - μ) * N` with the `k`-th DFT row, then there exists a
diagonal unitary phase alignment `D : Fin N → ℂ` (`∀ k, ‖D k‖ = 1`) such that
`‖diag(D) * B - F_N‖_F² ≤ 2 * (1 - √(1 - μ)) * N²`. -/
theorem exists_phase_align_frobNormSq_le {N : ℕ} {μ : ℝ}
    (B : Matrix (Fin N) (Fin N) ℂ)
    (hnorm : ∀ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2 = (N : ℝ))
    (hmis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, B k j * star (dftMatrix N k j)‖) :
    ∃ D : Fin N → ℂ, (∀ k : Fin N, ‖D k‖ = 1) ∧
      frobNormSq (Matrix.diagonal D * B - dftMatrix N) ≤
        2 * (1 - Real.sqrt (1 - μ)) * (N : ℝ) ^ 2 := by
  let z : Fin N → ℂ := fun k => ∑ j : Fin N, B k j * star (dftMatrix N k j)
  let D : Fin N → ℂ := fun k => if z k = 0 then 1 else star (z k) / ((‖z k‖ : ℝ) : ℂ)
  have hD_norm : ∀ k : Fin N, ‖D k‖ = 1 := by
    intro k
    dsimp only [D]
    split_ifs with hz
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hDz_re : ∀ k : Fin N, (D k * z k).re = ‖z k‖ := by
    intro k
    dsimp only [D]
    split_ifs with hz
    · simp [hz]
    · have hmul : star (z k) / ((‖z k‖ : ℝ) : ℂ) * z k = ((‖z k‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, RCLike.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
        have hnz : ((‖z k‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        exact mul_div_cancel_right₀ _ hnz
      rw [hmul, Complex.ofReal_re]
  refine ⟨D, hD_norm, ?_⟩
  unfold frobNormSq
  have hrow_le : ∀ k : Fin N,
      (∑ j : Fin N, ‖(Matrix.diagonal D * B - dftMatrix N) k j‖ ^ 2) ≤
        2 * (1 - Real.sqrt (1 - μ)) * (N : ℝ) := by
    intro k
    have hterm : ∀ j : Fin N,
        ‖(Matrix.diagonal D * B - dftMatrix N) k j‖ ^ 2 =
          ‖B k j‖ ^ 2 + 1 - 2 * (D k * (B k j * star (dftMatrix N k j))).re := by
      intro j
      have hentry : (Matrix.diagonal D * B - dftMatrix N) k j = D k * B k j - dftMatrix N k j := by
        simp [Matrix.diagonal_mul]
      rw [hentry]
      have hsq : ‖D k * B k j - dftMatrix N k j‖ ^ 2 =
          ‖D k * B k j‖ ^ 2 + ‖dftMatrix N k j‖ ^ 2 -
            2 * (D k * B k j * star (dftMatrix N k j)).re := by
        have h1 := Complex.normSq_sub (D k * B k j) (dftMatrix N k j)
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
        have h2 : (D k * B k j * star (dftMatrix N k j)).re =
            (D k * B k j * (starRingEnd ℂ) (dftMatrix N k j)).re := rfl
        rw [h2]
        linarith
      rw [hsq, norm_mul, hD_norm k, one_mul, dftMatrix_apply_norm N k j, one_pow, mul_assoc]
    have hsum :
        (∑ j : Fin N, ‖(Matrix.diagonal D * B - dftMatrix N) k j‖ ^ 2) =
          (∑ j : Fin N, ‖B k j‖ ^ 2) + (N : ℝ) - 2 * ‖z k‖ := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Complex.re_sum,
        ← Finset.mul_sum]
      rw [hDz_re k]
    rw [hsum, hnorm k]
    have hmk := hmis k
    linarith
  calc ∑ k : Fin N, ∑ j : Fin N, ‖(Matrix.diagonal D * B - dftMatrix N) k j‖ ^ 2
      ≤ ∑ _k : Fin N, (2 * (1 - Real.sqrt (1 - μ)) * (N : ℝ)) :=
        Finset.sum_le_sum fun k _ => hrow_le k
    _ = (N : ℝ) * (2 * (1 - Real.sqrt (1 - μ)) * (N : ℝ)) := by simp
    _ = 2 * (1 - Real.sqrt (1 - μ)) * (N : ℝ) ^ 2 := by ring

/-- **Markov counting of large singular values:**
If `∑ i : Fin N, (σ i - √N)² ≤ ε * N²` and `0 < γ`, then the set
`S = {i | σ i ≥ (1 - γ) * √N}` satisfies `|S| ≥ (1 - ε / γ²) * N`. -/
lemma card_large_singular_values {N : ℕ} (hN : 0 < N) {ε γ : ℝ} (hγ : 0 < γ)
    (σ : Fin N → ℝ)
    (hsum : ∑ i : Fin N, (σ i - Real.sqrt N) ^ 2 ≤ ε * (N : ℝ) ^ 2) :
    (1 - ε / γ ^ 2) * (N : ℝ) ≤
      ((Finset.univ.filter fun i : Fin N => (1 - γ) * Real.sqrt N ≤ σ i).card : ℝ) := by
  let S : Finset (Fin N) := Finset.univ.filter fun i => (1 - γ) * Real.sqrt N ≤ σ i
  let Sc : Finset (Fin N) := Finset.univ.filter fun i => ¬ ((1 - γ) * Real.sqrt N ≤ σ i)
  have hcard_add : S.card + Sc.card = N := by
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]
      intro i hiS hiSc
      exact (Finset.mem_filter.mp hiSc).2 (Finset.mem_filter.mp hiS).2
    have hunion : S ∪ Sc = Finset.univ := Finset.filter_union_filter_not_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hSc_lb : (Sc.card : ℝ) * (γ ^ 2 * (N : ℝ)) ≤ ∑ i ∈ Sc, (σ i - Real.sqrt N) ^ 2 := by
    calc (Sc.card : ℝ) * (γ ^ 2 * (N : ℝ))
        = ∑ _i ∈ Sc, (γ ^ 2 * (N : ℝ)) := by simp
      _ ≤ ∑ i ∈ Sc, (σ i - Real.sqrt N) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : σ i < (1 - γ) * Real.sqrt N := not_le.mp (Finset.mem_filter.mp hi).2
          have hdiff : γ * Real.sqrt N ≤ Real.sqrt N - σ i := by linarith
          have hnn : 0 ≤ γ * Real.sqrt N := mul_nonneg (le_of_lt hγ) (Real.sqrt_nonneg _)
          have hsq : (γ * Real.sqrt N) ^ 2 ≤ (Real.sqrt N - σ i) ^ 2 :=
            pow_le_pow_left₀ hnn hdiff 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
          linarith [show (Real.sqrt N - σ i) ^ 2 = (σ i - Real.sqrt N) ^ 2 by ring]
  have hSc_le_tot : ∑ i ∈ Sc, (σ i - Real.sqrt N) ^ 2 ≤ ∑ i : Fin N, (σ i - Real.sqrt N) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hSc_bound : (Sc.card : ℝ) * (γ ^ 2 * (N : ℝ)) ≤ ε * (N : ℝ) ^ 2 :=
    hSc_lb.trans (hSc_le_tot.trans hsum)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hSc_div : (Sc.card : ℝ) ≤ (ε / γ ^ 2) * (N : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ2_pos]
    have : (Sc.card : ℝ) * γ ^ 2 * (N : ℝ) ≤ (ε * (N : ℝ)) * (N : ℝ) := by
      linarith [show (Sc.card : ℝ) * γ ^ 2 * (N : ℝ) = (Sc.card : ℝ) * (γ ^ 2 * (N : ℝ)) by ring,
        show (ε * (N : ℝ)) * (N : ℝ) = ε * (N : ℝ) ^ 2 by ring]
    exact le_of_mul_le_mul_right this hN_pos
  have hcard_real : (S.card : ℝ) + (Sc.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_add
  linarith

/-- **Theorem A1b (Complex bounded-coefficient linear circuits, approximate frequency-covering bank):**
Let `A : Matrix (Fin K) (Fin N) ℂ` (`N ≥ 1`) be any linear template bank such that for every
Nyquist bin `k : Fin N`, some row `ι k` of `A` has unnormalized norm `‖b_k‖₂² = N` and achieves
mismatch `≤ μ` (`|⟨b_k, e_k⟩| ≥ √(1 - μ) * N`). Let `ε_μ = 2 * (1 - √(1 - μ))`.
Then for every `γ ∈ (0, 1)` satisfying `(1 - γ) * √N ≥ 1` and every `c > 1/2`, any `c`-bounded
complex linear circuit computing `A` requires at least
`((1 - ε_μ / γ²) * N * ((1/2) log₂ N + log₂ (1 - γ)) - N / 2) / log₂ (2 * c)` gates. -/
theorem burgisser_lotz_approx_bank_complex {K N numGates : ℕ} {μ γ c : ℝ}
    (hN : 0 < N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hNγ : 1 ≤ (1 - γ) * Real.sqrt N)
    (hc : 1 / 2 < c)
    (A : Matrix (Fin K) (Fin N) ℂ) (ι : Fin N → Fin K)
    (hnorm : ∀ k : Fin N, ∑ j : Fin N, ‖A (ι k) j‖ ^ 2 = (N : ℝ))
    (hmis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, A (ι k) j * star (dftMatrix N k j)‖)
    {C : LinearCircuit ℂ N numGates} (hC : C.Bounded c) (hcomp : C.Computes A) :
    ((1 - (2 * (1 - Real.sqrt (1 - μ))) / γ ^ 2) * (N : ℝ) *
        ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) - (N : ℝ) / 2) /
      Real.logb 2 (2 * c) ≤ (numGates : ℝ) := by
  let B : Matrix (Fin N) (Fin N) ℂ := A.submatrix ι id
  let ε : ℝ := 2 * (1 - Real.sqrt (1 - μ))
  have hB_norm : ∀ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2 = (N : ℝ) := hnorm
  have hB_mis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, B k j * star (dftMatrix N k j)‖ := hmis
  rcases exists_phase_align_frobNormSq_le B hB_norm hB_mis with ⟨D, hD_norm, hD_frob⟩
  set hH := Matrix.isHermitian_mul_conjTranspose_self B
  let σ : Fin N → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hmirsky : ∑ i : Fin N, (σ i - Real.sqrt N) ^ 2 ≤ ε * (N : ℝ) ^ 2 :=
    (mirsky_dft_singular_values hN B D hD_norm).trans hD_frob
  let S : Finset (Fin N) := Finset.univ.filter fun i => (1 - γ) * Real.sqrt N ≤ σ i
  have hS_card : (1 - ε / γ ^ 2) * (N : ℝ) ≤ (S.card : ℝ) :=
    card_large_singular_values hN hγ0 σ hmirsky
  have hprod_lb : ((1 - γ) * Real.sqrt N) ^ (2 * S.card) ≤ ∏ i ∈ S, hH.eigenvalues i := by
    have hnonneg : 0 ≤ (1 - γ) * Real.sqrt N := by linarith
    calc ((1 - γ) * Real.sqrt N) ^ (2 * S.card)
        = (((1 - γ) * Real.sqrt N) ^ 2) ^ S.card := by rw [← pow_mul]
      _ = ∏ _i ∈ S, ((1 - γ) * Real.sqrt N) ^ 2 := by simp
      _ ≤ ∏ i ∈ S, hH.eigenvalues i := by
          refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i hi => ?_
          have hσi : (1 - γ) * Real.sqrt N ≤ σ i := (Finset.mem_filter.mp hi).2
          have hsq : ((1 - γ) * Real.sqrt N) ^ 2 ≤ (σ i) ^ 2 :=
            pow_le_pow_left₀ hnonneg hσi 2
          rwa [Real.sq_sqrt (Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i)] at hsq
  rcases exists_row_submatrix_rVolSq_ge_prod_eigenvalues B S with ⟨I, hI⟩
  have hvol_ub : rVol (B.submatrix (I.1.orderEmbOfFin I.2) id) ≤ (2 * c) ^ numGates := by
    have hsub : B.submatrix (I.1.orderEmbOfFin I.2) id =
        A.submatrix (ι ∘ I.1.orderEmbOfFin I.2) id := by
      ext p j; rfl
    rw [hsub]
    exact C.rVol_submatrix_le (by linarith) hC hcomp (ι ∘ I.1.orderEmbOfFin I.2)
  have hmain_pow :
      ((1 - γ) * Real.sqrt N) ^ (2 * S.card) ≤ (2 : ℝ) ^ N * (2 * c) ^ (2 * numGates) := by
    calc ((1 - γ) * Real.sqrt N) ^ (2 * S.card)
        ≤ ∏ i ∈ S, hH.eigenvalues i := hprod_lb
      _ ≤ (2 : ℝ) ^ N * rVolSq (B.submatrix (I.1.orderEmbOfFin I.2) id) := hI
      _ = (2 : ℝ) ^ N * (rVol (B.submatrix (I.1.orderEmbOfFin I.2) id)) ^ 2 := by rw [rVol_sq]
      _ ≤ (2 : ℝ) ^ N * ((2 * c) ^ numGates) ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (rVol_nonneg _) hvol_ub 2) (pow_nonneg (by norm_num) N)
      _ = (2 : ℝ) ^ N * (2 * c) ^ (2 * numGates) := by rw [← pow_mul, mul_comm numGates 2]
  -- Take log₂ of both sides
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have h2c_gt1 : 1 < 2 * c := by linarith
  have hlog2c_pos : 0 < Real.logb 2 (2 * c) := Real.logb_pos h2_gt1 h2c_gt1
  have hbase_pos : 0 < (1 - γ) * Real.sqrt N := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hlog_ineq :
      Real.logb 2 (((1 - γ) * Real.sqrt N) ^ (2 * S.card)) ≤
        Real.logb 2 ((2 : ℝ) ^ N * (2 * c) ^ (2 * numGates)) :=
    Real.logb_le_logb_of_le h2_gt1 (pow_pos hbase_pos _) hmain_pow
  rw [Real.logb_pow, Real.logb_mul (pow_ne_zero N (by norm_num))
      (pow_ne_zero _ (by linarith)),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2_gt1, mul_one] at hlog_ineq
  have hlog_base :
      Real.logb 2 ((1 - γ) * Real.sqrt N) =
        (1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ) := by
    rw [Real.logb_mul (ne_of_gt h1γ_pos) (ne_of_gt (Real.sqrt_pos.mpr hN_pos)),
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hN_pos]
    ring
  have hlog_base_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ) := by
    rw [← hlog_base]
    exact Real.logb_nonneg h2_gt1 hNγ
  rw [hlog_base] at hlog_ineq
  push_cast at hlog_ineq
  have hstep :
      (1 - ε / γ ^ 2) * (N : ℝ) * ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) ≤
        (S.card : ℝ) * ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) :=
    mul_le_mul_of_nonneg_right hS_card hlog_base_nonneg
  rw [div_le_iff₀ hlog2c_pos]
  linarith

/-- **Theorem A1b (Real `2N × 2N` bounded-coefficient linear circuits, `NOTES_v2.md` §3.1):**
Let `A : Matrix (Fin K) (Fin N) ℂ` (`N ≥ 1`) be any linear template bank covering every Nyquist
frequency `k : Fin N` via a row `ι k` of unnormalized norm `‖b_k‖₂² = N` and mismatch `≤ μ`
(`|⟨b_k, e_k⟩| ≥ √(1 - μ) * N`), with `ε_μ = 2 * (1 - √(1 - μ))`.
Then for every `γ ∈ (0, 1)` with `(1 - γ) * √N ≥ 1` and every `c > 1/2`, any `c`-bounded real
linear circuit on `2N` real inputs computing `complexToRealMatrix A` requires at least
`2 * ((1 - ε_μ / γ²) * N * ((1/2) log₂ N + log₂ (1 - γ)) - N / 2) / log₂ (2 * c)` real gates. -/
theorem burgisser_lotz_approx_bank_real {K N numGates : ℕ} {μ γ c : ℝ}
    (hN : 0 < N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hNγ : 1 ≤ (1 - γ) * Real.sqrt N)
    (hc : 1 / 2 < c)
    (A : Matrix (Fin K) (Fin N) ℂ) (ι : Fin N → Fin K)
    (hnorm : ∀ k : Fin N, ∑ j : Fin N, ‖A (ι k) j‖ ^ 2 = (N : ℝ))
    (hmis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, A (ι k) j * star (dftMatrix N k j)‖)
    {C : LinearCircuit ℝ (2 * N) numGates} (hC : C.Bounded c)
    (hcomp : C.Computes (complexToRealMatrix A)) :
    (2 * ((1 - (2 * (1 - Real.sqrt (1 - μ))) / γ ^ 2) * (N : ℝ) *
        ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) - (N : ℝ) / 2)) /
      Real.logb 2 (2 * c) ≤ (numGates : ℝ) := by
  let B : Matrix (Fin N) (Fin N) ℂ := A.submatrix ι id
  let ε : ℝ := 2 * (1 - Real.sqrt (1 - μ))
  rcases exists_phase_align_frobNormSq_le B hnorm hmis with ⟨D, hD_norm, hD_frob⟩
  set hH := Matrix.isHermitian_mul_conjTranspose_self B
  let σ : Fin N → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hmirsky : ∑ i : Fin N, (σ i - Real.sqrt N) ^ 2 ≤ ε * (N : ℝ) ^ 2 :=
    (mirsky_dft_singular_values hN B D hD_norm).trans hD_frob
  let S : Finset (Fin N) := Finset.univ.filter fun i => (1 - γ) * Real.sqrt N ≤ σ i
  have hS_card : (1 - ε / γ ^ 2) * (N : ℝ) ≤ (S.card : ℝ) :=
    card_large_singular_values hN hγ0 σ hmirsky
  have hprod_lb : ((1 - γ) * Real.sqrt N) ^ (2 * S.card) ≤ ∏ i ∈ S, hH.eigenvalues i := by
    have hnonneg : 0 ≤ (1 - γ) * Real.sqrt N := by linarith
    calc ((1 - γ) * Real.sqrt N) ^ (2 * S.card)
        = (((1 - γ) * Real.sqrt N) ^ 2) ^ S.card := by rw [← pow_mul]
      _ = ∏ _i ∈ S, ((1 - γ) * Real.sqrt N) ^ 2 := by simp
      _ ≤ ∏ i ∈ S, hH.eigenvalues i := by
          refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i hi => ?_
          have hσi : (1 - γ) * Real.sqrt N ≤ σ i := (Finset.mem_filter.mp hi).2
          have hsq : ((1 - γ) * Real.sqrt N) ^ 2 ≤ (σ i) ^ 2 :=
            pow_le_pow_left₀ hnonneg hσi 2
          rwa [Real.sq_sqrt (Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i)] at hsq
  rcases exists_real_row_submatrix_rVol_ge_prod_eigenvalues B S with ⟨I, hI⟩
  -- Every row of `complexToRealMatrix B` is a row of `complexToRealMatrix A`
  let ι_R : Fin (2 * N) → Fin (2 * K) := fun idx =>
    sumFinEquivTwoMul K (Sum.map ι ι ((sumFinEquivTwoMul N).symm idx))
  have hB_R_sub : complexToRealMatrix B = (complexToRealMatrix A).submatrix ι_R id := by
    ext i j
    simp only [complexToRealMatrix, submatrix_apply, id_eq, ι_R, Equiv.symm_apply_apply]
    cases (sumFinEquivTwoMul N).symm i <;> cases (sumFinEquivTwoMul N).symm j <;>
      rfl
  have hvol_ub :
      rVol ((complexToRealMatrix B).submatrix (I.1.orderEmbOfFin I.2) id) ≤ (2 * c) ^ numGates := by
    have hsub : (complexToRealMatrix B).submatrix (I.1.orderEmbOfFin I.2) id =
        (complexToRealMatrix A).submatrix (ι_R ∘ I.1.orderEmbOfFin I.2) id := by
      rw [hB_R_sub]
      ext p j; rfl
    rw [hsub]
    exact C.rVol_submatrix_le (by linarith) hC hcomp (ι_R ∘ I.1.orderEmbOfFin I.2)
  have hmain_pow :
      ((1 - γ) * Real.sqrt N) ^ (2 * S.card) ≤ (2 : ℝ) ^ N * (2 * c) ^ numGates := by
    calc ((1 - γ) * Real.sqrt N) ^ (2 * S.card)
        ≤ ∏ i ∈ S, hH.eigenvalues i := hprod_lb
      _ ≤ (2 : ℝ) ^ N * rVol ((complexToRealMatrix B).submatrix (I.1.orderEmbOfFin I.2) id) := hI
      _ ≤ (2 : ℝ) ^ N * (2 * c) ^ numGates :=
          mul_le_mul_of_nonneg_left hvol_ub (pow_nonneg (by norm_num) N)
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have h2c_gt1 : 1 < 2 * c := by linarith
  have hlog2c_pos : 0 < Real.logb 2 (2 * c) := Real.logb_pos h2_gt1 h2c_gt1
  have hbase_pos : 0 < (1 - γ) * Real.sqrt N := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hlog_ineq :
      Real.logb 2 (((1 - γ) * Real.sqrt N) ^ (2 * S.card)) ≤
        Real.logb 2 ((2 : ℝ) ^ N * (2 * c) ^ numGates) :=
    Real.logb_le_logb_of_le h2_gt1 (pow_pos hbase_pos _) hmain_pow
  rw [Real.logb_pow, Real.logb_mul (pow_ne_zero N (by norm_num))
      (pow_ne_zero _ (by linarith)),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2_gt1, mul_one] at hlog_ineq
  have hlog_base :
      Real.logb 2 ((1 - γ) * Real.sqrt N) =
        (1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ) := by
    rw [Real.logb_mul (ne_of_gt h1γ_pos) (ne_of_gt (Real.sqrt_pos.mpr hN_pos)),
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hN_pos]
    ring
  have hlog_base_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ) := by
    rw [← hlog_base]
    exact Real.logb_nonneg h2_gt1 hNγ
  rw [hlog_base] at hlog_ineq
  push_cast at hlog_ineq
  have hstep :
      (1 - ε / γ ^ 2) * (N : ℝ) * ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) ≤
        (S.card : ℝ) * ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) :=
    mul_le_mul_of_nonneg_right hS_card hlog_base_nonneg
  rw [div_le_iff₀ hlog2c_pos]
  linarith

/-- Specialisation of Theorem A1b (real `2N × 2N`) to `c = 1`. -/
theorem burgisser_lotz_approx_bank_real_c1 {K N numGates : ℕ} {μ γ : ℝ}
    (hN : 0 < N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hNγ : 1 ≤ (1 - γ) * Real.sqrt N)
    (A : Matrix (Fin K) (Fin N) ℂ) (ι : Fin N → Fin K)
    (hnorm : ∀ k : Fin N, ∑ j : Fin N, ‖A (ι k) j‖ ^ 2 = (N : ℝ))
    (hmis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, A (ι k) j * star (dftMatrix N k j)‖)
    {C : LinearCircuit ℝ (2 * N) numGates} (hC : C.Bounded 1)
    (hcomp : C.Computes (complexToRealMatrix A)) :
    2 * ((1 - (2 * (1 - Real.sqrt (1 - μ))) / γ ^ 2) * (N : ℝ) *
        ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) - (N : ℝ) / 2) ≤ (numGates : ℝ) := by
  have h := burgisser_lotz_approx_bank_real hN hγ0 hγ1 hNγ (by norm_num : (1 : ℝ) / 2 < 1)
    A ι hnorm hmis hC hcomp
  have hlog2 : Real.logb 2 (2 * (1 : ℝ)) = 1 := by
    rw [mul_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rwa [hlog2, div_one] at h

/-- Specialisation of Theorem A1b (real `2N × 2N`) to `c = 2`. -/
theorem burgisser_lotz_approx_bank_real_c2 {K N numGates : ℕ} {μ γ : ℝ}
    (hN : 0 < N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hNγ : 1 ≤ (1 - γ) * Real.sqrt N)
    (A : Matrix (Fin K) (Fin N) ℂ) (ι : Fin N → Fin K)
    (hnorm : ∀ k : Fin N, ∑ j : Fin N, ‖A (ι k) j‖ ^ 2 = (N : ℝ))
    (hmis : ∀ k : Fin N,
      Real.sqrt (1 - μ) * (N : ℝ) ≤ ‖∑ j : Fin N, A (ι k) j * star (dftMatrix N k j)‖)
    {C : LinearCircuit ℝ (2 * N) numGates} (hC : C.Bounded 2)
    (hcomp : C.Computes (complexToRealMatrix A)) :
    (1 - (2 * (1 - Real.sqrt (1 - μ))) / γ ^ 2) * (N : ℝ) *
        ((1 / 2 : ℝ) * Real.logb 2 N + Real.logb 2 (1 - γ)) - (N : ℝ) / 2 ≤ (numGates : ℝ) := by
  have h := burgisser_lotz_approx_bank_real hN hγ0 hγ1 hNγ (by norm_num : (1 : ℝ) / 2 < 2)
    A ι hnorm hmis hC hcomp
  have hlog4 : Real.logb 2 (2 * (2 : ℝ)) = 2 := by
    have h4 : (2 * (2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hlog4] at h
  linarith

end MirskyAndApproxBank

end GWCeiling.Morgenstern

-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.HankelScale

/-!
# Contractive linear representation on the residual space (package `ResidualRep`)

For `g` supported on words of length `≤ D` there are `r = hankelRank g` matrices `A_i`, vectors `ω, γ ∈ ℝ^r`
with `g_I = ω ⬝ A_{i_k} ⋯ A_{i_1} γ` for every word `I`, `‖γ‖² = ∑_{|I| ≤ D} g_I²`, `‖ω‖ ≤ 1` and
`∑_i ‖A_i x‖² ≤ ‖x‖²`.

This is ORDERED.md sect. 2 / LOWER.md Thm 2.1 ("equip V with the ordinary squared coefficient norm; the maps
D_i v = (v_{iJ})_J preserve V and satisfy ∑_i ‖D_i v‖² ≤ ‖v‖²"), written in an orthonormal basis of `V`.

Proof plan.
1. `V = residualSpan g`, finite-dimensional (`residualSpan_fd`), every `v ∈ V` supported on length `≤ D`
   (`Submodule.span_induction`).
2. Shift `D_i v = (J ↦ v (i :: J))` maps residuals to residuals (`res g I` ↦ `res g (I ++ [i])`,
   `List.append_assoc`), hence `V` to `V` (`Submodule.span_le`, `Submodule.map`).
3. Coordinates: the linear map `T : V → EuclideanSpace ℝ W`, `W = {J // J.length ≤ D}` realised as the
   finset `(range (D+1)).biUnion (fun j => univ.image List.ofFn)` (subtype of a `Finset`, a `Fintype`),
   `T v = (v J)_J`, is injective on `V`; `‖T v‖² = ∑_{|J|≤D} v_J²`.
   Take `b := stdOrthonormalBasis ℝ (LinearMap.range T)` reindexed to `Fin r` with
   `finrank (range T) = finrank V = r` (`LinearMap.finrank_range_of_inj`, `Fin.castOrderIso` / `OrthonormalBasis.reindex`).
4. `A_i a c = ⟪b a, T (D_i (T⁻¹ (b c)))⟫`, `ω a = (T⁻¹ (b a)) []`, `γ a = ⟪b a, T g⟫`.
   `R.val I = (D_I g) [] = g I` by induction on `I` (`LinRep.wordMat`, `Matrix.mulVec_mulVec`,
   `OrthonormalBasis.sum_repr`).
5. Contractivity: `∑_i ‖A_i x‖² = ∑_i ‖T D_i v‖² = ∑_i ∑_{|J|≤D} v(iJ)² ≤ ∑_{|J|≤D} v_J² = ‖x‖²`
   (`OrthonormalBasis.sum_inner_mul_inner`/Parseval `OrthonormalBasis.sum_sq_norm_inner`, support of `v`,
   reindex words `i :: J`); `‖ω‖² = ∑_a ⟪b a, T δ_∅⟫² ≤ ‖T δ_∅‖² ≤ 1` (Bessel, `Orthonormal.sum_inner_products_le`).
   Note `δ_∅` need not lie in `V`; use the orthogonal projection or Bessel directly.
Hard package (about 300-400 lines); the representation existence is the only place where the inner product is used.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Words of length at most `D` and their Euclidean coordinates -/

/-- Words of length `≤ D`, as a finset: the images of `Fin j → ι` under `List.ofFn` for `j ≤ D`. -/
private noncomputable def wordsUpTo (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) : Finset (List ι) :=
  (range (D + 1)).biUnion fun j => (univ : Finset (Fin j → ι)).image List.ofFn

/-- Membership in `wordsUpTo` is the length bound. -/
private lemma mem_wordsUpTo {D : ℕ} {J : List ι} : J ∈ wordsUpTo ι D ↔ J.length ≤ D := by
  unfold wordsUpTo
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, w, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro h
    exact ⟨J.length, by omega, J.get, List.ofFn_get J⟩

/-- The sum of squares over `wordsUpTo` is the squared norm `normSqUpTo`. -/
private lemma sum_wordsUpTo (g : List ι → ℝ) (D : ℕ) :
    ∑ J ∈ wordsUpTo ι D, g J ^ 2 = normSqUpTo g D := by
  unfold wordsUpTo normSqUpTo lenNormSq
  rw [sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_image]
    intro w _ w' _ h
    exact List.ofFn_injective h
  · intro j _ j' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJ hJ'
    simp only [mem_image, mem_univ, true_and] at hJ hJ'
    obtain ⟨w, rfl⟩ := hJ
    obtain ⟨w', hw'⟩ := hJ'
    have := congrArg List.length hw'
    simp only [List.length_ofFn] at this
    exact hne this.symm

/-- Enumeration of the words of length `≤ D` by `Fin` (the Euclidean space needs a `Type`-indexed family). -/
private noncomputable def sig (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    ↥(wordsUpTo ι D) ≃ Fin (Fintype.card ↥(wordsUpTo ι D)) :=
  Fintype.equivFin _

/-- Euclidean coordinates indexed by the words of length `≤ D`. -/
private abbrev Coord (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (Fintype.card ↥(wordsUpTo ι D)))

/-- Coefficient function of a coordinate vector: its value on `L ∈ wordsUpTo ι D`, zero elsewhere. -/
private noncomputable def toList (D : ℕ) (x : Coord ι D) : List ι → ℝ :=
  fun L => if h : L ∈ wordsUpTo ι D then x.ofLp (sig ι D ⟨L, h⟩) else 0

private lemma toList_eq_zero {D : ℕ} (x : Coord ι D) {L : List ι} (hL : L ∉ wordsUpTo ι D) :
    toList D x L = 0 := by
  simp [toList, hL]

/-- Restriction of a word series to the words of length `≤ D`. -/
private noncomputable def rho (D : ℕ) : (List ι → ℝ) →ₗ[ℝ] Coord ι D where
  toFun v := WithLp.toLp 2 (fun k => v ((sig ι D).symm k).1)
  map_add' v w := by ext k; simp
  map_smul' c v := by ext k; simp

private lemma toList_rho (D : ℕ) (v : List ι → ℝ) (L : List ι) :
    toList D (rho D v) L = if L ∈ wordsUpTo ι D then v L else 0 := by
  by_cases h : L ∈ wordsUpTo ι D <;> simp [toList, rho, h]

private lemma toList_add {D : ℕ} (x y : Coord ι D) (L : List ι) :
    toList D (x + y) L = toList D x L + toList D y L := by
  by_cases h : L ∈ wordsUpTo ι D <;> simp [toList, h]

private lemma toList_smul {D : ℕ} (c : ℝ) (x : Coord ι D) (L : List ι) :
    toList D (c • x) L = c * toList D x L := by
  by_cases h : L ∈ wordsUpTo ι D <;> simp [toList, h]

/-- Two coordinate vectors with the same coefficient functions are equal. -/
private lemma toList_sig {D : ℕ} (x : Coord ι D) (k : Fin (Fintype.card ↥(wordsUpTo ι D))) :
    toList D x ((sig ι D).symm k).1 = x.ofLp k := by
  unfold toList
  rw [dif_pos ((sig ι D).symm k).2]
  simp

private lemma eq_of_toList {D : ℕ} {x y : Coord ι D} (h : ∀ L, toList D x L = toList D y L) : x = y := by
  ext k
  have := h ((sig ι D).symm k).1
  rwa [toList_sig, toList_sig] at this

/-- Shift `x ↦ (J ↦ x(i :: J))` on coordinates (the contribution of a first letter `i`). -/
private noncomputable def shiftE (D : ℕ) (i : ι) : Coord ι D →ₗ[ℝ] Coord ι D where
  toFun x := WithLp.toLp 2 (fun k => toList D x (i :: ((sig ι D).symm k).1))
  map_add' x y := by ext k; simp [toList_add]
  map_smul' c x := by ext k; simp [toList_smul]

private lemma toList_shiftE {D : ℕ} (i : ι) (x : Coord ι D) (K : List ι) :
    toList D (shiftE D i x) K = toList D x (i :: K) := by
  by_cases hK : K ∈ wordsUpTo ι D
  · simp [toList, shiftE, hK]
  · have hiK : i :: K ∉ wordsUpTo ι D := by
      rw [mem_wordsUpTo] at hK ⊢
      simp only [List.length_cons] at hK ⊢
      omega
    rw [toList_eq_zero _ hK, toList_eq_zero _ hiK]

/-- Euclidean inner product in coefficients. -/
private lemma inner_coord {D : ℕ} (x y : Coord ι D) :
    inner ℝ x y = ∑ L ∈ wordsUpTo ι D, toList D x L * toList D y L := by
  calc inner ℝ x y = ∑ k, inner ℝ (x.ofLp k) (y.ofLp k) := PiLp.inner_apply x y
    _ = ∑ k, toList D x ((sig ι D).symm k).1 * toList D y ((sig ι D).symm k).1 :=
        Finset.sum_congr rfl fun k _ => by
          rw [toList_sig, toList_sig]
          simp [mul_comm]
    _ = ∑ J : ↥(wordsUpTo ι D), toList D x J.1 * toList D y J.1 :=
        (sig ι D).symm.sum_comp (fun J => toList D x J.1 * toList D y J.1)
    _ = ∑ L ∈ wordsUpTo ι D, toList D x L * toList D y L :=
        Finset.sum_coe_sort _ (fun L => toList D x L * toList D y L)

/-- Squared norm in coefficients. -/
private lemma norm_sq_coord {D : ℕ} (x : Coord ι D) :
    ‖x‖ ^ 2 = ∑ L ∈ wordsUpTo ι D, toList D x L ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]
  simp [sq]

/-- The shift is a contraction on coordinates: `∑ᵢ ‖shiftE i x‖² ≤ ‖x‖²`. -/
private lemma sum_norm_shiftE_le {D : ℕ} (x : Coord ι D) :
    ∑ i : ι, ‖shiftE D i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [norm_sq_coord, toList_shiftE]
  have h1 : ∑ i : ι, ∑ K ∈ wordsUpTo ι D, toList D x (i :: K) ^ 2
      = ∑ p ∈ (univ : Finset ι) ×ˢ wordsUpTo ι D, toList D x (p.1 :: p.2) ^ 2 := by
    rw [Finset.sum_product]
  have hinj : Set.InjOn (fun p : ι × List ι => p.1 :: p.2)
      ↑((univ : Finset ι) ×ˢ wordsUpTo ι D) := by
    rintro ⟨a, K⟩ _ ⟨b, K'⟩ _ h
    simp only [List.cons.injEq] at h
    simp [h.1, h.2]
  have h2 : ∑ p ∈ (univ : Finset ι) ×ˢ wordsUpTo ι D, toList D x (p.1 :: p.2) ^ 2
      = ∑ L ∈ ((univ : Finset ι) ×ˢ wordsUpTo ι D).image (fun p : ι × List ι => p.1 :: p.2),
          toList D x L ^ 2 :=
    (Finset.sum_image (f := fun L => toList D x L ^ 2) hinj).symm
  have h3 : ∑ L ∈ ((univ : Finset ι) ×ˢ wordsUpTo ι D).image (fun p : ι × List ι => p.1 :: p.2),
          toList D x L ^ 2
      ≤ ∑ L ∈ ((univ : Finset ι) ×ˢ wordsUpTo ι D).image (fun p : ι × List ι => p.1 :: p.2)
          ∪ wordsUpTo ι D, toList D x L ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun L _ _ => sq_nonneg _)
  have h4 : ∑ L ∈ wordsUpTo ι D, toList D x L ^ 2
      = ∑ L ∈ ((univ : Finset ι) ×ˢ wordsUpTo ι D).image (fun p : ι × List ι => p.1 :: p.2)
          ∪ wordsUpTo ι D, toList D x L ^ 2 := by
    apply Finset.sum_subset Finset.subset_union_right
    intro L _ hL
    rw [toList_eq_zero x hL]
    simp
  rw [h1, h2]
  exact h3.trans h4.symm.le

/-! ### Residual vectors -/

/-- Every residual of the residual span vanishes on words longer than `D`. -/
private lemma residualSpan_supp (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) :
    ∀ v ∈ residualSpan g, ∀ J : List ι, D < J.length → v J = 0 := by
  let S : Submodule ℝ (List ι → ℝ) :=
    { carrier := {v | ∀ J : List ι, D < J.length → v J = 0}
      add_mem' := fun {v w} hv hw J hJ => by simp [hv J hJ, hw J hJ]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv J hJ => by simp [hv J hJ] }
  have hle : residualSpan g ≤ S := by
    unfold residualSpan
    rw [Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    intro J hJ
    show g (I ++ J) = 0
    apply hsupp
    rw [List.length_append]
    omega
  exact fun v hv J hJ => hle hv J hJ

/-- Coordinates of the residual span, as a linear map. -/
private noncomputable def rhoV (g : List ι → ℝ) (D : ℕ) : residualSpan g →ₗ[ℝ] Coord ι D :=
  (rho D).comp (residualSpan g).subtype

private lemma rhoV_injective (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) :
    Function.Injective (rhoV g D) := by
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  apply Subtype.ext
  funext L
  by_cases hL : L ∈ wordsUpTo ι D
  · have := congrArg (fun y : Coord ι D => toList D y L) h
    simpa [rhoV, toList_rho, hL] using this
  · have hLlen : D < L.length := by
      rw [mem_wordsUpTo] at hL
      omega
    show v L = w L
    rw [residualSpan_supp g D hsupp v hv L hLlen, residualSpan_supp g D hsupp w hw L hLlen]

/-- The basic identity behind the representation: shifting the residual of `K` gives the residual of `K ++ [i]`. -/
private lemma shiftE_rho_res (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) (K : List ι) (i : ι) :
    shiftE D i (rho D (fun J => g (K ++ J))) = rho D (fun J => g ((K ++ [i]) ++ J)) := by
  apply eq_of_toList
  intro L
  rw [toList_shiftE, toList_rho, toList_rho]
  by_cases hiL : i :: L ∈ wordsUpTo ι D
  · have hL : L ∈ wordsUpTo ι D := by
      rw [mem_wordsUpTo] at hiL ⊢
      simp only [List.length_cons] at hiL
      omega
    rw [if_pos hiL, if_pos hL]
    simp
  · by_cases hL : L ∈ wordsUpTo ι D
    · rw [if_neg hiL, if_pos hL]
      rw [mem_wordsUpTo] at hiL
      simp only [List.length_cons] at hiL
      symm
      apply hsupp
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [if_neg hiL, if_neg hL]

/-! ### The representation on a basis of the residual space -/

/-- Wordmatrix recursion: if every letter acts on the vectors `X K` by `X K ↦ X (K ++ [i])`, then
`wordMat I` acts by `X K ↦ X (K ++ I)`. -/
private lemma wordMat_mulVec_eq {n : ℕ} (R : LinRep ι n) (X : List ι → Fin n → ℝ)
    (hA : ∀ (i : ι) (K : List ι), R.A i *ᵥ X K = X (K ++ [i])) :
    ∀ (I K : List ι), R.wordMat I *ᵥ X K = X (K ++ I) := by
  intro I
  induction I with
  | nil => intro K; simp [LinRep.wordMat]
  | cons i I ih =>
    intro K
    rw [LinRep.wordMat, ← Matrix.mulVec_mulVec, hA, ih]
    simp

/-- Core construction: an orthonormal basis of the coordinate image of the residual span gives the
contractive representation. -/
private theorem rep_of_basis (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) (n : ℕ)
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (rhoV g D))) :
    ∃ R : LinRep ι n, R.Contractive ∧ nsq R.γ = normSqUpTo g D ∧ ∀ I, R.val I = g I := by
  let e : Fin n → Coord ι D := fun a => ((b a : LinearMap.range (rhoV g D)) : Coord ι D)
  let δ : Coord ι D := rho D deltaNil
  let yv : List ι → Coord ι D := fun K => rho D (res g K)
  let X : List ι → Fin n → ℝ := fun K a => inner ℝ (e a) (yv K)
  have hyv : ∀ K, yv K ∈ LinearMap.range (rhoV g D) := fun K =>
    ⟨⟨res g K, Submodule.subset_span ⟨K, rfl⟩⟩, rfl⟩
  have h0 : ([] : List ι) ∈ wordsUpTo ι D := mem_wordsUpTo.2 (by simp)
  have hon : ∀ a c, inner ℝ (e a) (e c) = if a = c then 1 else 0 := by
    intro a c
    simpa [e] using b.inner_eq_ite a c
  have hv : Orthonormal ℝ e := orthonormal_iff_ite.2 hon
  -- Bessel inequality in the coordinate space
  have bessel : ∀ z : Coord ι D, ∑ a, inner ℝ (e a) z ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    have := hv.sum_inner_products_le (s := Finset.univ) z
    simpa [Real.norm_eq_abs, sq_abs] using this
  -- expansion of a vector of the image in the basis
  have expandU : ∀ y : LinearMap.range (rhoV g D),
      (y : Coord ι D) = ∑ c, inner ℝ (e c) (y : Coord ι D) • e c := by
    intro y
    have h := b.sum_repr' y
    have h' := congrArg (fun z : LinearMap.range (rhoV g D) => (z : Coord ι D)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← Submodule.coe_inner] at h'
    exact h'.symm
  -- Parseval in the image
  have parseval : ∀ y : LinearMap.range (rhoV g D),
      ∑ a, inner ℝ (e a) (y : Coord ι D) ^ 2 = ‖(y : Coord ι D)‖ ^ 2 := by
    intro y
    have h1 : ∑ a, inner ℝ (e a) (y : Coord ι D) ^ 2
        = ∑ a, ‖inner ℝ (b a) y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      simp only [e, Submodule.coe_inner]
    rw [h1, b.sum_sq_norm_inner_right y, Submodule.coe_norm]
  -- a linear map applied to a basis expansion
  have expandS : ∀ (S : Coord ι D →ₗ[ℝ] Coord ι D) (y : LinearMap.range (rhoV g D)) (a : Fin n),
      ∑ c, inner ℝ (e a) (S (e c)) * inner ℝ (e c) (y : Coord ι D)
        = inner ℝ (e a) (S (y : Coord ι D)) := by
    intro S y a
    conv_rhs => rw [expandU y]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  -- the other expansion
  have expandInner : ∀ (z : Coord ι D) (y : LinearMap.range (rhoV g D)),
      ∑ c, inner ℝ z (e c) * inner ℝ (e c) (y : Coord ι D) = inner ℝ z (y : Coord ι D) := by
    intro z y
    conv_rhs => rw [expandU y]
    simp only [inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  -- residual vectors move under the shift
  have hshift : ∀ (K : List ι) (i : ι), shiftE D i (yv K) = yv (K ++ [i]) :=
    fun K i => shiftE_rho_res g D hsupp K i
  -- the representation
  let Amat : ι → Matrix (Fin n) (Fin n) ℝ := fun i => Matrix.of fun a c => inner ℝ (e a) (shiftE D i (e c))
  let R : LinRep ι n := ⟨Amat, fun a => inner ℝ δ (e a), X []⟩
  have hA : ∀ (i : ι) (K : List ι), R.A i *ᵥ X K = X (K ++ [i]) := by
    intro i K
    funext a
    simp only [Matrix.mulVec, dotProduct, X, R, Amat, Matrix.of_apply]
    rw [← hshift K i]
    exact expandS (shiftE D i) ⟨yv K, hyv K⟩ a
  have hWM := wordMat_mulVec_eq R X hA
  -- coefficients
  have hval : ∀ I, R.val I = g I := by
    intro I
    have h1 : R.wordMat I *ᵥ R.γ = X I := by
      simpa [R] using hWM I []
    unfold LinRep.val
    rw [h1]
    simp only [dotProduct, R, X]
    rw [expandInner δ ⟨yv I, hyv I⟩]
    have hd : inner ℝ δ (yv I) = toList D (yv I) [] := by
      rw [inner_coord]
      calc ∑ L ∈ wordsUpTo ι D, toList D δ L * toList D (yv I) L
          = ∑ L ∈ wordsUpTo ι D, (if L = [] then toList D (yv I) L else 0) :=
            Finset.sum_congr rfl fun L hL => by
              rw [show δ = rho D deltaNil from rfl, toList_rho, if_pos hL]
              by_cases hL' : L = []
              · simp [deltaNil, hL']
              · simp [deltaNil, hL']
        _ = toList D (yv I) [] := by simp [h0]
    rw [hd]
    simp [toList_rho, yv, res, h0]
  refine ⟨R, ?_, ?_, hval⟩
  · unfold LinRep.Contractive
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨u, hu⟩ : ∃ u : LinearMap.range (rhoV g D), (u : Coord ι D) = ∑ c, x c • e c :=
        ⟨∑ c, x c • b c, by simp [e]⟩
      have hcoordE : ∀ a, inner ℝ (e a) (u : Coord ι D) = x a := fun a => by
        rw [hu]
        simp [inner_sum, inner_smul_right, hon]
      have hAx : ∀ i a, ((R.A i).mulVec x) a = inner ℝ (e a) (shiftE D i (u : Coord ι D)) := by
        intro i a
        rw [hu]
        simp only [R, Amat, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
          inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      calc ∑ i, nsq ((R.A i).mulVec x)
          = ∑ i, ∑ a, inner ℝ (e a) (shiftE D i (u : Coord ι D)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
              simp only [nsq, hAx]
        _ ≤ ∑ i, ‖shiftE D i (u : Coord ι D)‖ ^ 2 := Finset.sum_le_sum fun i _ => bessel _
        _ ≤ ‖(u : Coord ι D)‖ ^ 2 := sum_norm_shiftE_le _
        _ = ∑ a, inner ℝ (e a) (u : Coord ι D) ^ 2 := (parseval u).symm
        _ = ∑ a, x a ^ 2 := Finset.sum_congr rfl fun a _ => by rw [hcoordE a]
        _ = nsq x := rfl
    · calc nsq R.ω = ∑ a, inner ℝ (e a) δ ^ 2 :=
            Finset.sum_congr rfl fun a _ => by
              simp only [R]
              rw [real_inner_comm]
        _ ≤ ‖δ‖ ^ 2 := bessel δ
        _ = 1 := by
            rw [norm_sq_coord]
            rw [Finset.sum_congr rfl fun L hL => by rw [show δ = rho D deltaNil from rfl, toList_rho, if_pos hL]]
            simp [deltaNil, h0]
  · calc nsq R.γ = ∑ a, inner ℝ (e a) (yv []) ^ 2 := rfl
      _ = ‖yv []‖ ^ 2 := parseval ⟨yv [], hyv []⟩
      _ = ∑ L ∈ wordsUpTo ι D, toList D (yv []) L ^ 2 := norm_sq_coord _
      _ = ∑ L ∈ wordsUpTo ι D, g L ^ 2 :=
            Finset.sum_congr rfl fun L hL => by simp [yv, toList_rho, hL, res]
      _ = normSqUpTo g D := sum_wordsUpTo g D

/-- **Residual representation.** For `g` supported on words of length `≤ D` there are `r = hankelRank g`
matrices `A_i`, vectors `ω, γ ∈ ℝ^r` with `g_I = ω ⬝ A_{i_k} ⋯ A_{i_1} γ` for every word `I`,
`‖γ‖² = ∑_{|I| ≤ D} g_I²`, `‖ω‖ ≤ 1` and `∑_i ‖A_i x‖² ≤ ‖x‖²`. -/
theorem residual_rep (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) :
    ∃ R : LinRep ι (hankelRank g), R.Contractive ∧ nsq R.γ = normSqUpTo g D ∧ ∀ I, R.val I = g I := by
  have hU : Module.finrank ℝ (LinearMap.range (rhoV g D)) = hankelRank g :=
    LinearMap.finrank_range_of_inj (rhoV_injective g D hsupp)
  exact rep_of_basis g D hsupp (hankelRank g) ((stdOrthonormalBasis ℝ _).reindex (finCongr hU))

end GwExponent.Algebra

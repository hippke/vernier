-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Uniformly finitely many nonsingular solutions on the sphere

For `r` symmetric quadratic forms `uᵀ Mᵢ u` on
`ℝ^{r+1}` and values `y`, the points of the unit sphere where all `uᵀ Mᵢ u = yᵢ` *and* the system
(together with `|u|² = 1`) is nonsingular — i.e. `u, M₁ u, …, M_r u` are linearly independent —
are at most `N(r)` in number, with `N` depending only on `r`. (Bézout gives `N = 2^{r+1}`; any
bound depending only on `r` suffices for the paper's argument.)

## Proof

1. *Uniform finiteness of semialgebraic fibres* (`exists_encard_fiber_le_of_sum`). In one fibre
   coordinate, a semialgebraic set is a sign condition on finitely many polynomials; a point of a
   finite fibre must be a root of one of the specialised polynomials that do not vanish
   identically, so the fibre size is bounded by the sum of their degrees. In several fibre
   coordinates, each coordinate projection of the fibres is again a one-coordinate fibre of a
   semialgebraic set (Tarski–Seidenberg, TauCeti's `HasSemialgebraicProjections ℝ`), and a finite
   fibre lies in the product of its projections.
2. *Each fibre is finite* (`solSet_finite`). For two solutions `u, v` the identity
   `(Mᵢ(u + v)) · (u - v) = uᵀMᵢu - vᵀMᵢv` shows that the matrix with rows `u + v, Mᵢ(u + v)`
   kills `u - v`; near a nonsingular `u` this matrix is invertible, so nonsingular solutions are
   isolated. A semialgebraic set of isolated points is finite, since it has finitely many
   connected components (TauCeti).
3. The nonsingular solutions of all systems form one semialgebraic set `solTotal r` in the
   coordinates `(u, M, y)` (linear independence is `det ≠ 0`), so 1 and 2 give the bound.
-/

open MvPolynomial Filter Topology

namespace GwExponent.SphereFiber

/-- A real polynomial that is either zero or nonzero at `t` keeps the sign it has at `t` on a
neighbourhood of `t`. -/
theorem eventually_sign_eval_eq (Q : Polynomial ℝ) (t : ℝ) (h : Q = 0 ∨ Q.eval t ≠ 0) :
    ∀ᶠ s in 𝓝 t, SignType.sign (Q.eval s) = SignType.sign (Q.eval t) := by
  rcases h with rfl | h
  · simp
  have hc : ContinuousAt (fun s => Q.eval s) t := Q.continuous.continuousAt
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.eventually_lt continuousAt_const h] with s hs
    simp [sign_neg hs, sign_neg h]
  · filter_upwards [continuousAt_const.eventually_lt hc h] with s hs
    simp [sign_pos hs, sign_pos h]

/-- **Uniform finiteness in one fibre coordinate.** For a semialgebraic `S ⊆ ℝ¹⁺ⁿ`, the finite
vertical fibres `{t | (t, a) ∈ S}` have a cardinality bound independent of `a`: every point of a
finite fibre is a root of one of the (nonzero) specialised polynomials describing `S`. -/
theorem exists_encard_fiber_le {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    ∃ N : ℕ, ∀ a : Fin n → ℝ, {t : ℝ | Fin.cons t a ∈ S}.Finite →
      {t : ℝ | Fin.cons t a ∈ S}.encard ≤ N := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hS.exists_eq_setOf_sign_eval
  refine ⟨∑ i, (finSuccEquiv ℝ n (p i)).natDegree, fun a hfin => ?_⟩
  set Q : Fin m → Polynomial ℝ := fun i => Polynomial.map (eval a) (finSuccEquiv ℝ n (p i))
  have hQ (i : Fin m) (t : ℝ) : eval (Fin.cons t a) (p i) = (Q i).eval t :=
    eval_eq_eval_mv_eval' a t (p i)
  -- the candidate points: roots of the nonzero specialised polynomials
  set R : Finset ℝ := (Finset.univ.filter fun i => Q i ≠ 0).biUnion fun i => (Q i).roots.toFinset
  have hsub : {t : ℝ | Fin.cons t a ∈ {x : Fin (n + 1) → ℝ |
      Φ fun i => SignType.sign (eval x (p i))}} ⊆ R := by
    intro t ht
    by_contra hR
    have hroot : ∀ i, Q i = 0 ∨ (Q i).eval t ≠ 0 := by
      intro i
      by_cases hi : Q i = 0
      · exact Or.inl hi
      · refine Or.inr fun h0 => hR ?_
        simp only [R, Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
        exact ⟨i, hi, (Polynomial.mem_roots hi).2 h0⟩
    have hev : ∀ᶠ s in 𝓝 t, ∀ i, SignType.sign ((Q i).eval s) = SignType.sign ((Q i).eval t) :=
      eventually_all.2 fun i => eventually_sign_eval_eq (Q i) t (hroot i)
    have hmem : {t : ℝ | Fin.cons t a ∈ {x : Fin (n + 1) → ℝ |
        Φ fun i => SignType.sign (eval x (p i))}} ∈ 𝓝 t := by
      filter_upwards [hev] with s hs
      have ht' : Φ fun i => SignType.sign ((Q i).eval t) := by simpa [hQ] using ht
      simpa [hQ, hs] using ht'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    rw [Real.ball_eq_Ioo] at hball
    exact (Set.Ioo_infinite (by linarith : t - ε < t + ε)).mono hball hfin
  calc _ ≤ (R : Set ℝ).encard := Set.encard_le_encard hsub
    _ = R.card := Set.encard_coe_eq_coe_finsetCard R
    _ ≤ _ := by
      norm_cast
      calc R.card ≤ ∑ i ∈ Finset.univ.filter (fun i => Q i ≠ 0), (Q i).roots.toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i, (Q i).roots.toFinset.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ ∑ i, (finSuccEquiv ℝ n (p i)).natDegree := Finset.sum_le_sum fun i _ =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
              Polynomial.natDegree_map_le)


/-- Reindexing used for the coordinate projections below. -/
theorem sumElim_comp_reindex {ι P : Type*} {n : ℕ} (e : P ≃ Fin n) (t : ℝ) (b : Fin n → ℝ)
    (y : ι → ℝ) :
    Sum.elim (Fin.cons t b : Fin (n + 1) → ℝ) y ∘
        (Sum.elim Sum.inr (fun p => Sum.inl (e p).succ) : ι ⊕ P → Fin (n + 1) ⊕ ι) =
      Sum.elim y (b ∘ e) := by
  funext x; cases x <;> simp

/-- **Uniform finiteness of fibres.** For a semialgebraic `S ⊆ ℝ^ι × ℝ^P` (finitely many fibre
coordinates `ι` and parameters `P`), the finite fibres `{u | (u, a) ∈ S}` have a cardinality bound
independent of `a`. Each coordinate projection of the fibres is a one-dimensional fibre of a
semialgebraic set (Tarski–Seidenberg), bounded by `exists_encard_fiber_le`; a finite fibre lies
in the product of its coordinate projections. -/
theorem exists_encard_fiber_le_of_sum {ι P : Type*} [Fintype ι] [Finite P]
    {S : Set (ι ⊕ P → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ N : ℕ, ∀ a : P → ℝ, {u : ι → ℝ | Sum.elim u a ∈ S}.Finite →
      {u : ι → ℝ | Sum.elim u a ∈ S}.encard ≤ N := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hE : ∀ k : ι, ∃ N : ℕ, ∀ a : P → ℝ,
      ((fun u : ι → ℝ => u k) '' {u | Sum.elim u a ∈ S}).Finite →
        ((fun u : ι → ℝ => u k) '' {u | Sum.elim u a ∈ S}).encard ≤ N := by
    intro k
    set g : ι ⊕ P → Fin (n + 1) ⊕ ι := Sum.elim Sum.inr (fun p => Sum.inl (e p).succ)
    set s' : Set (Fin (n + 1) ⊕ ι → ℝ) :=
      {z | eval z (X (Sum.inr k) - X (Sum.inl 0) : MvPolynomial (Fin (n + 1) ⊕ ι) ℝ) = 0} ∩
        (fun z => z ∘ g) ⁻¹' S
    have hs' : TauCeti.IsSemialgebraic s' :=
      (TauCeti.isSemialgebraic_eval_eq_zero _).inter (hS.preimage_comp g)
    obtain ⟨N, hN⟩ := exists_encard_fiber_le hs'.setOf_exists_sumElim
    refine ⟨N, fun a ha => ?_⟩
    have heq : (fun u : ι → ℝ => u k) '' {u | Sum.elim u a ∈ S} =
        {t : ℝ | Fin.cons t (a ∘ e.symm) ∈ {x | ∃ y, Sum.elim x y ∈ s'}} := by
      ext t
      simp only [Set.mem_image, Set.mem_ofPred_eq, s', Set.mem_inter_iff, Set.mem_preimage,
        g, sumElim_comp_reindex, map_sub, eval_X, Sum.elim_inr, Sum.elim_inl, Fin.cons_zero,
        sub_eq_zero]
      simp only [Function.comp_def, Equiv.symm_apply_apply]
      exact ⟨fun ⟨u, hu, huk⟩ => ⟨u, huk, hu⟩, fun ⟨u, huk, hu⟩ => ⟨u, hu, huk⟩⟩
    rw [heq] at ha ⊢
    exact hN _ ha
  choose N hN using hE
  refine ⟨∏ k, N k, fun a ha => ?_⟩
  set F := {u : ι → ℝ | Sum.elim u a ∈ S}
  set T : ι → Finset ℝ := fun k => (ha.image fun u : ι → ℝ => u k).toFinset
  have hsub : F ⊆ ↑(Fintype.piFinset T) := by
    intro u hu
    rw [Fintype.coe_piFinset]
    intro k _
    simpa [T] using ⟨u, hu, rfl⟩
  have hT (k : ι) : (T k).card ≤ N k := by
    have := hN k a (ha.image _)
    rw [(ha.image fun u : ι → ℝ => u k).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  calc F.encard ≤ (↑(Fintype.piFinset T) : Set (ι → ℝ)).encard := Set.encard_le_encard hsub
    _ = (Fintype.piFinset T).card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ _ := by
      rw [Fintype.card_piFinset]
      exact_mod_cast Finset.prod_le_prod fun k _ => hT k


/-- A semialgebraic set all of whose points are isolated is finite: each point is its own
connected component, and a semialgebraic set has finitely many connected components. -/
theorem finite_of_isSemialgebraic_of_isolated {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (hiso : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ v ∈ U, v ∈ s → v = x) :
    s.Finite := by
  have hcomp : ∀ x ∈ s, connectedComponentIn s x = {x} := by
    intro x hx
    refine Set.Subset.antisymm (fun v hv => ?_) (Set.singleton_subset_iff.2
      (mem_connectedComponentIn hx))
    obtain ⟨U, hU, hUs⟩ := hiso x hx
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    have hC := (isPreconnected_connectedComponentIn (F := s) (x := x))
    have hCs : connectedComponentIn s x ⊆ s := connectedComponentIn_subset s x
    rcases isPreconnected_iff_subset_of_disjoint.1 hC V {x}ᶜ hVo isOpen_compl_singleton
        (fun w _ => by
          by_cases hw : w ∈ V
          · exact Or.inl hw
          · exact Or.inr fun hwx => hw (hwx ▸ hxV))
        (by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hw hwV
          exact hUs w (hVU hwV) (hCs hw)) with h | h
    · exact hUs v (hVU (h hv)) (hCs hv)
    · exact absurd (h (mem_connectedComponentIn hx)) (by simp)
  refine hs.finite_image_connectedComponentIn.of_finite_image fun x hx y hy hxy => ?_
  have := hcomp x hx ▸ hcomp y hy ▸ hxy
  simpa using this


open Matrix

variable {r : ℕ}

/-- The matrix with rows `w, M₁ w, …, M_r w`. -/
def rowMat (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (w : Fin (r + 1) → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of (Fin.cons w fun i => M i *ᵥ w)

/-- The nonsingular solutions in plain coordinates. -/
def solSet (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (y : Fin r → ℝ) :
    Set (Fin (r + 1) → ℝ) :=
  {v | v ⬝ᵥ v = 1 ∧ (∀ i, v ⬝ᵥ (M i *ᵥ v) = y i) ∧ (rowMat M v).det ≠ 0}

/-- For symmetric `A`, `(A (u + v)) · (u - v) = uᵀ A u - vᵀ A v`. -/
theorem mulVec_add_dotProduct_sub {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hA : A.IsSymm)
    (u v : Fin (r + 1) → ℝ) :
    (A *ᵥ (u + v)) ⬝ᵥ (u - v) = u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v) := by
  have hsym : (A *ᵥ v) ⬝ᵥ u = (A *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_sub, dotProduct_sub, hsym, dotProduct_comm (A *ᵥ u) u,
    dotProduct_comm (A *ᵥ v) v]
  ring

/-- **Two-point identity.** If `u, v` both solve the system and the `Mᵢ` are symmetric, then
`rowMat M (u + v)` kills `u - v`. -/
theorem rowMat_add_mulVec_sub {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hM : ∀ i, (M i).IsSymm) {y : Fin r → ℝ} {u v : Fin (r + 1) → ℝ}
    (hu : u ⬝ᵥ u = 1 ∧ ∀ i, u ⬝ᵥ (M i *ᵥ u) = y i)
    (hv : v ⬝ᵥ v = 1 ∧ ∀ i, v ⬝ᵥ (M i *ᵥ v) = y i) :
    rowMat M (u + v) *ᵥ (u - v) = 0 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change (u + v) ⬝ᵥ (u - v) = 0
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u, hu.1, hv.1]
    ring
  · change (M i *ᵥ (u + v)) ⬝ᵥ (u - v) = 0
    rw [mulVec_add_dotProduct_sub (hM i), hu.2 i, hv.2 i, sub_self]

/-- `rowMat` is homogeneous of degree one. -/
theorem rowMat_smul (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (c : ℝ)
    (w : Fin (r + 1) → ℝ) : rowMat M (c • w) = c • rowMat M w := by
  ext j k
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [rowMat, mulVec_smul]

/-- `rowMat` depends continuously on the vector. -/
theorem continuous_det_rowMat (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    Continuous fun w => (rowMat M w).det := by
  refine Continuous.matrix_det (continuous_pi fun j => continuous_pi fun k => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [rowMat] using continuous_apply k
  · simp only [rowMat, of_apply, Fin.cons_succ, mulVec, dotProduct]
    fun_prop

/-- **Nonsingular solutions are isolated.** -/
theorem solSet_isolated {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hM : ∀ i, (M i).IsSymm) (y : Fin r → ℝ) :
    ∀ u ∈ solSet M y, ∃ U ∈ 𝓝 u, ∀ v ∈ U, v ∈ solSet M y → v = u := by
  intro u hu
  have h2 : (rowMat M (u + u)).det ≠ 0 := by
    rw [← two_smul ℝ u, rowMat_smul, det_smul]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hu.2.2
  have hopen : IsOpen {v | (rowMat M (u + v)).det ≠ 0} :=
    isOpen_ne_fun ((continuous_det_rowMat M).comp (continuous_const.add continuous_id))
      continuous_const
  refine ⟨_, hopen.mem_nhds h2, fun v hv hvs => ?_⟩
  have h0 := rowMat_add_mulVec_sub hM ⟨hu.1, hu.2.1⟩ ⟨hvs.1, hvs.2.1⟩
  exact (sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hv h0)).symm


/-- The parameter coordinates: the entries of `M₁, …, M_r` and the values `y`. -/
abbrev Par (r : ℕ) := (Fin r × Fin (r + 1) × Fin (r + 1)) ⊕ Fin r

/-- The parameter point of `(M, y)`. -/
def param (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (y : Fin r → ℝ) : Par r → ℝ :=
  Sum.elim (fun t => M t.1 t.2.1 t.2.2) y

/-- The polynomial matrix with rows `w, M₁ w, …, M_r w` in the coordinates `(w, M, y)`. -/
noncomputable def polyMat (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1) ⊕ Par r) ℝ) :=
  Matrix.of (Fin.cons (fun k => X (Sum.inl k)) fun i k =>
    ∑ l, X (Sum.inr (Sum.inl (i, k, l))) * X (Sum.inl l))

/-- The nonsingular solutions of all systems at once, as a subset of `ℝ^{r+1} × ℝ^{Par r}`. -/
def solTotal (r : ℕ) : Set (Fin (r + 1) ⊕ Par r → ℝ) :=
  {z | eval z (∑ k, X (Sum.inl k) * X (Sum.inl k) - 1) = 0} ∩
    (⋂ i : Fin r, {z | eval z (∑ j, X (Sum.inl j) *
      ∑ k, X (Sum.inr (Sum.inl (i, j, k))) * X (Sum.inl k) - X (Sum.inr (Sum.inr i))) = 0}) ∩
    {z | eval z (polyMat r).det = 0}ᶜ

/-- The set of all nonsingular solutions is semialgebraic. -/
theorem isSemialgebraic_solTotal (r : ℕ) : TauCeti.IsSemialgebraic (solTotal r) :=
  ((TauCeti.isSemialgebraic_eval_eq_zero _).inter
    (TauCeti.IsSemialgebraic.iInter fun _ => TauCeti.isSemialgebraic_eval_eq_zero _)).inter
    (TauCeti.isSemialgebraic_eval_eq_zero _).compl

/-- The fibre of `solTotal` over `(M, y)` is `solSet M y`. -/
theorem fiber_solTotal (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (y : Fin r → ℝ) :
    {v | Sum.elim v (param M y) ∈ solTotal r} = solSet M y := by
  have hmat (v : Fin (r + 1) → ℝ) :
      (eval (Sum.elim v (param M y))).mapMatrix (polyMat r) = rowMat M v := by
    ext j k
    refine Fin.cases ?_ (fun i => ?_) j <;>
      simp [polyMat, rowMat, param, mulVec, dotProduct]
  ext v
  simp only [solTotal, solSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, RingHom.map_det, hmat]
  simp [param, dotProduct, mulVec, sub_eq_zero, and_assoc]

/-- Each system has only finitely many nonsingular solutions. -/
theorem solSet_finite {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hM : ∀ i, (M i).IsSymm) (y : Fin r → ℝ) : (solSet M y).Finite := by
  refine finite_of_isSemialgebraic_of_isolated ?_ (solSet_isolated hM y)
  have h := (isSemialgebraic_solTotal r).preimage_eval
    (Sum.elim X fun p => C (param M y p) : Fin (r + 1) ⊕ Par r → MvPolynomial (Fin (r + 1)) ℝ)
  have hf : (fun (v : Fin (r + 1) → ℝ) i =>
      eval v ((Sum.elim X fun p => C (param M y p) :
        Fin (r + 1) ⊕ Par r → MvPolynomial (Fin (r + 1)) ℝ) i)) =
      fun v => Sum.elim v (param M y) := by
    funext v i; cases i <;> simp
  rw [hf] at h
  rwa [← fiber_solTotal]

end GwExponent.SphereFiber

namespace GwExponent

open GwExponent.SphereFiber Matrix

theorem sphere_fiber_card (r : ℕ) : ∃ N : ℕ, ∀ (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
    (∀ i, (M i).IsSymm) → ∀ y : Fin r → ℝ,
      {u : Sp (r + 1) | ‖u‖ = 1 ∧ (∀ i, qf (M i) u = y i) ∧
        LinearIndependent ℝ (Matrix.vecCons u (fun i => mulVecE (M i) u))}.encard ≤ N := by
  obtain ⟨N, hN⟩ := exists_encard_fiber_le_of_sum (isSemialgebraic_solTotal r)
  refine ⟨N, fun M hM y => ?_⟩
  refine le_trans (Set.encard_le_encard_of_injOn (f := fun u : Sp (r + 1) => (WithLp.ofLp u))
    (t := solSet M y) ?_ (WithLp.ofLp_injective 2).injOn) ?_
  · rintro u ⟨hnorm, hq, hli⟩
    refine ⟨?_, fun i => ?_, ?_⟩
    · have h := EuclideanSpace.norm_eq u
      rw [hnorm, eq_comm, Real.sqrt_eq_one] at h
      simpa [dotProduct, ← sq, Real.norm_eq_abs, sq_abs] using h
    · rw [← hq i, qf]
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    · have hfam : (Matrix.vecCons u fun i => mulVecE (M i) u) =
          (WithLp.linearEquiv 2 ℝ (Fin (r + 1) → ℝ)).symm.toLinearMap ∘
            (rowMat M (WithLp.ofLp u)).row := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      rw [hfam, LinearMap.linearIndependent_iff _ (LinearEquiv.ker _),
        linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hli
      exact hli
  · have h := hN (param M y) (by rw [fiber_solTotal]; exact solSet_finite hM y)
    rwa [fiber_solTotal] at h

end GwExponent

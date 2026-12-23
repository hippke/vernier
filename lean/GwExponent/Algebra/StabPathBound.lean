-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabCtxPath
import GwExponent.Algebra.StabPathRows
import GwExponent.Algebra.SpinePolHom
import GwExponent.Algebra.NuSymProd
import GwExponent.Algebra.NuSymT

/-!
# The chain contributions of one path are bounded by its gate-times-context term (package `StabPathBound`, STABLE Thm 3.1 (iii)-(iv))

Statement: under `TFC`, for a full down-path `ρ` with all visited gates of formal degree `> k0` and end gate `v`,
`∑_{c ∈ Ch_d(j)} ‖pcOut C ρ c‖ ≤ √(j!) · ‖P_j(v Q_v)‖`.

Proof (as formalised; helpers live in the namespace `SPB`).
1. Row restriction `polMap_map_emb`: `polMap n p (V.map f) w = polMap k p V (w ∘ f)` (via `MvPolynomial.killCompl`), vanishing of
   `polMap` on row sets of the wrong size for homogeneous `p`, symmetry of `P_k`.
2. Lemma A `polMap_mul_sym`: `P_{a+b}(p q) = binom(a+b, a) · Sym(P_a(p) ⊗ P_b(q))` for homogeneous `p` of degree `a`
   (product rule, the permutation action on `a`-subsets is transitive with constant fibres).
3. Nested placement sums `psum` over the sibling row sets; `placement_bound`: by induction on the sibling list,
   `∑_{placements} ‖term‖ ≤ √(mult) · ‖P_n(p0 ∏ p_t)‖` (each first-block choice contributes `‖P_D(p)‖ · (inner sum)`,
   `nu_sym_prod` for the pair `(P_D(p), P_{n'}(rest))`, and `mult = ∏ binomials ≤ n!`).
4. `pc_expand`: by induction along `ρ` (mirroring `pc`), `pc` is the placement sum of the terms whose chain `chn` is the given one;
   `chn` is a function of the placement, so the chains are disjoint (`sum_ite_some_le`), and `sibsL_hom` (TFC) gives homogeneity.
5. Assembly: triangle inequality (`tNorm_psum_le`), `stab_ctx_path` (`Q_v = ∏ siblings`), `endP = gpoly v`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SPB


/-- Coefficients of `killCompl`: the coefficient at `s` is the coefficient at `mapDomain f s`. -/
theorem coeff_killCompl {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) (q : MvPolynomial τ ℝ)
    (s : σ →₀ ℕ) : (MvPolynomial.killCompl hf q).coeff s = q.coeff (Finsupp.mapDomain f s) := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    classical
    by_cases h : ↑u.support ⊆ Set.range f
    · rw [MvPolynomial.killCompl_monomial_eq_monomial_comapDomain_of_subset hf a h,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.comapDomain f u hf.injOn = s ↔ u = Finsupp.mapDomain f s := by
        constructor
        · rintro rfl
          exact (Finsupp.mapDomain_comapDomain f hf u h).symm
        · rintro rfl
          exact Finsupp.comapDomain_mapDomain f hf s
      simp only [hiff]
    · rw [MvPolynomial.killCompl_monomial_eq_zero_of_not_subset hf a h, MvPolynomial.coeff_monomial]
      have : u ≠ Finsupp.mapDomain f s := by
        rintro rfl
        apply h
        intro x hx
        have := Finsupp.mapDomain_support (f := f) (s := s) hx
        simp only [Finset.mem_image] at this
        obtain ⟨y, _, rfl⟩ := this
        exact ⟨y, rfl⟩
      simp [this]
  | add p q hp hq => simp [hp, hq]


/-- `killCompl` of the substituted polynomial: restricting `polSub n` to the rows in the range of `f`. -/
theorem killCompl_aeval_polSub {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective (Prod.map (id : ι → ι) f)) (p : MvPolynomial ι ℝ) :
    MvPolynomial.killCompl hg (MvPolynomial.aeval (polSub n) p) = MvPolynomial.aeval (polSub k) p := by
  have key : (MvPolynomial.killCompl hg).comp (MvPolynomial.aeval (polSub n)) = MvPolynomial.aeval (polSub k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, polSub, map_sum]
    classical
    refine (Fintype.sum_of_injective f hf _ _ ?_ ?_).symm
    · intro r hr
      have : (i, r) ∉ Set.range (Prod.map (id : ι → ι) f) := by
        rintro ⟨⟨i', k'⟩, h⟩
        simp only [Prod.map_apply, Prod.mk.injEq, id] at h
        exact hr ⟨k', h.2⟩
      rw [MvPolynomial.killCompl, MvPolynomial.aeval_X]
      exact dif_neg this
    · intro k'
      have : (i, f k') ∈ Set.range (Prod.map (id : ι → ι) f) := ⟨(i, k'), rfl⟩
      rw [MvPolynomial.killCompl, MvPolynomial.aeval_X]
      rw [dif_pos this]
      congr 1
      exact ((Equiv.ofInjective _ hg).symm_apply_apply (i, k')).symm
  exact congrArg (fun φ => φ p) key

/-- Restriction of the polarised component to a sub-row-set: the rows of `V.map f` read the word `w ∘ f`. -/
theorem polMap_map_emb {k n : ℕ} (p : MvPolynomial ι ℝ) (f : Fin k → Fin n) (hf : Function.Injective f)
    (V : Finset (Fin k)) (w : Fin n → ι) :
    polMap n p (V.map ⟨f, hf⟩) w = polMap k p V (w ∘ f) := by
  classical
  unfold polMap
  have hg : Function.Injective (Prod.map (id : ι → ι) f) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.map_apply, Prod.mk.injEq, id] at h
    exact Prod.ext h.1 (hf h.2)
  have hS : sqMono ((V.map ⟨f, hf⟩).image (fun r => (w r, r))) =
      Finsupp.mapDomain (Prod.map (id : ι → ι) f) (sqMono (V.image (fun k' => ((w ∘ f) k', k')))) := by
    unfold sqMono
    rw [← Finsupp.mapDomain.addMonoidHom_apply (Prod.map (id : ι → ι) f), map_sum]
    have hinj1 : Function.Injective (fun k' : Fin k => ((w ∘ f) k', k')) := fun a b h => (Prod.ext_iff.mp h).2
    have hinj3 : Function.Injective (fun k' : Fin k => (w (f k'), f k')) :=
      fun a b h => hf (Prod.ext_iff.mp h).2
    rw [Finset.sum_image (fun a _ b _ h => hinj1 h)]
    rw [Finset.map_eq_image, Finset.image_image]
    have hcomp : ((fun r => (w r, r)) ∘ ⇑(⟨f, hf⟩ : Fin k ↪ Fin n)) = fun k' => (w (f k'), f k') := rfl
    rw [hcomp, Finset.sum_image (fun a _ b _ h => hinj3 h)]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp [Finsupp.mapDomain_single]
  rw [hS, ← coeff_killCompl hg, killCompl_aeval_polSub hf hg]


/-- The substitution variable `polSub n i` is homogeneous of degree `1`. -/
theorem polSub_isHomogeneous' (n : ℕ) (i : ι) : (polSub n i).IsHomogeneous 1 := by
  unfold polSub
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun k _ => MvPolynomial.isHomogeneous_X (R := ℝ) _)

/-- A homogeneous polynomial of degree `D` has vanishing polarised components on row sets of another size. -/
theorem polMap_eq_zero_of_card {n D : ℕ} {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous D) (V : Finset (Fin n))
    (hV : V.card ≠ D) (w : Fin n → ι) : polMap n p V w = 0 := by
  unfold polMap
  have h := hp.aeval (polSub n) (fun i => polSub_isHomogeneous' n i)
  rw [one_mul] at h
  apply h.coeff_eq_zero
  have hinj : Function.Injective (fun k : Fin n => (w k, k)) := fun a b h => (Prod.ext_iff.mp h).2
  have : (sqMono (V.image (fun k : Fin n => (w k, k)))).degree = V.card := by
    unfold sqMono
    rw [map_sum]
    simp [Finsupp.degree_single, Finset.card_image_of_injective _ hinj]
  rw [this]
  exact hV

/-- Polarised components at the full row set are symmetric. -/
theorem polMap_univ_perm {k : ℕ} (p : MvPolynomial ι ℝ) (σ : Equiv.Perm (Fin k)) (x : Fin k → ι) :
    polMap k p univ (x ∘ σ) = polMap k p univ x := by
  have := polMap_map_emb p σ σ.injective (univ : Finset (Fin k)) x
  have h2 : (univ : Finset (Fin k)).map ⟨σ, σ.injective⟩ = univ := by
    ext y; simp
  rw [h2] at this
  exact this.symm


/-- Two row sets of the same size are related by a permutation. -/
theorem exists_perm_image_eq {n : ℕ} (A B : Finset (Fin n)) (h : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin n), A.image τ = B := by
  have hA : A ∈ Set.powersetCard (Fin n) A.card := rfl
  have hB : B ∈ Set.powersetCard (Fin n) A.card := h.symm
  have := @Set.powersetCard.isPretransitive (Fin n) A.card _
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) (⟨A, hA⟩ : Set.powersetCard (Fin n) A.card) ⟨B, hB⟩
  refine ⟨g, ?_⟩
  have := congrArg Subtype.val hg
  rw [Set.powersetCard.coe_smul] at this
  simpa [Finset.smul_finset_def] using this

/-- Image of a row set under a product of permutations. -/
theorem image_mul_perm {n : ℕ} (R : Finset (Fin n)) (τ π : Equiv.Perm (Fin n)) :
    R.image (τ * π) = (R.image π).image τ := by
  rw [Finset.image_image]
  rfl

/-- Summing over all permutations a function of the image of a fixed row set: every row set of the same size is hit
equally often. -/
theorem sum_perm_image {n : ℕ} (R0 : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), g (R0.image π) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => R0.image π = R0)).card : ℝ) *
        ∑ B ∈ Finset.powersetCard R0.card Finset.univ, g B := by
  classical
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      R0.image π ∈ Finset.powersetCard R0.card (Finset.univ : Finset (Fin n)) := by
    intro π _
    simp [Finset.card_image_of_injective _ π.injective]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBc : B.card = R0.card := (Finset.mem_powersetCard.1 hB).2
  obtain ⟨τ, hτ⟩ := exists_perm_image_eq R0 B hBc.symm
  have hcard : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => R0.image π = B)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => R0.image π = R0)).card := by
    symm
    refine Finset.card_nbij' (fun π => τ * π) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      rw [image_mul_perm, hπ, hτ]
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
      rw [image_mul_perm, hσ, ← hτ, Finset.image_image]
      simp
    · intro π _
      simp
    · intro σ _
      simp
  rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.1 hπ).2] : ∀ π ∈ Finset.univ.filter
      (fun π : Equiv.Perm (Fin n) => R0.image π = B), g (R0.image π) = g B), Finset.sum_const, hcard, nsmul_eq_mul]


/-- The row set of the first block of `Fin (a + b)`. -/
def firstRows (a b : ℕ) : Finset (Fin (a + b)) := Finset.univ.image (Fin.castAdd b)

theorem card_firstRows (a b : ℕ) : (firstRows a b).card = a := by
  unfold firstRows
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective a b)]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem map_castAdd_eq (a b : ℕ) (π : Equiv.Perm (Fin (a + b))) :
    (Finset.univ : Finset (Fin a)).map ⟨fun i => π (Fin.castAdd b i), π.injective.comp (Fin.castAdd_injective a b)⟩
      = (firstRows a b).image π := by
  ext x
  simp [firstRows]

omit [Fintype ι] [DecidableEq ι] in
theorem map_natAdd_eq (a b : ℕ) (π : Equiv.Perm (Fin (a + b))) :
    (Finset.univ : Finset (Fin b)).map ⟨fun i => π (Fin.natAdd a i), π.injective.comp (Fin.natAdd_injective b a)⟩
      = Finset.univ \ (firstRows a b).image π := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_sdiff, firstRows,
    Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    rintro ⟨y, ⟨i', rfl⟩, hy⟩
    have := π.injective hy
    have h2 := congrArg Fin.val this
    simp at h2
    omega
  · intro hx
    obtain ⟨y, rfl⟩ := π.surjective x
    induction y using Fin.addCases with
    | left i => exact absurd ⟨Fin.castAdd b i, ⟨i, rfl⟩, rfl⟩ hx
    | right i => exact ⟨i, rfl⟩

/-- Lemma A (two blocks): the polarised component of a product with a homogeneous factor is the binomial multiple of the
symmetrised tensor product. -/
theorem polMap_mul_sym {a b : ℕ} {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous a) (q : MvPolynomial ι ℝ)
    (w : Fin (a + b) → ι) :
    polMap (a + b) (p * q) univ w = (((a + b).choose a : ℕ) : ℝ) *
      symT (fun z : Fin (a + b) → ι => polMap a p univ (fun i => z (Fin.castAdd b i)) *
        polMap b q univ (fun i => z (Fin.natAdd a i))) w := by
  classical
  set G : Finset (Fin (a + b)) → ℝ := fun B => polMap (a + b) p B w * polMap (a + b) q (univ \ B) w with hG
  -- the product rule, restricted to row sets of size `a`
  have hF : polMap (a + b) (p * q) univ w = ∑ B ∈ Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))), G B := by
    rw [polMap_mul]
    unfold rconv
    symm
    refine Finset.sum_subset (fun B hB => ?_) (fun B hB hB' => ?_)
    · simp only [Finset.mem_powerset, Finset.subset_univ]
    · have hc : B.card ≠ a := fun h => hB' (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h⟩)
      show polMap (a + b) p B w * polMap (a + b) q (univ \ B) w = 0
      rw [polMap_eq_zero_of_card hp B hc, zero_mul]
  have hsym : ∀ π : Equiv.Perm (Fin (a + b)),
      (fun z : Fin (a + b) → ι => polMap a p univ (fun i => z (Fin.castAdd b i)) *
        polMap b q univ (fun i => z (Fin.natAdd a i))) (w ∘ π) = G ((firstRows a b).image π) := by
    intro π
    have h1 := polMap_map_emb p (fun i => π (Fin.castAdd b i))
      (π.injective.comp (Fin.castAdd_injective a b)) univ w
    have h2 := polMap_map_emb q (fun i => π (Fin.natAdd a i))
      (π.injective.comp (Fin.natAdd_injective b a)) univ w
    rw [map_castAdd_eq] at h1
    rw [map_natAdd_eq] at h2
    show _ = polMap (a + b) p ((firstRows a b).image π) w * polMap (a + b) q (univ \ (firstRows a b).image π) w
    rw [h1, h2]
    rfl
  have hN := sum_perm_image (firstRows a b) (fun _ => (1 : ℝ))
  simp only [card_firstRows, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.card_powersetCard, nsmul_eq_mul, mul_one] at hN
  have hmain := sum_perm_image (firstRows a b) G
  rw [card_firstRows] at hmain
  have hfac : (((a + b).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (a + b))
  have hch : ((((a + b).choose a : ℕ)) : ℝ) ≠ 0 := by
    have : (a + b).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
    exact Nat.cast_ne_zero.2 this
  unfold symT
  simp only [hsym]
  rw [hmain, hF]
  have hN0 : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (a + b)) =>
      (firstRows a b).image π = firstRows a b)).card : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN
    exact hfac hN
  rw [hN]
  field_simp

/-! ### Nested placement sums -/

/-- Nested placement sums: choose the row sets of the blocks of sizes `Ds` one after another inside `U`. -/
noncomputable def psum {n : ℕ} : List ℕ → Finset (Fin n) → (List (Finset (Fin n)) → ℝ) → ℝ
  | [], _, G => G []
  | D :: Ds, U, G => ∑ B ∈ U.powersetCard D, psum Ds (U \ B) (fun b => G (B :: b))

/-- The number of placements. -/
def mult : List ℕ → ℕ → ℕ
  | [], _ => 1
  | D :: Ds, m => m.choose D * mult Ds (m - D)

theorem psum_mono {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) {G H : List (Finset (Fin n)) → ℝ}
    (h : ∀ b, G b ≤ H b) : psum Ds U G ≤ psum Ds U H := by
  induction Ds generalizing U G H with
  | nil => exact h []
  | cons D Ds ih =>
    exact Finset.sum_le_sum fun B _ => ih _ fun b => h _

theorem psum_nonneg {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) {G : List (Finset (Fin n)) → ℝ}
    (h : ∀ b, 0 ≤ G b) : 0 ≤ psum Ds U G := by
  induction Ds generalizing U G with
  | nil => exact h []
  | cons D Ds ih => exact Finset.sum_nonneg fun B _ => ih _ fun b => h _

theorem psum_finsum {n : ℕ} {α : Type*} (Ds : List ℕ) (U : Finset (Fin n)) (s : Finset α)
    (G : α → List (Finset (Fin n)) → ℝ) :
    psum Ds U (fun b => ∑ c ∈ s, G c b) = ∑ c ∈ s, psum Ds U (G c) := by
  induction Ds generalizing U G with
  | nil => rfl
  | cons D Ds ih =>
    simp only [psum, ih]
    exact Finset.sum_comm

theorem psum_add {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) (G H : List (Finset (Fin n)) → ℝ) :
    psum Ds U (fun b => G b + H b) = psum Ds U G + psum Ds U H := by
  induction Ds generalizing U G H with
  | nil => rfl
  | cons D Ds ih =>
    simp only [psum, ih, Finset.sum_add_distrib]

theorem psum_mul_left {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) (c : ℝ) (G : List (Finset (Fin n)) → ℝ) :
    psum Ds U (fun b => c * G b) = c * psum Ds U G := by
  induction Ds generalizing U G with
  | nil => rfl
  | cons D Ds ih =>
    simp only [psum, ih, Finset.mul_sum]

theorem psum_const {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) (c : ℝ) :
    psum Ds U (fun _ => c) = (mult Ds U.card : ℝ) * c := by
  induction Ds generalizing U with
  | nil => simp [psum, mult]
  | cons D Ds ih =>
    simp only [psum, ih, mult]
    have : ∀ B ∈ U.powersetCard D, ((mult Ds (U \ B).card : ℕ) : ℝ) * c = (mult Ds (U.card - D) : ℝ) * c := by
      intro B hB
      obtain ⟨hBU, hBc⟩ := Finset.mem_powersetCard.1 hB
      rw [Finset.card_sdiff_of_subset hBU, hBc]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    push_cast
    ring

/-- Transport of placement sums along a row embedding. -/
theorem psum_map {n n' : ℕ} (φ : Fin n' ↪ Fin n) (Ds : List ℕ) (U : Finset (Fin n'))
    (G : List (Finset (Fin n)) → ℝ) :
    psum Ds (U.map φ) G = psum Ds U (fun b => G (b.map (Finset.map φ))) := by
  induction Ds generalizing U G with
  | nil => rfl
  | cons D Ds ih =>
    simp only [psum]
    rw [Finset.powersetCard_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hB : ((Finset.mapEmbedding φ).toEmbedding B : Finset (Fin n)) = B.map φ := rfl
    rw [hB, ← Finset.map_sdiff, ih]
    rfl

/-- `polMap_map_emb` for a bundled embedding. -/
theorem polMap_map {k n : ℕ} (p : MvPolynomial ι ℝ) (φ : Fin k ↪ Fin n) (V : Finset (Fin k)) (w : Fin n → ι) :
    polMap n p (V.map φ) w = polMap k p V (w ∘ φ) :=
  polMap_map_emb p φ φ.injective V w

/-- The product of components of a placement: the block `t` (polynomial `p_t`) on the row set `B_t`, the remaining
rows `U \ ∪ B_t` carrying `p0`. -/
noncomputable def ptm {n : ℕ} (p0 : MvPolynomial ι ℝ) :
    List (ℕ × MvPolynomial ι ℝ) → Finset (Fin n) → List (Finset (Fin n)) → (Fin n → ι) → ℝ
  | [], U, [], w => polMap n p0 U w
  | (_, p) :: ps, U, B :: bs, w => polMap n p B w * ptm p0 ps (U \ B) bs w
  | _, _, _, _ => 0

theorem ptm_map {n n' : ℕ} (φ : Fin n' ↪ Fin n) (p0 : MvPolynomial ι ℝ) (ps : List (ℕ × MvPolynomial ι ℝ))
    (U : Finset (Fin n')) (b : List (Finset (Fin n'))) (w : Fin n → ι) :
    ptm p0 ps (U.map φ) (b.map (Finset.map φ)) w = ptm p0 ps U b (w ∘ φ) := by
  induction ps generalizing U b with
  | nil =>
    cases b with
    | nil => exact polMap_map p0 φ U w
    | cons B bs => rfl
  | cons x ps ih =>
    cases b with
    | nil => rfl
    | cons B bs =>
      simp only [List.map_cons, ptm]
      rw [← Finset.map_sdiff, ih, polMap_map x.2 φ B w]

/-! ### Norms of products of blocks -/

theorem tNormSq_comp_perm {j : ℕ} (f : (Fin j → ι) → ℝ) (σ : Equiv.Perm (Fin j)) :
    tNormSq (fun w => f (w ∘ σ)) = tNormSq f := by
  unfold tNormSq
  have hb : Function.Bijective (fun w : Fin j → ι => w ∘ σ) :=
    ⟨fun a b h => funext fun k => by simpa using congrFun h (σ.symm k),
      fun b => ⟨b ∘ σ.symm, funext fun k => by simp⟩⟩
  exact Fintype.sum_bijective (fun w => w ∘ σ) hb _ _ (fun _ => rfl)

/-- Squared norm of the product tensor factorises. -/
theorem tNormSq_prod' {k l : ℕ} (u : (Fin k → ι) → ℝ) (w : (Fin l → ι) → ℝ) :
    tNormSq (fun z : Fin (k + l) → ι => u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)))
      = tNormSq u * tNormSq w := by
  rw [tNormSq_append]
  have hT : ∀ (a : Fin k → ι) (v : Fin l → ι),
      u (fun i => (Fin.append a v) (Fin.castAdd l i)) * w (fun i => (Fin.append a v) (Fin.natAdd k i))
        = u a * w v := by
    intro a v
    simp only [Fin.append_left, Fin.append_right]
  simp only [hT, mul_pow, tNormSq, Finset.sum_mul_sum]

theorem tNormSq_nonneg' {j : ℕ} (u : (Fin j → ι) → ℝ) : 0 ≤ tNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Norm of a permuted product of two blocks. -/
theorem tNorm_block_prod {a b : ℕ} (σ : Equiv.Perm (Fin (a + b))) (u : (Fin a → ι) → ℝ) (g : (Fin b → ι) → ℝ) :
    tNorm (fun w : Fin (a + b) → ι => u (fun i => w (σ (Fin.castAdd b i))) * g (fun i => w (σ (Fin.natAdd a i))))
      = tNorm u * tNorm g := by
  have h := tNormSq_comp_perm (fun z : Fin (a + b) → ι =>
    u (fun i => z (Fin.castAdd b i)) * g (fun i => z (Fin.natAdd a i))) σ
  have h2 := tNormSq_prod' u g
  have h3 : tNormSq (fun w : Fin (a + b) → ι => u (fun i => w (σ (Fin.castAdd b i))) *
      g (fun i => w (σ (Fin.natAdd a i)))) = tNormSq u * tNormSq g := h.trans h2
  unfold tNorm
  rw [h3, Real.sqrt_mul (tNormSq_nonneg' u)]

/-- One block of a placement: the contribution of the placements of `ps'` below a first block `B` is independent of `B`. -/
theorem block_inner {D n' : ℕ} (p p0 : MvPolynomial ι ℝ) (ps' : List (ℕ × MvPolynomial ι ℝ))
    (B : Finset (Fin (D + n'))) (hB : B.card = D) :
    psum (ps'.map Prod.fst) ((univ : Finset (Fin (D + n'))) \ B)
        (fun b => tNorm (fun w => polMap (D + n') p B w * ptm p0 ps' (univ \ B) b w)) =
      tNorm (polMap D p univ) *
        psum (ps'.map Prod.fst) (univ : Finset (Fin n')) (fun b => tNorm (ptm p0 ps' univ b)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq (firstRows D n') B (by rw [card_firstRows, hB])
  let ψ : Fin D ↪ Fin (D + n') := ⟨fun i => σ (Fin.castAdd n' i), σ.injective.comp (Fin.castAdd_injective D n')⟩
  let φ : Fin n' ↪ Fin (D + n') := ⟨fun i => σ (Fin.natAdd D i), σ.injective.comp (Fin.natAdd_injective n' D)⟩
  have hψ : (univ : Finset (Fin D)).map ψ = B := by
    rw [← hσ]; exact map_castAdd_eq D n' σ
  have hφ : (univ : Finset (Fin n')).map φ = univ \ B := by
    rw [← hσ]; exact map_natAdd_eq D n' σ
  rw [← hφ, psum_map, ← psum_mul_left]
  refine congrArg (psum _ _) (funext fun b => ?_)
  show tNorm (fun w => polMap (D + n') p B w * ptm p0 ps' ((univ : Finset (Fin n')).map φ)
      (b.map (Finset.map φ)) w) = _
  have : (fun w : Fin (D + n') → ι => polMap (D + n') p B w * ptm p0 ps' ((univ : Finset (Fin n')).map φ)
      (b.map (Finset.map φ)) w) =
      fun w => polMap D p univ (fun i => w (σ (Fin.castAdd n' i))) *
        ptm p0 ps' univ b (fun i => w (σ (Fin.natAdd D i))) := by
    funext w
    rw [ptm_map, ← hψ, polMap_map]
    rfl
  rw [this, tNorm_block_prod]

/-- The sum of the norms of all placement terms is at most `√(mult) ‖P_n(p0 ∏ p_t)‖`. -/
theorem placement_bound (p0 : MvPolynomial ι ℝ) (ps : List (ℕ × MvPolynomial ι ℝ))
    (hh : ∀ x ∈ ps, x.2.IsHomogeneous x.1) (n : ℕ) :
    psum (ps.map Prod.fst) (univ : Finset (Fin n)) (fun b => tNorm (ptm p0 ps univ b)) ≤
      Real.sqrt (mult (ps.map Prod.fst) n) * tNorm (polMap n (p0 * (ps.map Prod.snd).prod) univ) := by
  induction ps generalizing n with
  | nil =>
    simp [psum, mult, ptm]
  | cons x ps ih =>
    obtain ⟨D, p⟩ := x
    have hp : p.IsHomogeneous D := hh (D, p) (List.mem_cons_self ..)
    have hh' : ∀ y ∈ ps, y.2.IsHomogeneous y.1 := fun y hy => hh y (List.mem_cons_of_mem _ hy)
    by_cases hD : D ≤ n
    swap
    · have : (Finset.univ : Finset (Fin n)).powersetCard D = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simpa using hD
      simp only [List.map_cons, psum, this, Finset.sum_empty]
      exact mul_nonneg (Real.sqrt_nonneg _) (nu_tNorm_nonneg _)
    obtain ⟨n', rfl⟩ : ∃ n', n = D + n' := ⟨n - D, by omega⟩
    simp only [List.map_cons, psum, mult, List.prod_cons, Nat.add_sub_cancel_left]
    -- abbreviations
    set q : MvPolynomial ι ℝ := p0 * (ps.map Prod.snd).prod with hq
    have hF : p0 * (p * (ps.map Prod.snd).prod) = p * q := by rw [hq]; ring
    rw [hF]
    set u := polMap D p univ with hu
    set v := polMap n' q univ with hv
    have hsum : ∑ B ∈ (Finset.univ : Finset (Fin (D + n'))).powersetCard D,
        psum (ps.map Prod.fst) (univ \ B)
          (fun b => tNorm (ptm p0 ((D, p) :: ps) univ (B :: b))) =
        ((D + n').choose D : ℝ) * (tNorm u *
          psum (ps.map Prod.fst) (univ : Finset (Fin n')) (fun b => tNorm (ptm p0 ps univ b))) := by
      have e : ∀ (B : Finset (Fin (D + n'))) (b : List (Finset (Fin (D + n')))),
          tNorm (ptm p0 ((D, p) :: ps) univ (B :: b)) =
            tNorm (fun w => polMap (D + n') p B w * ptm p0 ps (univ \ B) b w) := fun B b => rfl
      simp only [e]
      rw [Finset.sum_congr rfl (fun B hB => block_inner p p0 ps B (Finset.mem_powersetCard.1 hB).2),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hIH := ih hh' n'
    have hbin : (0 : ℝ) < ((D + n').choose D : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    set Sy := symT (fun z : Fin (D + n') → ι =>
      u (fun i => z (Fin.castAdd n' i)) * v (fun i => z (Fin.natAdd D i))) with hSy
    have hFeq : polMap (D + n') (p * q) univ = fun w => ((D + n').choose D : ℝ) * Sy w :=
      funext (polMap_mul_sym hp q)
    have hnorm : tNorm (polMap (D + n') (p * q) univ) = ((D + n').choose D : ℝ) * tNorm Sy := by
      rw [hFeq, nu_tNorm_smul, abs_of_pos hbin]
    have hprod := nu_sym_prod u v (fun σ x => polMap_univ_perm p σ x) (fun σ x => polMap_univ_perm q σ x)
    have hkey : tNorm u * tNorm v ≤ Real.sqrt ((D + n').choose D : ℕ) * tNorm Sy := by
      unfold tNorm
      rw [← Real.sqrt_mul (tNormSq_nonneg' u), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hprod
    rw [hnorm, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hu0 : 0 ≤ tNorm u := nu_tNorm_nonneg _
    have hv0 : 0 ≤ tNorm v := nu_tNorm_nonneg _
    have hs0 : 0 ≤ Real.sqrt (mult (ps.map Prod.fst) n') := Real.sqrt_nonneg _
    calc ((D + n').choose D : ℝ) * (tNorm u * psum (ps.map Prod.fst) (univ : Finset (Fin n'))
            (fun b => tNorm (ptm p0 ps univ b)))
        ≤ ((D + n').choose D : ℝ) * (tNorm u * (Real.sqrt (mult (ps.map Prod.fst) n') * tNorm v)) := by
          gcongr
      _ = ((D + n').choose D : ℝ) * Real.sqrt (mult (ps.map Prod.fst) n') * (tNorm u * tNorm v) := by ring
      _ ≤ ((D + n').choose D : ℝ) * Real.sqrt (mult (ps.map Prod.fst) n') *
            (Real.sqrt ((D + n').choose D : ℕ) * tNorm Sy) := by gcongr
      _ = _ := by ring

/-- Siblings along the path (the other operand at every product step), mirroring `sibProd`. -/
noncomputable def sibsL (C : Circuit ι) : List Bool → ℕ → Opd ι → List (MvPolynomial ι ℝ)
  | [], _, _ => []
  | s :: ρ, pos, o => match o with
    | .gate k => if k < pos then (match C.gates[k]? with
        | some (.add a b) => sibsL C ρ k (if s then b else a)
        | some (.mul a b) => (if s then opdP C k a else opdP C k b) :: sibsL C ρ k (if s then b else a)
        | none => []) else []
    | _ => []

/-- The polynomial at the end of the path (read in the last gate). -/
noncomputable def endP (C : Circuit ι) : List Bool → ℕ → Opd ι → MvPolynomial ι ℝ
  | [], pos, o => opdP C pos o
  | s :: ρ, pos, o => match o with
    | .gate k => if k < pos then (match C.gates[k]? with
        | some (.add a b) => endP C ρ k (if s then b else a)
        | some (.mul a b) => endP C ρ k (if s then b else a)
        | none => 0) else 0
    | _ => 0

/-- A degree of homogeneity (if any). -/
noncomputable def hdeg (p : MvPolynomial ι ℝ) : ℕ :=
  open Classical in if h : ∃ D, p.IsHomogeneous D then Classical.choose h else 0

theorem hdeg_spec {p : MvPolynomial ι ℝ} (h : ∃ D, p.IsHomogeneous D) : p.IsHomogeneous (hdeg p) := by
  unfold hdeg
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The siblings with their degrees. -/
noncomputable def sibsD (C : Circuit ι) (ρ : List Bool) (pos : ℕ) (o : Opd ι) : List (ℕ × MvPolynomial ι ℝ) :=
  (sibsL C ρ pos o).map (fun p => (hdeg p, p))

/-- The chain of which the placement `b` is an instance (if any), mirroring `pc`. -/
def chn (C : Circuit ι) {j : ℕ} : List Bool → ℕ → Opd ι → Finset (Fin j) → ℕ → List (Finset (Fin j)) →
    Option (List (Finset (Fin j)))
  | [], _, _, _, _, _ => none
  | s :: ρ, pos, o, I, n0, b => match o with
    | .gate k => if k < pos then (match C.gates[k]? with
        | some (.add a b') => chn C ρ k (if s then b' else a) I n0 b
        | some (.mul a b') => (match b with
            | [] => none
            | B :: bs => if (if s then B.card < (I \ B).card else B.card ≤ (I \ B).card) then
                (if 2 * n0 < 3 * (I \ B).card then chn C ρ k (if s then b' else a) (I \ B) n0 bs
                 else if ρ = [] then some [I \ B]
                 else (match chn C ρ k (if s then b' else a) (I \ B) (I \ B).card bs with
                   | some (r :: rs) => some ((I \ B) :: r :: rs)
                   | _ => none))
              else none)
        | none => none) else none
    | _ => none

theorem psum_zero {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n)) : psum Ds U (fun _ => (0 : ℝ)) = 0 := by
  rw [psum_const, mul_zero]

/-- Restriction of a sum over all subsets to the subsets of one size. -/
theorem sum_powerset_restrict {j D : ℕ} (I : Finset (Fin j)) (g : Finset (Fin j) → ℝ)
    (hg : ∀ X, X.card ≠ D → g X = 0) :
    ∑ X ∈ I.powerset, g X = ∑ X ∈ I.powersetCard D, g X := by
  symm
  refine Finset.sum_subset (fun X hX => ?_) (fun X hX hX' => hg X ?_)
  · exact Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hX).1
  · intro h
    exact hX' (Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hX, h⟩)

/-- Product step, left factor heavy: reindex the sum by the complement. -/
theorem mul_step_left {j D : ℕ} (I : Finset (Fin j)) (sibf Hv : Finset (Fin j) → ℝ)
    (hs : ∀ X, X.card ≠ D → sibf X = 0) :
    (∑ I1 ∈ I.powerset, if (I \ I1).card ≤ I1.card then Hv I1 * sibf (I \ I1) else 0) =
      ∑ B ∈ I.powersetCard D, if B.card ≤ (I \ B).card then sibf B * Hv (I \ B) else 0 := by
  have hre : (∑ I1 ∈ I.powerset, if (I \ I1).card ≤ I1.card then Hv I1 * sibf (I \ I1) else 0) =
      ∑ B ∈ I.powerset, if B.card ≤ (I \ B).card then sibf B * Hv (I \ B) else 0 := by
    refine Finset.sum_nbij' (fun X => I \ X) (fun X => I \ X) ?_ ?_ ?_ ?_ ?_
    · intro X _; simp
    · intro X _; simp
    · intro X hX
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hX)
    · intro X hX
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hX)
    · intro X hX
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hX)]
      split_ifs <;> first | rfl | ring
  rw [hre]
  refine sum_powerset_restrict I _ fun X hX => ?_
  rw [hs X hX]
  simp

/-- Product step, right factor heavy. -/
theorem mul_step_right {j D : ℕ} (I : Finset (Fin j)) (sibf Hv : Finset (Fin j) → ℝ)
    (hs : ∀ X, X.card ≠ D → sibf X = 0) :
    (∑ I1 ∈ I.powerset, if (I \ I1).card ≤ I1.card then 0 else sibf I1 * Hv (I \ I1)) =
      ∑ B ∈ I.powersetCard D, if B.card < (I \ B).card then sibf B * Hv (I \ B) else 0 := by
  have hre : ∀ B, (if (I \ B).card ≤ B.card then (0 : ℝ) else sibf B * Hv (I \ B)) =
      if B.card < (I \ B).card then sibf B * Hv (I \ B) else 0 := by
    intro B
    by_cases h : (I \ B).card ≤ B.card
    · rw [if_pos h, if_neg (not_lt.2 h)]
    · rw [if_neg h, if_pos (not_le.1 h)]
  simp only [hre]
  refine sum_powerset_restrict I _ fun X hX => ?_
  rw [hs X hX]
  simp

/-- The heavy-factor value of a product step, expanded over the placements below it. -/
theorem heavy_expand (C : Circuit ι) {j : ℕ} (ρ' : List Bool) (k : ℕ) (op : Opd ι) (H : Finset (Fin j)) (n0 : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (w : Fin j → ι)
    (hIH : ∀ (pos' : ℕ) (o' : Opd ι) (I' : Finset (Fin j)) (n0' : ℕ) (S' : Finset (Fin j))
      (rest' : List (Finset (Fin j))) (w' : Fin j → ι), (∀ p ∈ sibsL C ρ' pos' o', ∃ D, p.IsHomogeneous D) →
      pc C ρ' pos' o' I' n0' (S' :: rest') w' =
        psum ((sibsD C ρ' pos' o').map Prod.fst) I'
          (fun b => if chn C ρ' pos' o' I' n0' b = some (S' :: rest') then
            ptm (endP C ρ' pos' o') (sibsD C ρ' pos' o') I' b w' else 0))
    (hhom : ∀ p ∈ sibsL C ρ' k op, ∃ D, p.IsHomogeneous D) :
    psum ((sibsD C ρ' k op).map Prod.fst) H (fun bs =>
      if (if 2 * n0 < 3 * H.card then chn C ρ' k op H n0 bs else if ρ' = [] then some [H] else
        match chn C ρ' k op H H.card bs with | some (r :: rs) => some (H :: r :: rs) | _ => none)
          = some (S :: rest)
      then ptm (endP C ρ' k op) (sibsD C ρ' k op) H bs w else 0) =
    (if 2 * n0 < 3 * H.card then pc C ρ' k op H n0 (S :: rest) w
      else if H = S then (match rest with
        | [] => if ρ' = [] then compO C j k op S w else 0
        | _ :: _ => pc C ρ' k op S S.card rest w) else 0) := by
  by_cases h1 : 2 * n0 < 3 * H.card
  · simp only [if_pos h1]
    exact (hIH k op H n0 S rest w hhom).symm
  simp only [if_neg h1]
  by_cases hρ : ρ' = []
  · subst hρ
    simp only [if_true]
    have e : psum ((sibsD C [] k op).map Prod.fst) H
        (fun bs => if some [H] = some (S :: rest) then ptm (endP C [] k op) (sibsD C [] k op) H bs w else 0) =
        if some [H] = some (S :: rest) then polMap j (opdP C k op) H w else 0 := by
      simp only [sibsD, sibsL, List.map_nil, psum, ptm, endP]
    rw [e]
    by_cases hHS : H = S
    · subst hHS
      cases rest with
      | nil => simp [compO]
      | cons r rs => simp [pc]
    · have : ¬ (some [H] = some (S :: rest)) := by
        intro h
        simp only [Option.some.injEq, List.cons.injEq] at h
        exact hHS h.1
      simp [this, hHS]
  · simp only [if_neg hρ]
    by_cases hHS : H = S
    · subst hHS
      cases rest with
      | nil =>
        have : ∀ bs, (match chn C ρ' k op H H.card bs with | some (r :: rs) => some (H :: r :: rs) | _ => none)
            ≠ some [H] := by
          intro bs
          rcases chn C ρ' k op H H.card bs with _ | _ | ⟨r, rs⟩ <;> simp
        simp only [this, if_false]
        simp [hρ, psum_zero]
      | cons r rs =>
        simp only [if_true]
        rw [hIH k op H H.card r rs w hhom]
        refine congrArg (psum _ _) (funext fun bs => ?_)
        rcases hc : chn C ρ' k op H H.card bs with _ | _ | ⟨r', rs'⟩
        · simp
        · simp
        · simp
    · simp only [if_neg hHS]
      have : ∀ bs, (match chn C ρ' k op H H.card bs with | some (r :: rs) => some (H :: r :: rs) | _ => none)
            ≠ some (S :: rest) := by
        intro bs
        rcases chn C ρ' k op H H.card bs with _ | _ | ⟨r, rs⟩ <;> simp [hHS]
      simp only [this, if_false]
      exact psum_zero _ _

/-- Right-hand side of the expansion at a product gate, reduced to a sum over the first sibling's row set. -/
theorem expand_rhs_mul (C : Circuit ι) {j : ℕ} (s : Bool) (ρ' : List Bool) (pos k : ℕ) (hk : k < pos)
    (a b' : Opd ι) (hG : C.gates[k]? = some (.mul a b')) (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) (w : Fin j → ι)
    (hIH : ∀ (pos' : ℕ) (o' : Opd ι) (I' : Finset (Fin j)) (n0' : ℕ) (S' : Finset (Fin j))
      (rest' : List (Finset (Fin j))) (w' : Fin j → ι), (∀ p ∈ sibsL C ρ' pos' o', ∃ D, p.IsHomogeneous D) →
      pc C ρ' pos' o' I' n0' (S' :: rest') w' =
        psum ((sibsD C ρ' pos' o').map Prod.fst) I'
          (fun b => if chn C ρ' pos' o' I' n0' b = some (S' :: rest') then
            ptm (endP C ρ' pos' o') (sibsD C ρ' pos' o') I' b w' else 0))
    (hhom : ∀ p ∈ sibsL C ρ' k (if s then b' else a), ∃ D, p.IsHomogeneous D) :
    psum ((sibsD C (s :: ρ') pos (.gate k)).map Prod.fst) I
      (fun b => if chn C (s :: ρ') pos (.gate k) I n0 b = some (S :: rest) then
        ptm (endP C (s :: ρ') pos (.gate k)) (sibsD C (s :: ρ') pos (.gate k)) I b w else 0) =
    ∑ B ∈ I.powersetCard (hdeg (if s then opdP C k a else opdP C k b')),
      if (if s then B.card < (I \ B).card else B.card ≤ (I \ B).card) then
        polMap j (if s then opdP C k a else opdP C k b') B w *
          (if 2 * n0 < 3 * (I \ B).card then pc C ρ' k (if s then b' else a) (I \ B) n0 (S :: rest) w
            else if I \ B = S then (match rest with
              | [] => if ρ' = [] then compO C j k (if s then b' else a) S w else 0
              | _ :: _ => pc C ρ' k (if s then b' else a) S S.card rest w) else 0)
      else 0 := by
  have hsD : sibsD C (s :: ρ') pos (.gate k) =
      (hdeg (if s then opdP C k a else opdP C k b'), (if s then opdP C k a else opdP C k b')) ::
        sibsD C ρ' k (if s then b' else a) := by
    simp [sibsD, sibsL, hk, hG]
  have hE : endP C (s :: ρ') pos (.gate k) = endP C ρ' k (if s then b' else a) := by
    simp [endP, hk, hG]
  rw [hsD, hE]
  simp only [List.map_cons, psum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hch : ∀ bs, chn C (s :: ρ') pos (.gate k) I n0 (B :: bs) =
      if (if s then B.card < (I \ B).card else B.card ≤ (I \ B).card) then
        (if 2 * n0 < 3 * (I \ B).card then chn C ρ' k (if s then b' else a) (I \ B) n0 bs
          else if ρ' = [] then some [I \ B]
          else (match chn C ρ' k (if s then b' else a) (I \ B) (I \ B).card bs with
            | some (r :: rs) => some ((I \ B) :: r :: rs)
            | _ => none)) else none := by
    intro bs
    simp [chn, hk, hG]
  simp only [hch]
  by_cases hcond : (if s then B.card < (I \ B).card else B.card ≤ (I \ B).card)
  · simp only [if_pos hcond]
    have : ∀ bs : List (Finset (Fin j)), ptm (endP C ρ' k (if s then b' else a))
        ((hdeg (if s then opdP C k a else opdP C k b'), (if s then opdP C k a else opdP C k b')) ::
          sibsD C ρ' k (if s then b' else a)) I (B :: bs) w =
        polMap j (if s then opdP C k a else opdP C k b') B w *
          ptm (endP C ρ' k (if s then b' else a)) (sibsD C ρ' k (if s then b' else a)) (I \ B) bs w :=
      fun bs => rfl
    have e1 : (psum ((sibsD C ρ' k (if s then b' else a)).map Prod.fst) (I \ B) fun bs =>
        if (if 2 * n0 < 3 * (I \ B).card then chn C ρ' k (if s then b' else a) (I \ B) n0 bs
          else if ρ' = [] then some [I \ B]
          else (match chn C ρ' k (if s then b' else a) (I \ B) (I \ B).card bs with
            | some (r :: rs) => some ((I \ B) :: r :: rs)
            | _ => none)) = some (S :: rest) then
          ptm (endP C ρ' k (if s then b' else a))
            ((hdeg (if s then opdP C k a else opdP C k b'), (if s then opdP C k a else opdP C k b')) ::
              sibsD C ρ' k (if s then b' else a)) I (B :: bs) w else 0) =
        polMap j (if s then opdP C k a else opdP C k b') B w *
          psum ((sibsD C ρ' k (if s then b' else a)).map Prod.fst) (I \ B) fun bs =>
        if (if 2 * n0 < 3 * (I \ B).card then chn C ρ' k (if s then b' else a) (I \ B) n0 bs
          else if ρ' = [] then some [I \ B]
          else (match chn C ρ' k (if s then b' else a) (I \ B) (I \ B).card bs with
            | some (r :: rs) => some ((I \ B) :: r :: rs)
            | _ => none)) = some (S :: rest) then
          ptm (endP C ρ' k (if s then b' else a)) (sibsD C ρ' k (if s then b' else a)) (I \ B) bs w else 0 := by
      rw [← psum_mul_left]
      refine congrArg (psum _ _) (funext fun bs => ?_)
      simp only [this]
      split_ifs <;> simp
    rw [e1]
    congr 1
    exact heavy_expand C ρ' k _ (I \ B) n0 S rest w hIH hhom
  · rw [if_neg hcond]
    simp only [if_neg hcond, reduceCtorEq, if_false]
    exact psum_zero _ _

/-- Expansion of the path value `pc` as a sum over placements of the siblings. -/
theorem pc_expand (C : Circuit ι) {j : ℕ} (ρ : List Bool) :
    ∀ (pos : ℕ) (o : Opd ι) (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
      (w : Fin j → ι), (∀ p ∈ sibsL C ρ pos o, ∃ D, p.IsHomogeneous D) →
      pc C ρ pos o I n0 (S :: rest) w =
        psum ((sibsD C ρ pos o).map Prod.fst) I
          (fun b => if chn C ρ pos o I n0 b = some (S :: rest) then
            ptm (endP C ρ pos o) (sibsD C ρ pos o) I b w else 0) := by
  induction ρ with
  | nil =>
    intro pos o I n0 S rest w _
    simp [pc, sibsD, sibsL, psum, chn]
  | cons s ρ' ih =>
    intro pos o I n0 S rest w hhom
    cases o with
    | var i => simp [pc, sibsD, sibsL, psum, chn]
    | const c => simp [pc, sibsD, sibsL, psum, chn]
    | gate k =>
      by_cases hk : k < pos
      swap
      · simp [pc, hk, sibsD, sibsL, psum, chn]
      rcases hG : C.gates[k]? with _ | G
      · simp [pc, hk, hG, sibsD, sibsL, psum, chn]
      cases G with
      | add a b' =>
        simp only [pc, hk, hG, sibsD, sibsL, endP, chn, if_true]
        simp only [sibsL, hk, hG, if_true] at hhom
        exact ih k _ I n0 S rest w hhom
      | mul a b' =>
        have hsib : sibsL C (s :: ρ') pos (.gate k) =
            (if s then opdP C k a else opdP C k b') :: sibsL C ρ' k (if s then b' else a) := by
          simp [sibsL, hk, hG]
        rw [hsib] at hhom
        have hsp := hdeg_spec (hhom _ (List.mem_cons_self ..))
        have hrest : ∀ p ∈ sibsL C ρ' k (if s then b' else a), ∃ D, p.IsHomogeneous D :=
          fun p hp => hhom p (List.mem_cons_of_mem _ hp)
        rw [expand_rhs_mul C s ρ' pos k hk a b' hG I n0 S rest w (fun pos' o' I' n0' S' rest' w' h => ih pos' o' I' n0' S' rest' w' h) hrest]
        cases s
        · simp only [pc, hk, hG, if_true, Bool.false_eq_true, if_false] at *
          refine (mul_step_left (D := hdeg (opdP C k b')) I (fun X => compO C j k b' X w)
            (fun H => if 2 * n0 < 3 * H.card then pc C ρ' k a H n0 (S :: rest) w
              else if H = S then (match rest with
                | [] => if ρ' = [] then compO C j k a S w else 0
                | _ :: _ => pc C ρ' k a S S.card rest w) else 0)
            (fun X hX => polMap_eq_zero_of_card hsp X hX w)).trans ?_
          rfl
        · simp only [pc, hk, hG, if_true] at *
          refine (mul_step_right (D := hdeg (opdP C k a)) I (fun X => compO C j k a X w)
            (fun H => if 2 * n0 < 3 * H.card then pc C ρ' k b' H n0 (S :: rest) w
              else if H = S then (match rest with
                | [] => if ρ' = [] then compO C j k b' S w else 0
                | _ :: _ => pc C ρ' k b' S S.card rest w) else 0)
            (fun X hX => polMap_eq_zero_of_card hsp X hX w)).trans ?_
          rfl

/-! ### Assembly -/

/-- The operand a bit selects in a gate. -/
def selO : Gate ι → Bool → Opd ι
  | .add a b, s => if s then b else a
  | .mul a b, s => if s then b else a

/-- Unfolding of `walk` at a valid gate with a gate that exists. -/
theorem walk_cons_of_gate (C : Circuit ι) (s : Bool) (ρ : List Bool) {pos k : ℕ} {G : Gate ι}
    (hk : k < pos) (hG : C.gates[k]? = some G) :
    walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k (selO G s) := by
  cases G <;> simp [walk, hk, hG, selO]

/-- Every sibling along a path through gates of degree `> k0` is homogeneous (`TFC`). -/
theorem sibsL_hom (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) (ρ : List Bool) :
    ∀ (pos : ℕ) (o : Opd ι), (∀ g ∈ walk C ρ pos o, g ∈ Vset C k0) →
      ∀ p ∈ sibsL C ρ pos o, ∃ D, p.IsHomogeneous D := by
  induction ρ with
  | nil =>
    intro pos o _ p hp
    simp [sibsL] at hp
  | cons s ρ' ih =>
    intro pos o hV p hp
    cases o with
    | var i => simp [sibsL] at hp
    | const c => simp [sibsL] at hp
    | gate k =>
      by_cases hk : k < pos
      swap
      · simp [sibsL, hk] at hp
      rcases hG : C.gates[k]? with _ | G
      · simp [sibsL, hk, hG] at hp
      cases G with
      | add a b' =>
        simp only [sibsL, hk, hG, if_true] at hp
        refine ih k _ (fun g hg => hV g ?_) p hp
        rw [walk_cons_of_gate C s ρ' hk hG]
        exact List.mem_cons_of_mem _ (by simpa [selO] using hg)
      | mul a b' =>
        simp only [sibsL, hk, hG, if_true, List.mem_cons] at hp
        rcases hp with rfl | hp
        · have hkV : k ∈ Vset C k0 := by
            apply hV
            rw [walk_cons_of_gate C s ρ' hk hG]
            exact List.mem_cons_self ..
          unfold Vset at hkV
          rw [Finset.mem_filter, Finset.mem_range] at hkV
          have := (hTF k hkV.1 hkV.2).2 a b' hG
          cases s
          · exact this.2
          · exact this.1
        · refine ih k _ (fun g hg => hV g ?_) p hp
          rw [walk_cons_of_gate C s ρ' hk hG]
          exact List.mem_cons_of_mem _ (by simpa [selO] using hg)

theorem sibProd_eq_prod (C : Circuit ι) (ρ : List Bool) :
    ∀ (pos : ℕ) (o : Opd ι), sibProd C ρ pos o = (sibsL C ρ pos o).prod := by
  induction ρ with
  | nil => intro pos o; simp [sibProd, sibsL]
  | cons s ρ' ih =>
    intro pos o
    cases o with
    | var i => simp [sibProd, sibsL]
    | const c => simp [sibProd, sibsL]
    | gate k =>
      by_cases hk : k < pos
      swap
      · simp [sibProd, sibsL, hk]
      rcases hG : C.gates[k]? with _ | G
      · simp [sibProd, sibsL, hk, hG]
      cases G with
      | add a b' => simp [sibProd, sibsL, hk, hG, ih]
      | mul a b' => simp [sibProd, sibsL, hk, hG, ih]

theorem endP_eq (C : Circuit ι) (ρ : List Bool) :
    ∀ (pos : ℕ) (o : Opd ι) (v : ℕ), (walk C ρ pos o).length = ρ.length + 1 →
      (walk C ρ pos o).getLast? = some v → endP C ρ pos o = gpoly C v := by
  induction ρ with
  | nil =>
    intro pos o v hl hv
    cases o with
    | var i => simp [walk] at hl
    | const c => simp [walk] at hl
    | gate k =>
      by_cases hk : k < pos
      · simp [walk, hk] at hv
        subst hv
        simp [endP, stab_opdP_gate, hk]
      · simp [walk, hk] at hl
  | cons s ρ' ih =>
    intro pos o v hl hv
    cases o with
    | var i => simp [walk] at hl
    | const c => simp [walk] at hl
    | gate k =>
      by_cases hk : k < pos
      swap
      · simp [walk, hk] at hl
      rcases hG : C.gates[k]? with _ | G
      · simp [walk, hk, hG] at hl
      · have hw := walk_cons_of_gate C s ρ' hk hG
        rw [hw] at hl hv
        have hl' : (walk C ρ' k (selO G s)).length = ρ'.length + 1 := by
          simpa using hl
        have hne : walk C ρ' k (selO G s) ≠ [] := by
          intro h; rw [h] at hl'; simp at hl'
        have hv' : (walk C ρ' k (selO G s)).getLast? = some v := by
          rcases hL : walk C ρ' k (selO G s) with _ | ⟨x, L⟩
          · exact absurd hL hne
          · rw [hL] at hv
            simpa [List.getLast?_cons_cons] using hv
        have := ih k (selO G s) v hl' hv'
        cases G <;> simpa [endP, hk, hG, selO] using this

theorem tNorm_zero' {j : ℕ} : tNorm (fun _ : Fin j → ι => (0 : ℝ)) = 0 := by
  simp [tNorm, tNormSq]

/-- Triangle inequality for placement sums. -/
theorem tNorm_psum_le {n : ℕ} (Ds : List ℕ) (U : Finset (Fin n))
    (X : List (Finset (Fin n)) → (Fin n → ι) → ℝ) :
    tNorm (fun w => psum Ds U (fun b => X b w)) ≤ psum Ds U (fun b => tNorm (X b)) := by
  induction Ds generalizing U X with
  | nil => exact le_rfl
  | cons D Ds ih =>
    simp only [psum]
    refine (nu_tNorm_finsum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    exact ih _ _

theorem sum_ite_some_le {α : Type*} [DecidableEq α] (s : Finset α) (x : Option α) (t : ℝ) (ht : 0 ≤ t) :
    ∑ c ∈ s, (if x = some c then t else 0) ≤ t := by
  cases x with
  | none => simp [ht]
  | some c0 =>
    simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp [ht]

theorem mult_le_factorial (Ds : List ℕ) : ∀ m, mult Ds m ≤ m.factorial := by
  induction Ds with
  | nil => intro m; exact Nat.factorial_pos m
  | cons D Ds ih =>
    intro m
    simp only [mult]
    by_cases hD : D ≤ m
    · have h1 := Nat.choose_mul_factorial_mul_factorial hD
      calc m.choose D * mult Ds (m - D) ≤ m.choose D * (m - D).factorial := Nat.mul_le_mul_left _ (ih _)
        _ ≤ m.choose D * D.factorial * (m - D).factorial := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos D))
        _ = m.factorial := h1
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- The norm of the contribution of the path to one chain is bounded by the placements that belong to the chain. -/
theorem norm_pcOut_le (C : Circuit ι) {j : ℕ} (ρ : List Bool)
    (hhom : ∀ p ∈ sibsL C ρ C.size C.out, ∃ D, p.IsHomogeneous D) (c : List (Finset (Fin j))) :
    tNorm (pcOut C ρ c) ≤ psum ((sibsD C ρ C.size C.out).map Prod.fst) univ
      (fun b => if chn C ρ C.size C.out univ j b = some c then
        tNorm (ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b) else 0) := by
  cases c with
  | nil =>
    have : pcOut C ρ ([] : List (Finset (Fin j))) = fun _ => 0 := funext fun w => by
      unfold pcOut
      cases ρ <;> simp [pc]
    rw [this, tNorm_zero']
    exact psum_nonneg _ _ fun b => by split_ifs <;> simp [nu_tNorm_nonneg]
  | cons S rest =>
    have hfun : pcOut C ρ (S :: rest) = fun w => psum ((sibsD C ρ C.size C.out).map Prod.fst) univ
        (fun b => if chn C ρ C.size C.out univ j b = some (S :: rest) then
          ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b w else 0) :=
      funext fun w => pc_expand C ρ C.size C.out univ j S rest w hhom
    rw [hfun]
    refine (tNorm_psum_le _ _ (fun b w => if chn C ρ C.size C.out univ j b = some (S :: rest) then
          ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b w else 0)).trans
      (psum_mono _ _ fun b => ?_)
    by_cases h : chn C ρ C.size C.out univ j b = some (S :: rest)
    · simp only [if_pos h]; exact le_rfl
    · simp only [if_neg h]; exact tNorm_zero'.le

end SPB

open SPB

theorem stab_path_bound (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) {j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    (ρ : List Bool) (hV : ∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0)
    (hl : (walk C ρ C.size C.out).length = ρ.length + 1) {v : ℕ} (hv : pathEnd C ρ = some v) :
    ∑ c ∈ chains j d, tNorm (pcOut C ρ c) ≤ Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j v) := by
  have hhom := sibsL_hom C hTF ρ C.size C.out hV
  have hsum : ∑ c ∈ chains j d, tNorm (pcOut C ρ c) ≤
      psum ((sibsD C ρ C.size C.out).map Prod.fst) (univ : Finset (Fin j))
        (fun b => tNorm (ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b)) := by
    calc ∑ c ∈ chains j d, tNorm (pcOut C ρ c)
        ≤ ∑ c ∈ chains j d, psum ((sibsD C ρ C.size C.out).map Prod.fst) (univ : Finset (Fin j))
          (fun b => if chn C ρ C.size C.out univ j b = some c then
            tNorm (ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b) else 0) :=
          Finset.sum_le_sum fun c _ => norm_pcOut_le C ρ hhom c
      _ = psum ((sibsD C ρ C.size C.out).map Prod.fst) (univ : Finset (Fin j))
          (fun b => ∑ c ∈ chains j d, if chn C ρ C.size C.out univ j b = some c then
            tNorm (ptm (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) univ b) else 0) :=
          (psum_finsum _ _ _ _).symm
      _ ≤ _ := psum_mono _ _ fun b => sum_ite_some_le _ _ _ (nu_tNorm_nonneg _)
  have hh : ∀ x ∈ sibsD C ρ C.size C.out, x.2.IsHomogeneous x.1 := by
    intro x hx
    simp only [sibsD, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hdeg_spec (hhom p hp)
  have hpb := placement_bound (endP C ρ C.size C.out) (sibsD C ρ C.size C.out) hh j
  have hctx := stab_ctx_path C hTF ρ hV hl hv
  have hend := endP_eq C ρ C.size C.out v hl hv
  have hsnd : (sibsD C ρ C.size C.out).map Prod.snd = sibsL C ρ C.size C.out := by
    simp [sibsD, List.map_map, Function.comp_def]
  have hP : plainE C j v = polMap j (endP C ρ C.size C.out * ((sibsD C ρ C.size C.out).map Prod.snd).prod) univ := by
    unfold plainE
    rw [hctx, hend, hsnd, sibProd_eq_prod]
  rw [hP]
  refine hsum.trans (hpb.trans ?_)
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (nu_tNorm_nonneg _)
  exact_mod_cast mult_le_factorial _ j

end GwExponent.Algebra

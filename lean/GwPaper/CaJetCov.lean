-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaFinDiff
import GwPaper.CaGam

/-!
# Ca: covariances of the difference-quotient jet converge to `jetCov`

**Plan.** Write `caJetQ X h ω p = h^{-a} Σ_{s ⊆ Fin a} (-1)^{a-|s|} X(h Σ_{i∈s} d_i) ω p.1` with `a = jetOrd p.2`,
`d = jetDirs p.2` (cases on `p.2`; for `a = 2` the four subsets). Expand the product and integrate term by term
(`integral_finset_sum`, `integral_mul_left`; integrability: `X θ i ∈ L²` from `HasGaussianLaw.memLp_two` of
`hX.gaussian.hasGaussianLaw_eval`, `MemLp.integrable_mul`); `hX.cov` gives
`E[X θ i X θ' j] = g(θ' - θ)`, `g = fun Δ => Rcov (gam Δ) p.1 q.1`. The double subset sum is exactly the iterated
difference of `g` at `0` with vectors `Fin.append (-d_p) (d_q)` (`Finset (Fin (a+b)) ≃ Finset (Fin a) × Finset (Fin b)`
via `Fin.append`/`Fin.castAdd`/`Fin.natAdd`; `(-1)^{a+b-|s|-|s'|}`), divided by `h^{a+b}`.
`ca_iterDiff_tendsto` (`n = a + b ≤ 4`, `g` smooth by `ca_Rcov_contDiff`) and multilinearity
(`ContinuousMultilinearMap.map_neg`-type: `D^n g(0)[-d_p ++ d_q] = (-1)^a D^n g(0)[d_p ++ d_q]`, via
`Fin.append` and `map_smul` with `-1`) give `jetCov p q`. About 200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

lemma cajc_ne {n m : ℕ} (i : Fin n) (j : Fin m) : Fin.natAdd n j ≠ Fin.castAdd m i := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Splitting subsets of `Fin (n + m)` into a pair of subsets. -/
def cajcEquiv (n m : ℕ) : Finset (Fin n) × Finset (Fin m) ≃ Finset (Fin (n + m)) where
  toFun st := st.1.map (Fin.castAddEmb m) ∪ st.2.map (Fin.natAddEmb n)
  invFun u := (Finset.univ.filter (fun i => Fin.castAdd m i ∈ u),
    Finset.univ.filter (fun j => Fin.natAdd n j ∈ u))
  left_inv st := by
    obtain ⟨s, t⟩ := st
    ext k
    · simp [cajc_ne]
    · simp [(cajc_ne _ _).symm]
  right_inv u := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [cajc_ne]
    · simp [(cajc_ne _ _).symm]

lemma cajc_split {M : Type*} [AddCommMonoid M] (n m : ℕ) (F : Finset (Fin (n + m)) → M) :
    ∑ u, F u = ∑ s : Finset (Fin n), ∑ t : Finset (Fin m),
      F (s.map (Fin.castAddEmb m) ∪ t.map (Fin.natAddEmb n)) := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ), Finset.univ_product_univ]
  exact (Fintype.sum_equiv (cajcEquiv n m) _ _ (fun _ => rfl)).symm

lemma cajc_disj (n m : ℕ) (s : Finset (Fin n)) (t : Finset (Fin m)) :
    Disjoint (s.map (Fin.castAddEmb m)) (t.map (Fin.natAddEmb n)) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [Finset.mem_map] at hk hk'
  obtain ⟨i, -, rfl⟩ := hk
  obtain ⟨j, -, hj⟩ := hk'
  exact cajc_ne i j hj

lemma cajc_rep {Ω : Type*} (X : Θ → Ω → V4) (h : ℝ) (ω : Ω) (p : JetIdx) :
    caJetQ X h ω p = (h ^ jetOrd p.2)⁻¹ * ∑ s : Finset (Fin (jetOrd p.2)),
      (-1 : ℝ) ^ (jetOrd p.2 - s.card) * X (h • ∑ k ∈ s, jetDirs p.2 k) ω p.1 := by
  obtain ⟨c, a⟩ := p
  rcases a with u | k | ⟨k, l⟩
  · have hs : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    show X 0 ω c = (h ^ 0)⁻¹ * ∑ s : Finset (Fin 0),
      (-1 : ℝ) ^ (0 - s.card) * X (h • ∑ k ∈ s, (Fin.elim0 : Fin 0 → Θ) k) ω c
    rw [hs]
    simp
  · have hs : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    show (X (h • Pi.single k 1) ω c - X 0 ω c) / h = (h ^ 1)⁻¹ * ∑ s : Finset (Fin 1),
      (-1 : ℝ) ^ (1 - s.card) * X (h • ∑ k' ∈ s, (fun _ => Pi.single k 1 : Fin 1 → Θ) k') ω c
    rw [hs, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
      smul_zero, pow_one, pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, neg_one_mul]
    ring
  · have hs : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    show (X (h • Pi.single k 1 + h • Pi.single l 1) ω c - X (h • Pi.single k 1) ω c -
        X (h • Pi.single l 1) ω c + X 0 ω c) / h ^ 2 = (h ^ 2)⁻¹ * ∑ s : Finset (Fin 2),
      (-1 : ℝ) ^ (2 - s.card) * X (h • ∑ k' ∈ s, (![Pi.single k 1, Pi.single l 1] : Fin 2 → Θ) k') ω c
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [smul_add, Finset.card_insert_of_notMem]
    ring

lemma cajc_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) (i j : Fin 4) (a b : ℕ) (d : Fin a → Θ) (d' : Fin b → Θ) (h : ℝ) :
    ∫ ω, ((h ^ a)⁻¹ * ∑ s : Finset (Fin a), (-1 : ℝ) ^ (a - s.card) * X (h • ∑ k ∈ s, d k) ω i) *
        ((h ^ b)⁻¹ * ∑ t : Finset (Fin b), (-1 : ℝ) ^ (b - t.card) * X (h • ∑ k ∈ t, d' k) ω j) ∂P =
      (∑ u : Finset (Fin (a + b)), (-1 : ℝ) ^ (a + b - u.card) *
        (fun Δ => Rcov (gam Δ) i j) (0 + h • ∑ k ∈ u, Fin.append (fun k => -d k) d' k)) / h ^ (a + b) := by
  have := hX.isProb
  have hi : ∀ (θ : Θ) (i : Fin 4), MemLp (fun ω => X θ ω i) 2 P := fun θ i =>
    ((hX.gaussian.hasGaussianLaw_eval θ).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).memLp_two
  have hii : ∀ (θ θ' : Θ) (i j : Fin 4), Integrable (fun ω => X θ ω i * X θ' ω j) P :=
    fun θ θ' i j => (hi θ i).integrable_mul (hi θ' j)
  have hfun : (fun ω => ((h ^ a)⁻¹ * ∑ s : Finset (Fin a), (-1 : ℝ) ^ (a - s.card) * X (h • ∑ k ∈ s, d k) ω i) *
        ((h ^ b)⁻¹ * ∑ t : Finset (Fin b), (-1 : ℝ) ^ (b - t.card) * X (h • ∑ k ∈ t, d' k) ω j)) =
      fun ω => (h ^ a)⁻¹ * (h ^ b)⁻¹ * ∑ s : Finset (Fin a), ∑ t : Finset (Fin b),
        ((-1 : ℝ) ^ (a - s.card) * (-1 : ℝ) ^ (b - t.card)) *
          (X (h • ∑ k ∈ s, d k) ω i * X (h • ∑ k ∈ t, d' k) ω j) := by
    funext ω
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun s _ => integrable_finsetSum _
    (fun t _ => (hii _ _ i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun t _ => (hii _ _ i j).const_mul _), integral_const_mul, hX.cov]
  rw [cajc_split, div_eq_inv_mul, pow_add, mul_inv]
  refine congrArg ((h ^ a)⁻¹ * (h ^ b)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hsa : s.card ≤ a := by simpa using s.card_le_univ
  have htb : t.card ≤ b := by simpa using t.card_le_univ
  rw [Finset.card_union_of_disjoint (cajc_disj a b s t), Finset.card_map, Finset.card_map,
    Finset.sum_union (cajc_disj a b s t), Finset.sum_map, Finset.sum_map]
  simp only [Fin.coe_castAddEmb, Fin.natAddEmb_apply, Fin.append_left, Fin.append_right, zero_add,
    Finset.sum_neg_distrib]
  rw [show a + b - (s.card + t.card) = (a - s.card) + (b - t.card) by omega, pow_add,
    smul_add, smul_neg, neg_add_eq_sub]

theorem cajc_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) (p q : JetIdx) :
    Tendsto (fun h : ℝ => ∫ ω, caJetQ X h ω p * caJetQ X h ω q ∂P) (𝓝[≠] 0) (𝓝 (jetCov p q)) := by
  have hlim := ca_iterDiff_tendsto (jetOrd p.2 + jetOrd q.2) (fun Δ => Rcov (gam Δ) p.1 q.1) (ca_Rcov_contDiff _ p.1 q.1) 0
    (Fin.append (fun k => -jetDirs p.2 k) (jetDirs q.2))
  have hD : iteratedFDeriv ℝ (jetOrd p.2 + jetOrd q.2) (fun Δ => Rcov (gam Δ) p.1 q.1) 0 (Fin.append (fun k => -jetDirs p.2 k) (jetDirs q.2)) =
      jetCov p q := by
    have hv : Fin.append (fun k => -jetDirs p.2 k) (jetDirs q.2) =
        fun k => (Fin.append (fun _ => (-1 : ℝ)) (fun _ => 1) : Fin (jetOrd p.2 + jetOrd q.2) → ℝ) k •
          Fin.append (jetDirs p.2) (jetDirs q.2) k := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left, Fin.append_left, neg_one_smul, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right, one_smul, Fin.append_right]
    rw [hv, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_pow, mul_one, smul_eq_mul]
    rfl
  rw [← hD]
  refine hlim.congr' ?_
  filter_upwards with h
  simp only [cajc_rep]
  exact (cajc_general hX p.1 q.1 (jetOrd p.2) (jetOrd q.2) (jetDirs p.2) (jetDirs q.2) h).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_jetQ_cov_tendsto (hX : IsMIQField P X) (p q : JetIdx) :
    Tendsto (fun h : ℝ => ∫ ω, caJetQ X h ω p * caJetQ X h ω q ∂P) (𝓝[≠] 0) (𝓝 (jetCov p q)) := by
  exact cajc_main hX p q

end GwPaper.Cr

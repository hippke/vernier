-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs

/-!
# Letter frame and final-block bound for the local test functions (package `SpYLocal`)

Source: SPINE2.md Lemma 2.4, proof ("Norms": "for fixed letters each entry of Core_t is ⟨c, μ^{⊗k_t}⟩ with c a fixed
tensor ...; an internal block with e ≥ 1 contributes ∑_l (...) μ_l^e ...; positions with a common letter are diagonal
restrictions, which are sub-sums"), in the form needed by `letter_train_pos` (SpYGlue): the hypotheses `hLF`, `hHF`.

`blockG y i0 o kd rp wt a u` (SpYDefs) is a product of `y` over the weighted positions times constraints. With
`k = ∑_p wt (o + p)` (number of weighted positions; `wt ≤ 1`):
- `block_letter_frame`: `FrameBound μ k K` implies `E_θ ∑_{a on usedSlots} ⟨φ, blockG (μ θ) a⟩² ≤ K ‖φ‖²`;
- `block_final_bound`: `∑_i y_i² ≤ h²` implies `∑_{a on usedSlots} ⟨z, blockG y a⟩² ≤ h^{2k} ‖z‖²` pointwise.
Hypothesis `hin`: every internal block (kind 1) has a weighted position (true for patterns with a compatible weight:
kind 1 means `e ≥ 1`). Without it the free letter of the block is summed and the bound fails by `|ι|`.
Numerical test: `spy_numerics/test_spy.py` (3): 300 random blocks from random patterns, worst ratio 1.000 (tight).

Proof plan.
1. Let `Wp = {p : wt (o+p) = 1}` and fix a bijection `e : Fin k ≃ Wp` (`Fintype.equivFinOfCardEq`; `k = #Wp` since
   `wt ≤ 1`: `Finset.sum_boole`-style). For a slot assignment `a` and `x : Fin k → ι` put
   `c a x = ∑_u [u ∘ e = x] φ u · [constraints of blockG at (a, u)]`. Then `wInner φ (blockG y a) = ∑_x c a x ∏_i y (x i)`
   (`Finset.sum_fiberwise` over `u ↦ u ∘ e`; the product `∏_p y (u p)^{wt}` equals `∏_i y (x i)`, `Fintype.prod_equiv`).
2. Uniqueness: for given `(a, x)` at most one `u` satisfies the constraints with `u ∘ e = x` (kind 0: `u p = i0`;
   kind 2: `u p = aN i0 a (rp (o+p))`; kind 1: `u p = u q = x _` for the weighted `q` of `hin`; weighted positions: `x`).
   So `c a x = φ u` for that `u` or `0`, and `(a, x) ↦ u` is injective on pairs with `a = i0` off `usedSlots`
   (`a r = u p` for the `p` defining the slot `r`). Hence `∑_{a ∈ sumOn} ∑_x (c a x)² ≤ ∑_u φ u² = tNormSq φ`
   (`Finset.sum_le_sum_of_inj`-type argument, or `Finset.sum_nbij'` onto a subset and `sum_le_sum_of_subset_of_nonneg`).
3. Frame: `eθ (⟨φ, blockG (μ θ) a⟩²) ≤ K ‖c a‖²` by `hF (c a)`; exchange `eθ` with the finite sum over `a`
   (`eθ` linear: unfold, `Finset.sum_div`, `Finset.sum_comm`), then step 2.
4. Final bound: Cauchy-Schwarz per `a` (`inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`):
   `⟨z, blockG y a⟩² ≤ ‖c a‖² ∑_x ∏_i y (x i)² = ‖c a‖² (∑_i y_i²)^k` (`Finset.prod_univ_sum`), `≤ h^{2k} ‖c a‖²`
   (`pow_le_pow_left`, `pow_mul`); sum over `a` and step 2.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

namespace SpYLocal

/-- The constraint part of `blockG`. -/
def Cnd (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp : ℕ → ℕ) (a : Fin nD → ι) (u : Fin ℓ → ι) : Prop :=
  (∀ p : Fin ℓ, kd (o + p) = 0 → u p = i0) ∧ (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a (rp (o + p))) ∧
      (∀ p q : Fin ℓ, kd (o + p) = 1 → rp (o + p) = rp (o + q) → u p = u q)

scoped instance (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp : ℕ → ℕ) (a : Fin nD → ι) (u : Fin ℓ → ι) :
    Decidable (Cnd i0 o kd rp a u) := by unfold Cnd; infer_instance

/-- `blockG` as constraint indicator times the weighted product. -/
lemma blockG_eq (μ : ι → ℝ) (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp wt : ℕ → ℕ) (a : Fin nD → ι)
    (u : Fin ℓ → ι) :
    blockG μ i0 o kd rp wt a u = if Cnd i0 o kd rp a u then ∏ p, μ (u p) ^ wt (o + p) else 0 := by
  by_cases h : Cnd i0 o kd rp a u
  · rw [if_pos h]; unfold blockG; exact if_pos h
  · rw [if_neg h]; unfold blockG; exact if_neg h

/-- Enumeration of the weighted positions of a block by `Fin k`, `k = ∑ wt`. -/
lemma exists_enum (o ℓ : ℕ) (wt : ℕ → ℕ) (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1) :
    ∃ e : Fin (∑ p : Fin ℓ, wt (o + p)) → Fin ℓ, (∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p) ∧
      ∀ g : Fin ℓ → ℝ, ∏ p, g p ^ wt (o + p) = ∏ t, g (e t) := by
  classical
  have hcard : Fintype.card {p : Fin ℓ // wt (o + p) = 1} = ∑ p : Fin ℓ, wt (o + p) := by
    rw [Fintype.card_subtype]
    have : ∀ p : Fin ℓ, wt (o + p) = if wt (o + p) = 1 then 1 else 0 := by
      intro p; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw p) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_boole]
    simp
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun t => (σ.symm t).1, fun p hp => ⟨σ ⟨p, hp⟩, by simp⟩, fun g => ?_⟩
  have h1 : ∀ p : Fin ℓ, g p ^ wt (o + p) = if wt (o + p) = 1 then g p else 1 := by
    intro p; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw p) with h | h <;> simp [h]
  rw [Finset.prod_congr rfl (fun p _ => h1 p), Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_subtype (univ.filter fun p : Fin ℓ => wt (o + p) = 1)
      (p := fun p : Fin ℓ => wt (o + p) = 1) (by simp)]
  exact (Equiv.prod_comp σ.symm (fun w => g w.1)).symm


/-- Uniqueness of the block word: given the slot letters and the letters at the weighted positions,
at most one word satisfies the constraints. -/
lemma cnd_unique (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {k : ℕ} (e : Fin k → Fin ℓ) (he : ∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p)
    {a : Fin nD → ι} {u u' : Fin ℓ → ι} (hu : Cnd i0 o kd rp a u) (hu' : Cnd i0 o kd rp a u')
    (hx : ∀ t, u (e t) = u' (e t)) : u = u' := by
  obtain ⟨h0, h2, h1⟩ := hu
  obtain ⟨h0', h2', h1'⟩ := hu'
  funext p
  rcases hkd p with hp | hp | hp
  · rw [h0 p hp, h0' p hp]
  · obtain ⟨q, hq1, hqr, hqw⟩ := hin p hp
    obtain ⟨t, rfl⟩ := he q hqw
    rw [h1 p (e t) hp hqr.symm, h1' p (e t) hp hqr.symm, hx t]
  · rw [h2 p hp, h2' p hp]

/-- Uniqueness of the slot assignment: an assignment fixed to `i0` off the used slots is determined by any
word satisfying its constraints. -/
lemma slot_unique (i0 : ι) (o ℓ nD : ℕ) (kd rp : ℕ → ℕ) {a a' : Fin nD → ι} {u : Fin ℓ → ι}
    (ha : a ∈ Fintype.piFinset (fun b : Fin nD => if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0}))
    (ha' : a' ∈ Fintype.piFinset
      (fun b : Fin nD => if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0}))
    (hu : Cnd i0 o kd rp a u) (hu' : Cnd i0 o kd rp a' u) : a = a' := by
  funext b
  by_cases hb : b ∈ usedSlots nD o ℓ kd rp
  · obtain ⟨p, hp, hpb⟩ := (mem_filter.mp hb).2
    have e1 := hu.2.1 p hp
    have e2 := hu'.2.1 p hp
    simp only [aN, hpb, b.isLt, dite_true] at e1 e2
    exact e1.symm.trans e2
  · have h1 := Fintype.mem_piFinset.mp ha b
    have h2 := Fintype.mem_piFinset.mp ha' b
    simp only [hb, if_false, mem_singleton] at h1 h2
    rw [h1, h2]

/-- A sum over a set with at most one element squares termwise. -/
lemma sq_sum_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (h : ∀ u v, P u → P v → u = v) :
    (∑ u, if P u then f u else 0) ^ 2 = ∑ u, if P u then f u ^ 2 else 0 := by
  by_cases hex : ∃ u0, P u0
  · obtain ⟨u0, hu0⟩ := hex
    have key : ∀ g : α → ℝ, (∑ u, if P u then g u else 0) = g u0 := by
      intro g
      rw [Finset.sum_eq_single u0 (fun v _ hv => if_neg fun hP => hv (h v u0 hP hu0))
        (fun h' => absurd (mem_univ u0) h'), if_pos hu0]
    rw [key f, key (fun u => f u ^ 2)]
  · simp only [not_exists] at hex
    simp [hex]

/-- Coefficients of `⟨φ, blockG · a⟩` as a polynomial in the letters at the weighted positions. -/
noncomputable def coef (i0 : ι) (o : ℕ) {ℓ nD k : ℕ} (kd rp : ℕ → ℕ) (e : Fin k → Fin ℓ)
    (φ : (Fin ℓ → ι) → ℝ) (a : Fin nD → ι) (x : Fin k → ι) : ℝ :=
  ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u else 0

/-- Expansion of `⟨φ, blockG f a⟩` in the monomials `∏_t f (x t)`. -/
lemma wInner_expand (f : ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ) {k : ℕ} (e : Fin k → Fin ℓ)
    (hprod : ∀ g : Fin ℓ → ℝ, ∏ p, g p ^ wt (o + p) = ∏ t, g (e t))
    (φ : (Fin ℓ → ι) → ℝ) (a : Fin nD → ι) :
    wInner φ (blockG f i0 o kd rp wt a) = ∑ x, coef i0 o kd rp e φ a x * ∏ t, f (x t) := by
  unfold wInner coef
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [blockG_eq, hprod (fun p => f (u p))]
  by_cases hc : Cnd i0 o kd rp a u
  · simp [hc]
  · simp [hc]

/-- Step 2 of the plan: the coefficient energies over all slot assignments are bounded by `‖φ‖²`. -/
lemma coef_energy (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {k : ℕ} (e : Fin k → Fin ℓ) (he : ∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p)
    (φ : (Fin ℓ → ι) → ℝ) :
    sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e φ a x ^ 2) ≤ tNormSq φ := by
  unfold sumOn tNormSq coef
  -- square of each coefficient = sum of squares (one word per `(a, x)`)
  have hsq : ∀ (a : Fin nD → ι) (x : Fin k → ι),
      (∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u else 0) ^ 2 =
        ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u ^ 2 else 0 := by
    intro a x
    refine sq_sum_ite _ _ fun u v hu hv => ?_
    refine cnd_unique i0 o ℓ nD kd rp wt hin hkd e he hu.1 hv.1 fun t => ?_
    exact (congrFun hu.2 t).trans (congrFun hv.2 t).symm
  simp_rw [hsq]
  -- summing over `x` removes the second constraint
  have hx : ∀ a : Fin nD → ι,
      (∑ x : Fin k → ι, ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u ^ 2 else 0) =
        ∑ u, if Cnd i0 o kd rp a u then φ u ^ 2 else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hc : Cnd i0 o kd rp a u
    · simp [hc]
    · simp [hc]
  simp_rw [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_filter]
  -- at most one slot assignment fits the word `u`
  have hcard : ((Fintype.piFinset (fun b : Fin nD =>
      if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0})).filter
        (fun a => Cnd i0 o kd rp a u)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha a' ha' => ?_
    rw [mem_filter] at ha ha'
    exact slot_unique i0 o ℓ nD kd rp ha.1 ha'.1 ha.2 ha'.2
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (_ : ℝ) * φ u ^ 2 ≤ 1 * φ u ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = φ u ^ 2 := one_mul _


/-- `block_letter_frame` with the kind-range hypothesis `hkd` (the frozen statement lacks it and is false
without it: a position of kind `∉ {0,1,2}` with weight `0` is unconstrained and summed). -/
theorem block_letter_frame_of_kd (μ : Θ → ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {K : ℝ} (hF : FrameBound μ (∑ p : Fin ℓ, wt (o + p)) K) (φ : (Fin ℓ → ι) → ℝ) :
    eθ (fun θ => sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) ≤ K * tNormSq φ := by
  obtain ⟨e, he, hprod⟩ := exists_enum o ℓ wt hw
  -- the frame constant is nonnegative (test with a unit coefficient)
  have hK : 0 ≤ K := by
    have h := hF (fun w => if w = fun _ => i0 then 1 else 0)
    have hlhs : 0 ≤ eθ (fun θ => (∑ w : Fin (∑ p : Fin ℓ, wt (o + p)) → ι,
        (if w = fun _ => i0 then (1 : ℝ) else 0) * ∏ t, μ θ (w t)) ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hrhs : (∑ w : Fin (∑ p : Fin ℓ, wt (o + p)) → ι,
        (if w = fun _ => i0 then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp
    rw [hrhs, mul_one] at h
    exact hlhs.trans h
  -- frame bound for each slot assignment
  have hstep : ∀ a : Fin nD → ι, eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2) ≤
      K * ∑ x, coef i0 o kd rp e φ a x ^ 2 := by
    intro a
    simp_rw [wInner_expand _ i0 o ℓ nD kd rp wt e hprod φ a]
    exact hF (coef i0 o kd rp e φ a)
  -- exchange `eθ` with the sum over slot assignments
  have hswap : eθ (fun θ => sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) =
      sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) := by
    unfold eθ sumOn
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hswap]
  calc sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2))
      ≤ sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => K * ∑ x, coef i0 o kd rp e φ a x ^ 2) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = K * sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e φ a x ^ 2) := by
        unfold sumOn; rw [Finset.mul_sum]
    _ ≤ K * tNormSq φ :=
        mul_le_mul_of_nonneg_left (coef_energy i0 o ℓ nD kd rp wt hin hkd e he φ) hK

/-- `block_final_bound` with the kind-range hypothesis `hkd`. -/
theorem block_final_bound_of_kd (y : ι → ℝ) {h : ℝ} (hy : ∑ i, y i ^ 2 ≤ h ^ 2) (i0 : ι) (o ℓ nD : ℕ)
    (kd rp wt : ℕ → ℕ) (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    (z : (Fin ℓ → ι) → ℝ) :
    sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => wInner z (blockG y i0 o kd rp wt a) ^ 2) ≤
      h ^ (2 * ∑ p : Fin ℓ, wt (o + p)) * tNormSq z := by
  obtain ⟨e, he, hprod⟩ := exists_enum o ℓ wt hw
  generalize hk : (∑ p : Fin ℓ, wt (o + p)) = k at e he hprod ⊢
  -- total mass of the monomials
  have hmono : (∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2) ≤ h ^ (2 * k) := by
    have : (∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2) = (∑ i, y i ^ 2) ^ k := by
      simp_rw [← Finset.prod_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin k) i => y i ^ 2)]
      simp
    rw [this, pow_mul]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy k
  have hH : 0 ≤ h ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg h) k
  -- Cauchy-Schwarz for each slot assignment
  have hstep : ∀ a : Fin nD → ι, wInner z (blockG y i0 o kd rp wt a) ^ 2 ≤
      h ^ (2 * k) * ∑ x, coef i0 o kd rp e z a x ^ 2 := by
    intro a
    rw [wInner_expand _ i0 o ℓ nD kd rp wt e hprod z a]
    calc _ ≤ (∑ x, coef i0 o kd rp e z a x ^ 2) * ∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x, coef i0 o kd rp e z a x ^ 2) * h ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hmono (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := mul_comm _ _
  calc sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => wInner z (blockG y i0 o kd rp wt a) ^ 2)
      ≤ sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => h ^ (2 * k) * ∑ x, coef i0 o kd rp e z a x ^ 2) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = h ^ (2 * k) * sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e z a x ^ 2) := by
        unfold sumOn; rw [Finset.mul_sum]
    _ ≤ h ^ (2 * k) * tNormSq z :=
        mul_le_mul_of_nonneg_left (coef_energy i0 o ℓ nD kd rp wt hin hkd e he z) hH

end SpYLocal

/- STATEMENT ISSUE (rule 6): `block_letter_frame` and `block_final_bound` are false as stated, since they
lack the kind-range hypothesis `hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2`.
Counterexample: ℓ = 1, nD = 0, ι = Fin 2, Θ = Unit, μ ≡ 1, kd ≡ 3, rp = wt ≡ 0, φ ≡ 1, K = 1: blockG ≡ 1,
LHS = 4 > 2 = RHS. With `hkd` both are proved below as `SpYLocal.block_letter_frame_of_kd` and
`SpYLocal.block_final_bound_of_kd`; after adding `hkd` after `hin`, the proofs are
`SpYLocal.block_letter_frame_of_kd μ i0 o ℓ nD kd rp wt hw hin hkd hF φ` and
`SpYLocal.block_final_bound_of_kd y hy i0 o ℓ nD kd rp wt hw hin hkd z`. -/

theorem block_letter_frame (μ : Θ → ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {K : ℝ} (hF : FrameBound μ (∑ p : Fin ℓ, wt (o + p)) K) (φ : (Fin ℓ → ι) → ℝ) :
    eθ (fun θ => sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) ≤ K * tNormSq φ := by
  exact SpYLocal.block_letter_frame_of_kd μ i0 o ℓ nD kd rp wt hw hin hkd hF φ

theorem block_final_bound (y : ι → ℝ) {h : ℝ} (hy : ∑ i, y i ^ 2 ≤ h ^ 2) (i0 : ι) (o ℓ nD : ℕ)
    (kd rp wt : ℕ → ℕ) (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    (z : (Fin ℓ → ι) → ℝ) :
    sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => wInner z (blockG y i0 o kd rp wt a) ^ 2) ≤
      h ^ (2 * ∑ p : Fin ℓ, wt (o + p)) * tNormSq z := by
  exact SpYLocal.block_final_bound_of_kd y hy i0 o ℓ nD kd rp wt hw hin hkd z

/-- The block test function depends on the slot letters only through the used slots. -/
theorem blockG_bondDep (y : ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ) :
    BondDep (usedSlots nD o ℓ kd rp) (fun a : Fin nD → ι => blockG (ℓ := ℓ) y i0 o kd rp wt a) := by
  intro a a' haa
  funext u
  -- a bond position `p` reads the slot `rp (o + p)`, which is used whenever it is a genuine slot
  have key : ∀ p : Fin ℓ, kd (o + p) = 2 → aN i0 a (rp (o + p)) = aN i0 a' (rp (o + p)) := by
    intro p hp
    unfold aN
    split_ifs with h
    · apply haa
      simp only [usedSlots, mem_filter, mem_univ, true_and]
      exact ⟨p, hp, rfl⟩
    · rfl
  have hB : (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a (rp (o + p)))
      ↔ (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a' (rp (o + p))) :=
    forall_congr' fun p => imp_congr_right fun hp => by rw [key p hp]
  unfold blockG
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h0, h2, hm⟩
    exact ⟨h0, hB.mp h2, hm⟩
  · rintro ⟨h0, h2, hm⟩
    exact ⟨h0, hB.mpr h2, hm⟩

end GwExponent.Algebra
